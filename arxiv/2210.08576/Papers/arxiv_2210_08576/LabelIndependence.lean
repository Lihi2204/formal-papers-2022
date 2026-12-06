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

public import PaperLib.Order.Extension.RankInterval
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Papers.arxiv_2210_08576.RankingLoss
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Label Independence, Imprecise Ranks, and E-Admissibility–Maximality Equivalence

This module formalizes Section 3.3 of Carranza Alarcón and Nguyen, *"Skeptical inferences in
multi-label ranking with sets of probabilities"* (`arXiv:2210.08576v1`), in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2210_08576.MarginalIntervals`, `Papers.arxiv_2210_08576.indepJointDist`,
  `Papers.arxiv_2210_08576.indepCredalSet`: marginal interval bounds
  $[\underline{P}(Y_i = 1), \overline{P}(Y_i = 1)]$, independent product distributions
  $P(\bm{y}) = \prod_{i=1}^m P(Y_i = y_i)$, the nonconvex probability set $\mathfrak{P}$ of
  independent distributions with marginals in the prescribed intervals, and exact recovery of
  lower and upper marginal probabilities (`lowerProb_indepCredalSet`, `upperProb_indepCredalSet`).
- `Papers.arxiv_2210_08576.posDiffSet`,
  `Papers.arxiv_2210_08576.sum_disagreement_eq_sum_pos_sub`,
  `Papers.arxiv_2210_08576.expected_rankLoss_sub_eq_sum_pos_sub`,
  `Papers.arxiv_2210_08576.expected_rankLoss_sub_reverseRanking`,
  `Papers.arxiv_2210_08576.rankLoss_add_reverseRanking`: position-difference identity reducing
  disagreement-set sums to $\sum_i x_i (\sigma_2^{-1}(i) - \sigma_1^{-1}(i))$, expected
  ranking-loss differences, the reversal difference identity, and the reversal complementarity
  identity $\ell_R(\sigma, \bm{y}) + \ell_R(\overline{\sigma}, \bm{y}) = r(\bm{y})(m - r(\bm{y}))$.
- `Papers.arxiv_2210_08576.worstCaseMarginal`,
  `Papers.arxiv_2210_08576.maximalPref_rankLoss_iff_posDiffSet`,
  `Papers.arxiv_2210_08576.maximalPref_indepCredalSet_iff`,
  `Papers.arxiv_2210_08576.exists_counterexample_lemma2_middle_expr`: general position-difference
  Maximality characterization, worst-case marginal characterization over $\mathfrak{P}$, and
  counterexample showing that placing $(\sigma_2^{-1}(i) - \sigma_1^{-1}(i))$ outside the infimum
  fails when $\sigma_2^{-1}(i) < \sigma_1^{-1}(i)$.
- `Papers.arxiv_2210_08576.zetaMatrix`, `Papers.arxiv_2210_08576.lowerImpreciseRank`,
  `Papers.arxiv_2210_08576.upperImpreciseRank`,
  `Papers.arxiv_2210_08576.lowerImpreciseRank_eq_minRank`,
  `Papers.arxiv_2210_08576.upperImpreciseRank_eq_maxRank`,
  `Papers.arxiv_2210_08576.lowerImpreciseRank_le_upperImpreciseRank`,
  `Papers.arxiv_2210_08576.rank_mem_impreciseRank_of_mem_eAdmissibleSet`,
  `Papers.arxiv_2210_08576.exists_mem_eAdmissibleSet_rank_eq`: precedence matrix $\zeta$,
  imprecise rank intervals $[\underline{\sigma}_i, \overline{\sigma}_i]$, equivalence with poset
  rank intervals of `Order.IntervalOrdered`, interval nonemptiness, necessity, and Patil–Taillie
  intermediate rank attainment for E-admissible rankings, and verification of the five-label
  numerical example (`exaIntervals`).
- `Papers.arxiv_2210_08576.linearExtensionSet`, `Papers.arxiv_2210_08576.boxRankSet`,
  `Papers.arxiv_2210_08576.alg2Dist`, `Papers.arxiv_2210_08576.alg2Dist_mem_indepCredalSet`,
  `Papers.arxiv_2210_08576.alg2Dist_mem_and_isBayesOptimal`,
  `Papers.arxiv_2210_08576.linearExtensionSet_eq_eAdmissibleSet`,
  `Papers.arxiv_2210_08576.exists_boxRankSet_not_mem_eAdmissibleSet`: prefix-minimum witness
  distribution construction, exact equality $\hat{\mathbb{R}}^{LE}_{\ell_R, \mathfrak{P}} =
  \hat{\mathbb{R}}^E_{\ell_R, \mathfrak{P}}$ for interval-poset linear extensions, and four-label
  counterexample distinguishing coordinatewise rank-interval membership from interval-poset linear
  extensions.
- `Papers.arxiv_2210_08576.eAdmissibleSet_indepCredalSet_eq_maximalSet`,
  `Papers.arxiv_2210_08576.isCredalSet_convexHull_indepCredalSet`,
  `Papers.arxiv_2210_08576.maximalSet_convexHull_indepCredalSet_eq`,
  `Papers.arxiv_2210_08576.eAdmissibleSet_convexHull_indepCredalSet_eq`: coincidence of
  E-admissibility and Maximality under label independence and invariance under convex hull.

## Source correspondence

Source file: `mlc_ranking_credal.tex`:

- Section 3.3 (`mlc_ranking_credal.tex:627-649`, Eq. (21)–(23)): `MarginalIntervals`,
  `indepJointDist`, `isProbDist_indepJointDist`, `marginalProb_indepJointDist`, `indepCredalSet`,
  `isProbSet_indepCredalSet`, `lowerProb_indepCredalSet`, `upperProb_indepCredalSet`,
  `exists_not_convex_indepCredalSet`.
- Lemma 2 (`mlc_ranking_credal.tex:650-680`, Eq. (24)–(25)): `posDiffSet`,
  `sum_disagreement_eq_sum_pos_sub`, `sum_disagreement_eq_sum_posDiffSet`,
  `expected_rankLoss_sub_eq_sum_pos_sub`, `expected_rankLoss_sub_reverseRanking`,
  `rankLoss_add_reverseRanking`, `worstCaseMarginal`, `maximalPref_rankLoss_iff_posDiffSet`,
  `maximalPref_indepCredalSet_iff`, `maximalPref_indepCredalSet_iff_worstCase`,
  `exists_counterexample_lemma2_middle_expr`.
- Proposition 3 (`mlc_ranking_credal.tex:685-700`, Eq. (26)–(28)): `zetaMatrix`,
  `lowerImpreciseRank`, `upperImpreciseRank`, `zetaMatrix_eq_one_iff_intervalLE`,
  `lowerImpreciseRank_eq_minRank`, `upperImpreciseRank_eq_maxRank`,
  `lowerImpreciseRank_le_upperImpreciseRank`, `rank_mem_impreciseRank_of_mem_eAdmissibleSet`,
  `exists_mem_eAdmissibleSet_rank_eq`.
- Example 5 (`mlc_ranking_credal.tex:704-753`, Tables 1–3): `exaIntervals`, `exaZetaMatrix_eq`,
  `exaLowerImpreciseRank_eq`, `exaUpperImpreciseRank_eq`.
- Proposition 4 (`mlc_ranking_credal.tex:757-774`, Eq. (29)–(31)) and Algorithm 2
  (`mlc_ranking_credal.tex:1196-1225`): `linearExtensionSet`, `boxRankSet`, `alg2Dist`,
  `alg2Dist_mem_indepCredalSet`, `alg2Dist_mem_and_isBayesOptimal`,
  `linearExtensionSet_eq_eAdmissibleSet`, `eAdmissibleSet_subset_boxRankSet`,
  `exists_boxRankSet_not_mem_eAdmissibleSet`.
- Proposition 5 (`mlc_ranking_credal.tex:789-794`, Eq. (32)):
  `eAdmissibleSet_indepCredalSet_eq_maximalSet`, `isCredalSet_convexHull_indepCredalSet`,
  `maximalSet_convexHull_indepCredalSet_eq`, `eAdmissibleSet_convexHull_indepCredalSet_eq`.

## Formalization Notes

1. In Lemma 2 (`mlc_ranking_credal.tex:661-664`, Eq. (24)), the middle display places the factor
   $(\sigma_2^{-1}(i) - \sigma_1^{-1}(i))$ outside the infimum over $P(Y_i = 1) \in \mathcal{P}_i$.
   When $\sigma_2^{-1}(i) < \sigma_1^{-1}(i)$, the factor is negative and the infimum of the
   product is attained at $\overline{P}(Y_i = 1)$ rather than $\underline{P}(Y_i = 1)$ (as written
   in Eq. (25)); `exists_counterexample_lemma2_middle_expr` gives a two-label counterexample where
   the middle expression equals $1/20 > 0$ while
   $\sigma_1 \not\sqsupset_{\ell_R, \mathfrak{P}} \sigma_2$.
2. In Proposition 4 (`mlc_ranking_credal.tex:757-774`, Eq. (29)), the informal display defines
   $\hat{\mathbb{R}}^{LE}_{\ell, \mathfrak{P}}$ via the coordinatewise rank-interval membership
   $\sigma^{-1}(i) \in [\underline{\sigma}_i, \overline{\sigma}_i]$ rather than linear extensions
   of the interval partial order. While every E-admissible ranking lies in `boxRankSet M`
   (`eAdmissibleSet_subset_boxRankSet`), `exists_boxRankSet_not_mem_eAdmissibleSet` exhibits a
   four-label instance and ranking satisfying the coordinatewise bounds that violates the strict
   interval precedence and is not E-admissible; equality holds for `linearExtensionSet M`
   (`linearExtensionSet_eq_eAdmissibleSet`).
3. In Algorithm 2 (`mlc_ranking_credal.tex:1209`), the interval update writes
   $\setminus [+\infty, \overline{P}_{\mathbf{x}}(y_{\sigma(i)} = 1))$ (an empty interval with
   left endpoint $+\infty$) instead of $\setminus (\overline{P}_{\mathbf{x}}(y_{\sigma(i)} = 1),
   +\infty)$; `alg2Dist` formalizes the intended cumulative prefix-minimum update via
   `Order.intervalSelector`.
4. In Case (ii) of the proof of Proposition 5 (`mlc_ranking_credal.tex:1296,1305-1307`), the
   displayed inequality writes $\pi$ in place of $\tau$ (and $\tau(k)$ in place of $\tau^{-1}(k)$).
-/

public section

namespace Papers.arxiv_2210_08576

open scoped BigOperators

/-! ### Marginal interval credal set under label independence -/

/-- Marginal probability interval specification $[\underline{P}(Y_i = 1), \overline{P}(Y_i = 1)]
\subseteq [0, 1]$ across $m$ binary labels. -/
@[ext]
structure MarginalIntervals (m : ℕ) where
  /-- Lower marginal relevance probability bounds $\underline{P}(Y_i = 1)$. -/
  lo : Fin m → ℝ
  /-- Upper marginal relevance probability bounds $\overline{P}(Y_i = 1)$. -/
  hi : Fin m → ℝ
  /-- Lower marginal bounds are nonnegative. -/
  nonneg_lo : ∀ i, 0 ≤ lo i
  /-- Lower marginal bounds do not exceed upper marginal bounds. -/
  lo_le_hi : ∀ i, lo i ≤ hi i
  /-- Upper marginal bounds do not exceed $1$. -/
  hi_le_one : ∀ i, hi i ≤ 1

lemma MarginalIntervals.lo_mem_Icc {m : ℕ} (M : MarginalIntervals m) (i : Fin m) :
    M.lo i ∈ Set.Icc (M.lo i) (M.hi i) :=
  ⟨le_rfl, M.lo_le_hi i⟩

lemma MarginalIntervals.hi_mem_Icc {m : ℕ} (M : MarginalIntervals m) (i : Fin m) :
    M.hi i ∈ Set.Icc (M.lo i) (M.hi i) :=
  ⟨M.lo_le_hi i, le_rfl⟩

lemma MarginalIntervals.mem_Icc_unit {m : ℕ} (M : MarginalIntervals m) {q : Fin m → ℝ}
    (hq : ∀ i, q i ∈ Set.Icc (M.lo i) (M.hi i)) (i : Fin m) :
    q i ∈ Set.Icc 0 1 :=
  ⟨(M.nonneg_lo i).trans (hq i).1, (hq i).2.trans (M.hi_le_one i)⟩

/-- Independent joint distribution $P(\bm{y}) = \prod_{i=1}^m P(Y_i = y_i)$ induced by marginal
relevance probabilities $q_i = P(Y_i = 1)$. -/
@[expose] def indepJointDist {m : ℕ} (q : Fin m → ℝ) : LabelVec m → ℝ :=
  ProbabilityTheory.prodTypeDist (fun i b ↦ ProbabilityTheory.binaryPrior (q i) (cond b 0 1))

/-- Unfolding formula for `indepJointDist`. -/
lemma indepJointDist_def {m : ℕ} (q : Fin m → ℝ) :
    indepJointDist q =
      ProbabilityTheory.prodTypeDist
        (fun i b ↦ ProbabilityTheory.binaryPrior (q i) (cond b 0 1)) :=
  rfl

/-- Evaluation of `indepJointDist q` at a label vector $\bm{y}$. -/
@[simp, grind =]
lemma indepJointDist_apply {m : ℕ} (q : Fin m → ℝ) (y : LabelVec m) :
    indepJointDist q y =
      ∏ i : Fin m, ProbabilityTheory.binaryPrior (q i) (cond (y i) 0 1) := by
  rw [indepJointDist_def, ProbabilityTheory.prodTypeDist_apply]

private lemma isProbDist_boolPrior {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ProbabilityTheory.IsProbDist
      (fun b : Bool ↦ ProbabilityTheory.binaryPrior p (cond b 0 1)) := by
  have hbin := ProbabilityTheory.isProbDist_binaryPrior hp.1 hp.2
  rw [ProbabilityTheory.isProbDist_iff] at hbin ⊢
  refine ⟨fun b ↦ ?_, ?_⟩
  · cases b
    · exact hbin.1 1
    · exact hbin.1 0
  · rw [Fintype.sum_bool]
    simp

/-- If $q_i \in [0, 1]$ for every label $i$, then `indepJointDist q` is a probability
distribution on `LabelVec m`. -/
theorem isProbDist_indepJointDist {m : ℕ} {q : Fin m → ℝ} (hq : ∀ i, q i ∈ Set.Icc 0 1) :
    ProbabilityTheory.IsProbDist (indepJointDist q) := by
  rw [indepJointDist_def]
  exact ProbabilityTheory.isProbDist_prodTypeDist fun i ↦ isProbDist_boolPrior (hq i)

/-- The $i$-th marginal relevance probability of `indepJointDist q` equals $q_i$. -/
@[simp, grind =]
theorem marginalProb_indepJointDist {m : ℕ} (q : Fin m → ℝ) (i : Fin m) :
    marginalProb (indepJointDist q) i = q i := by
  let F : Fin m → Bool → ℝ := fun j b ↦ ProbabilityTheory.binaryPrior (q j) (cond b 0 1)
  rw [marginalProb_def, indepJointDist_def]
  change (∑ y : LabelVec m, if y i = true then ProbabilityTheory.prodTypeDist F y else 0) = q i
  rw [ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes i, Fintype.sum_bool]
  simp only [ProbabilityTheory.extendProfile_self, ↓reduceIte, Bool.false_eq_true,
    Finset.sum_const_zero, add_zero]
  simp_rw [ProbabilityTheory.prodTypeDist_extendProfile, ← Finset.mul_sum]
  have hFi : F i true = q i := by
    simp [F]
  have hother :
      (∑ yo : ProbabilityTheory.OtherTypes (fun _ : Fin m ↦ Bool) i,
        ProbabilityTheory.otherTypeDist F i yo) = 1 := by
    simp_rw [ProbabilityTheory.otherTypeDist_apply]
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [Fintype.sum_bool]
    simp [F]
  rw [hFi, hother, mul_one]

/-- Probability set $\mathfrak{P}$ of independent joint distributions whose marginal relevance
probabilities lie in the prescribed intervals $[\underline{P}(Y_i = 1), \overline{P}(Y_i = 1)]$.
-/
@[expose] def indepCredalSet {m : ℕ} (M : MarginalIntervals m) : Set (LabelVec m → ℝ) :=
  {P | ∃ q : Fin m → ℝ, (∀ i, q i ∈ Set.Icc (M.lo i) (M.hi i)) ∧ P = indepJointDist q}

/-- Unfolding formula for `indepCredalSet`. -/
lemma indepCredalSet_def {m : ℕ} (M : MarginalIntervals m) :
    indepCredalSet M =
      {P | ∃ q : Fin m → ℝ, (∀ i, q i ∈ Set.Icc (M.lo i) (M.hi i)) ∧ P = indepJointDist q} :=
  rfl

/-- Membership characterization for `indepCredalSet`. -/
@[simp, grind =]
lemma mem_indepCredalSet_iff {m : ℕ} (M : MarginalIntervals m) (P : LabelVec m → ℝ) :
    P ∈ indepCredalSet M ↔
      ∃ q : Fin m → ℝ, (∀ i, q i ∈ Set.Icc (M.lo i) (M.hi i)) ∧ P = indepJointDist q := by
  rw [indepCredalSet_def M]
  exact Iff.rfl

/-- Any marginal vector $q$ in the interval box yields a distribution in `indepCredalSet M`. -/
lemma indepJointDist_mem_indepCredalSet {m : ℕ} (M : MarginalIntervals m) {q : Fin m → ℝ}
    (hq : ∀ i, q i ∈ Set.Icc (M.lo i) (M.hi i)) :
    indepJointDist q ∈ indepCredalSet M :=
  ⟨q, hq, rfl⟩

/-- `indepCredalSet M` is a nonempty probability set (`IsProbSet`). -/
theorem isProbSet_indepCredalSet {m : ℕ} (M : MarginalIntervals m) :
    IsProbSet (indepCredalSet M) := by
  rw [isProbSet_iff]
  refine ⟨⟨indepJointDist M.lo, indepJointDist_mem_indepCredalSet M M.lo_mem_Icc⟩, ?_⟩
  rintro P ⟨q, hq, rfl⟩
  exact isProbDist_indepJointDist (fun i ↦ M.mem_Icc_unit hq i)

/-- The lower marginal probability of label $i$ over `indepCredalSet M` equals $M.\mathrm{lo}\, i$.
-/
@[simp, grind =]
theorem lowerProb_indepCredalSet {m : ℕ} (M : MarginalIntervals m) (i : Fin m)
    [DecidablePred (· ∈ ({y : LabelVec m | y i = true} : Set (LabelVec m)))] :
    lowerProb (indepCredalSet M) {y | y i = true} = M.lo i := by
  rw [lowerProb_marginal_eq]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨M.lo i, ?_⟩ ?_
    · rintro _ ⟨P, ⟨q, hq, rfl⟩, rfl⟩
      dsimp only
      rw [marginalProb_indepJointDist]
      exact (hq i).1
    · refine ⟨indepJointDist M.lo, indepJointDist_mem_indepCredalSet M M.lo_mem_Icc, ?_⟩
      dsimp only
      exact marginalProb_indepJointDist M.lo i
  · refine le_csInf ⟨M.lo i, indepJointDist M.lo,
        indepJointDist_mem_indepCredalSet M M.lo_mem_Icc, ?_⟩ ?_
    · dsimp only
      exact marginalProb_indepJointDist M.lo i
    · rintro _ ⟨P, ⟨q, hq, rfl⟩, rfl⟩
      dsimp only
      rw [marginalProb_indepJointDist]
      exact (hq i).1

/-- The upper marginal probability of label $i$ over `indepCredalSet M` equals $M.\mathrm{hi}\, i$.
-/
@[simp, grind =]
theorem upperProb_indepCredalSet {m : ℕ} (M : MarginalIntervals m) (i : Fin m)
    [DecidablePred (· ∈ ({y : LabelVec m | y i = true} : Set (LabelVec m)))] :
    upperProb (indepCredalSet M) {y | y i = true} = M.hi i := by
  rw [upperProb_marginal_eq]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨M.hi i, indepJointDist M.hi,
        indepJointDist_mem_indepCredalSet M M.hi_mem_Icc, ?_⟩ ?_
    · dsimp only
      exact marginalProb_indepJointDist M.hi i
    · rintro _ ⟨P, ⟨q, hq, rfl⟩, rfl⟩
      dsimp only
      rw [marginalProb_indepJointDist]
      exact (hq i).2
  · refine le_csSup ⟨M.hi i, ?_⟩ ?_
    · rintro _ ⟨P, ⟨q, hq, rfl⟩, rfl⟩
      dsimp only
      rw [marginalProb_indepJointDist]
      exact (hq i).2
    · refine ⟨indepJointDist M.hi, indepJointDist_mem_indepCredalSet M M.hi_mem_Icc, ?_⟩
      dsimp only
      exact marginalProb_indepJointDist M.hi i

/-- Non-convexity witness for independent interval probability sets: when $m = 2$ and both
marginal intervals are $[0, 1]$, `indepCredalSet M` is not convex (and hence not an
`IsCredalSet`). -/
theorem exists_not_convex_indepCredalSet :
    ∃ M : MarginalIntervals 2, ¬ Convex ℝ (indepCredalSet M) := by
  let M : MarginalIntervals 2 :=
    { lo := fun _ ↦ 0
      hi := fun _ ↦ 1
      nonneg_lo := fun _ ↦ le_rfl
      lo_le_hi := fun _ ↦ zero_le_one
      hi_le_one := fun _ ↦ le_rfl }
  refine ⟨M, fun hconv ↦ ?_⟩
  have hP0 : indepJointDist (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ indepCredalSet M :=
    indepJointDist_mem_indepCredalSet M (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
  have hP1 : indepJointDist (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ indepCredalSet M :=
    indepJointDist_mem_indepCredalSet M (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
  have hmid :
      ((1 / 2 : ℝ) • indepJointDist (fun _ : Fin 2 ↦ (0 : ℝ)) +
        (1 / 2 : ℝ) • indepJointDist (fun _ : Fin 2 ↦ (1 : ℝ))) ∈ indepCredalSet M :=
    hconv hP0 hP1 (by norm_num) (by norm_num) (by norm_num)
  rcases hmid with ⟨q, _, hq⟩
  have hm0 := congrArg (fun P ↦ marginalProb P 0) hq
  have hm1 := congrArg (fun P ↦ marginalProb P 1) hq
  have hlin : ∀ (P₀ P₁ : LabelVec 2 → ℝ) (i : Fin 2),
      marginalProb ((1 / 2 : ℝ) • P₀ + (1 / 2 : ℝ) • P₁) i =
        (1 / 2 : ℝ) * marginalProb P₀ i + (1 / 2 : ℝ) * marginalProb P₁ i := by
    intro P₀ P₁ i
    simp only [marginalProb_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> ring
  rw [hlin, marginalProb_indepJointDist, marginalProb_indepJointDist,
    marginalProb_indepJointDist] at hm0 hm1
  have hq0 : q 0 = 1 / 2 := by linarith
  have hq1 : q 1 = 1 / 2 := by linarith
  let y10 : LabelVec 2 := fun i ↦ if i = 0 then true else false
  have hy := congrFun hq y10
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, indepJointDist_apply,
    Fin.prod_univ_two] at hy
  have hy0 : y10 0 = true := rfl
  have hy1 : y10 1 = false := rfl
  rw [hy0, hy1] at hy
  simp only [Bool.cond_true, Bool.cond_false, ProbabilityTheory.binaryPrior_zero,
    ProbabilityTheory.binaryPrior_one, hq0, hq1] at hy
  norm_num at hy

/-! ### Position-difference reduction and Maximality under label independence -/

/-- Set $\mathscr{J}^{\sigma_2 \neq \sigma_1} = \{i \mid \sigma_2^{-1}(i) \neq \sigma_1^{-1}(i)\}$
of labels whose positions differ between $\sigma_1$ and $\sigma_2$. -/
@[expose] def posDiffSet {m : ℕ} (σ₁ σ₂ : Ranking m) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ σ₂.symm i ≠ σ₁.symm i)

/-- Unfolding formula for `posDiffSet`. -/
lemma posDiffSet_def {m : ℕ} (σ₁ σ₂ : Ranking m) :
    posDiffSet σ₁ σ₂ = Finset.univ.filter (fun i ↦ σ₂.symm i ≠ σ₁.symm i) :=
  rfl

/-- Membership characterization for `posDiffSet`. -/
@[simp, grind =]
lemma mem_posDiffSet {m : ℕ} (σ₁ σ₂ : Ranking m) (i : Fin m) :
    i ∈ posDiffSet σ₁ σ₂ ↔ σ₂.symm i ≠ σ₁.symm i := by
  simp [posDiffSet]

private lemma sum_proj_eq_sum_card_mul {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → ι) (x : ι → ℝ) :
    (∑ p ∈ s, x (f p)) = ∑ i : ι, ((s.filter (fun p ↦ f p = i)).card : ℝ) * x i := by
  calc
    (∑ p ∈ s, x (f p))
      = ∑ p ∈ s, ∑ i : ι, if f p = i then x i else 0 :=
        Finset.sum_congr rfl fun p _ ↦ by simp
    _ = ∑ i : ι, ∑ p ∈ s, if f p = i then x i else 0 := Finset.sum_comm
    _ = ∑ i : ι, ((s.filter (fun p ↦ f p = i)).card : ℝ) * x i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma card_later_labels {m : ℕ} (σ : Ranking m) (i : Fin m) :
    (Finset.univ.filter (fun j : Fin m ↦ σ.symm i < σ.symm j)).card =
      m - 1 - (σ.symm i).val := by
  have hbij :
      (Finset.univ.filter (fun j : Fin m ↦ σ.symm i < σ.symm j)).card =
        (Finset.Ioi (σ.symm i)).card := by
    refine Finset.card_bij (fun j _ ↦ σ.symm j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h
      exact σ.symm.injective h
    · intro k hk
      rw [Finset.mem_Ioi] at hk
      exact ⟨σ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩,
        Equiv.symm_apply_apply σ k⟩
  rw [hbij, Fin.card_Ioi]

/-- Combinatorial identity expressing a disagreement-set difference sum in terms of label
position differences:
$\sum_{(i, j) \in \mathscr{I}_{\sigma_1 \neq \sigma_2}} (x_i - x_j) =
\sum_{i=1}^m x_i (\sigma_2^{-1}(i) - \sigma_1^{-1}(i))$. -/
theorem sum_disagreement_eq_sum_pos_sub {m : ℕ} (x : Fin m → ℝ) (σ₁ σ₂ : Ranking m) :
    ∑ p ∈ disagreementSet σ₁ σ₂, (x p.1 - x p.2) =
      ∑ i : Fin m, x i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ)) := by
  rw [Finset.sum_sub_distrib,
    sum_proj_eq_sum_card_mul (disagreementSet σ₁ σ₂) Prod.fst x,
    sum_proj_eq_sum_card_mul (disagreementSet σ₁ σ₂) Prod.snd x,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let U₁ : Finset (Fin m) := Finset.univ.filter (fun j ↦ σ₁.symm i < σ₁.symm j)
  let U₂ : Finset (Fin m) := Finset.univ.filter (fun j ↦ σ₂.symm i < σ₂.symm j)
  have hA : ((disagreementSet σ₁ σ₂).filter (fun p ↦ p.1 = i)).card = (U₁ \ U₂).card := by
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, mem_disagreementSet, Finset.mem_sdiff,
        Finset.mem_univ, true_and, U₁, U₂] at hp ⊢
      rcases hp with ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨h1, lt_asymm h2⟩
    · intro p₁ hp₁ p₂ hp₂ h2
      rw [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
    · intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt, U₁, U₂] at hj
      have hne : i ≠ j := fun heq ↦ lt_irrefl _ (heq ▸ hj.1)
      have hlt2 : σ₂.symm j < σ₂.symm i := lt_of_le_of_ne hj.2 (σ₂.symm.injective.ne hne.symm)
      exact ⟨(i, j), Finset.mem_filter.mpr
        ⟨(mem_disagreementSet σ₁ σ₂ (i, j)).mpr ⟨hj.1, hlt2⟩, rfl⟩, rfl⟩
  have hB : ((disagreementSet σ₁ σ₂).filter (fun p ↦ p.2 = i)).card = (U₂ \ U₁).card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, mem_disagreementSet, Finset.mem_sdiff,
        Finset.mem_univ, true_and, U₁, U₂] at hp ⊢
      rcases hp with ⟨⟨h1, h2⟩, rfl⟩
      exact ⟨h2, lt_asymm h1⟩
    · intro p₁ hp₁ p₂ hp₂ h1
      rw [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext h1 (hp₁.2.trans hp₂.2.symm)
    · intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt, U₁, U₂] at hj
      have hne : j ≠ i := fun heq ↦ lt_irrefl _ (heq ▸ hj.1)
      have hlt1 : σ₁.symm j < σ₁.symm i := lt_of_le_of_ne hj.2 (σ₁.symm.injective.ne hne)
      exact ⟨(j, i), Finset.mem_filter.mpr
        ⟨(mem_disagreementSet σ₁ σ₂ (j, i)).mpr ⟨hlt1, hj.1⟩, rfl⟩, rfl⟩
  have hU₁ : U₁.card = m - 1 - (σ₁.symm i).val := card_later_labels σ₁ i
  have hU₂ : U₂.card = m - 1 - (σ₂.symm i).val := card_later_labels σ₂ i
  have hs₁ : (U₁ \ U₂).card + (U₁ ∩ U₂).card = U₁.card := Finset.card_sdiff_add_card_inter U₁ U₂
  have hs₂ : (U₂ \ U₁).card + (U₁ ∩ U₂).card = U₂.card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter U₂ U₁
  have hi1 : (σ₁.symm i).val + 1 ≤ m := (σ₁.symm i).isLt
  have hi2 : (σ₂.symm i).val + 1 ≤ m := (σ₂.symm i).isLt
  have hn1 : ((disagreementSet σ₁ σ₂).filter (fun p ↦ p.1 = i)).card +
      (U₁ ∩ U₂).card + 1 + (σ₁.symm i).val = m := by
    omega
  have hn2 : ((disagreementSet σ₁ σ₂).filter (fun p ↦ p.2 = i)).card +
      (U₁ ∩ U₂).card + 1 + (σ₂.symm i).val = m := by
    omega
  have hr1 : (((disagreementSet σ₁ σ₂).filter (fun p ↦ p.1 = i)).card : ℝ) +
      ((U₁ ∩ U₂).card : ℝ) + 1 + (σ₁.symm i : ℝ) = (m : ℝ) := by
    exact_mod_cast hn1
  have hr2 : (((disagreementSet σ₁ σ₂).filter (fun p ↦ p.2 = i)).card : ℝ) +
      ((U₁ ∩ U₂).card : ℝ) + 1 + (σ₂.symm i : ℝ) = (m : ℝ) := by
    exact_mod_cast hn2
  have hcoeff :
      (((disagreementSet σ₁ σ₂).filter (fun p ↦ p.1 = i)).card : ℝ) -
        (((disagreementSet σ₁ σ₂).filter (fun p ↦ p.2 = i)).card : ℝ) =
      (σ₂.symm i : ℝ) - (σ₁.symm i : ℝ) := by
    linarith
  rw [← sub_mul, hcoeff, mul_comm]

/-- Disagreement-set difference sum restricted to `posDiffSet σ₁ σ₂`. -/
theorem sum_disagreement_eq_sum_posDiffSet {m : ℕ} (x : Fin m → ℝ) (σ₁ σ₂ : Ranking m) :
    ∑ p ∈ disagreementSet σ₁ σ₂, (x p.1 - x p.2) =
      ∑ i ∈ posDiffSet σ₁ σ₂, x i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ)) := by
  rw [sum_disagreement_eq_sum_pos_sub, posDiffSet_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hne
  · rfl
  · push Not at hne
    simp [hne]

/-- Expected ranking-loss difference between $\sigma_2$ and $\sigma_1$ expressed as a sum over
`posDiffSet σ₁ σ₂`. -/
theorem expected_rankLoss_sub_eq_sum_pos_sub {m : ℕ} (P : LabelVec m → ℝ)
    (σ₁ σ₂ : Ranking m) :
    expectedLoss P rankLoss σ₂ - expectedLoss P rankLoss σ₁ =
      ∑ i ∈ posDiffSet σ₁ σ₂, marginalProb P i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ)) := by
  rw [expected_rankLoss_sub_eq_sum_disagreement, sum_disagreement_eq_sum_posDiffSet]

/-- Expected ranking-loss difference between $\sigma$ and its reversal $\overline{\sigma}$:
$\mathbb{E}_P[\ell_R(\sigma, \cdot)] - \mathbb{E}_P[\ell_R(\overline{\sigma}, \cdot)] =
\sum_{i=1}^m P(Y_i = 1)\,(2(\sigma^{-1}(i) + 1) - (m + 1))$. -/
theorem expected_rankLoss_sub_reverseRanking {m : ℕ} (P : LabelVec m → ℝ) (σ : Ranking m) :
    expectedLoss P rankLoss σ - expectedLoss P rankLoss (reverseRanking σ) =
      ∑ i : Fin m, marginalProb P i * (2 * ((σ.symm i : ℝ) + 1) - ((m : ℝ) + 1)) := by
  rw [expected_rankLoss_sub_eq_sum_disagreement P (reverseRanking σ) σ,
    sum_disagreement_eq_sum_pos_sub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [reverseRanking_symm_apply]
  have hle : (σ.symm i).val + 1 ≤ m := (σ.symm i).isLt
  have hrev_nat : (Fin.rev (σ.symm i)).val + ((σ.symm i).val + 1) = m := by
    rw [Fin.val_rev]
    omega
  have hrev_real : ((Fin.rev (σ.symm i) : Fin m) : ℝ) + ((σ.symm i : ℝ) + 1) = (m : ℝ) := by
    exact_mod_cast hrev_nat
  congr 1
  linarith

/-- Position-indexed expected ranking-loss difference between $\sigma$ and $\overline{\sigma}$:
$\mathbb{E}_P[\ell_R(\sigma, \cdot)] - \mathbb{E}_P[\ell_R(\overline{\sigma}, \cdot)] =
\sum_{k=1}^m P(Y_{\sigma(k)} = 1)\,(2(k + 1) - (m + 1))$. -/
theorem expected_rankLoss_sub_reverseRanking_positions {m : ℕ} (P : LabelVec m → ℝ)
    (σ : Ranking m) :
    expectedLoss P rankLoss σ - expectedLoss P rankLoss (reverseRanking σ) =
      ∑ k : Fin m, marginalProb P (σ k) * (2 * ((k : ℝ) + 1) - ((m : ℝ) + 1)) := by
  rw [expected_rankLoss_sub_reverseRanking]
  exact (Fintype.sum_equiv σ _ _ fun k ↦ by simp).symm

/-- Reversal complementarity identity for the ranking loss:
$\ell_R(\sigma, \bm{y}) + \ell_R(\overline{\sigma}, \bm{y}) = r(\bm{y})(m - r(\bm{y}))$,
where $r(\bm{y}) = \#\{i \mid y_i = 1\}$ is the number of relevant labels, independent of
$\sigma$. -/
theorem rankLoss_add_reverseRanking {m : ℕ} (σ : Ranking m) (y : LabelVec m) :
    rankLoss σ y + rankLoss (reverseRanking σ) y =
      ((Finset.univ.filter fun i : Fin m ↦ y i = true).card : ℝ) *
        ((m : ℝ) - ((Finset.univ.filter fun i : Fin m ↦ y i = true).card : ℝ)) := by
  rw [rankLoss_eq_rankLossAlt, rankLoss_eq_rankLossAlt, rankLossAlt_def, rankLossAlt_def,
    ← Finset.sum_add_distrib]
  have hpair :
      (∑ i : Fin m,
        ((∑ j : Fin m,
            if y i = true ∧ y j = false ∧ σ.symm j < σ.symm i then (1 : ℝ) else 0) +
          ∑ j : Fin m,
            if y i = true ∧ y j = false ∧
              (reverseRanking σ).symm j < (reverseRanking σ).symm i then 1 else 0)) =
      ∑ i : Fin m, ∑ j : Fin m, if y i = true ∧ y j = false then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : y i = true <;> by_cases hj : y j = false
    · have hij : i ≠ j := by
        rintro rfl
        simp [hi] at hj
      have hne : σ.symm i ≠ σ.symm j := σ.symm.injective.ne hij
      rcases hne.lt_or_gt with hlt | hgt
      · simp [hi, hj, hlt, lt_asymm hlt]
      · simp [hi, hj, hgt, lt_asymm hgt]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  rw [hpair]
  have hprod :
      (∑ i : Fin m, ∑ j : Fin m, if y i = true ∧ y j = false then (1 : ℝ) else 0) =
        (∑ i : Fin m, if y i = true then (1 : ℝ) else 0) *
          (∑ j : Fin m, if y j = false then (1 : ℝ) else 0) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : y i = true <;> by_cases hj : y j = false <;> simp [hi, hj]
  rw [hprod]
  have htrue :
      (∑ i : Fin m, if y i = true then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun i : Fin m ↦ y i = true).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfalse :
      (∑ j : Fin m, if y j = false then (1 : ℝ) else 0) =
        (m : ℝ) - ((Finset.univ.filter fun i : Fin m ↦ y i = true).card : ℝ) := by
    have hcomp : ∀ j : Fin m,
        (if y j = false then (1 : ℝ) else 0) = 1 - if y j = true then 1 else 0 := by
      intro j
      cases y j <;> simp
    simp_rw [hcomp, Finset.sum_sub_distrib]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, htrue]
  rw [htrue, hfalse]

/-- Worst-case marginal probability $P^*(Y_i = 1)$ minimizing
$P(Y_i = 1)\,(\sigma_2^{-1}(i) - \sigma_1^{-1}(i))$ over $P(Y_i = 1) \in [M.\mathrm{lo}\, i,
M.\mathrm{hi}\, i]$: equals $M.\mathrm{lo}\, i$ if $\sigma_1^{-1}(i) < \sigma_2^{-1}(i)$ and
$M.\mathrm{hi}\, i$ otherwise. -/
@[expose] def worstCaseMarginal {m : ℕ} (M : MarginalIntervals m) (σ₁ σ₂ : Ranking m)
    (i : Fin m) : ℝ :=
  if σ₁.symm i < σ₂.symm i then M.lo i else M.hi i

/-- Unfolding formula for `worstCaseMarginal`. -/
lemma worstCaseMarginal_def {m : ℕ} (M : MarginalIntervals m) (σ₁ σ₂ : Ranking m)
    (i : Fin m) :
    worstCaseMarginal M σ₁ σ₂ i = if σ₁.symm i < σ₂.symm i then M.lo i else M.hi i :=
  rfl

/-- `worstCaseMarginal M σ₁ σ₂ i` lies in $[M.\mathrm{lo}\, i, M.\mathrm{hi}\, i]$. -/
lemma worstCaseMarginal_mem_Icc {m : ℕ} (M : MarginalIntervals m) (σ₁ σ₂ : Ranking m)
    (i : Fin m) :
    worstCaseMarginal M σ₁ σ₂ i ∈ Set.Icc (M.lo i) (M.hi i) := by
  rw [worstCaseMarginal_def]
  split_ifs
  · exact M.lo_mem_Icc i
  · exact M.hi_mem_Icc i

private lemma worstCaseMarginal_mul_le {m : ℕ} (M : MarginalIntervals m) (σ₁ σ₂ : Ranking m)
    {q : ℝ} {i : Fin m} (hq : q ∈ Set.Icc (M.lo i) (M.hi i)) :
    worstCaseMarginal M σ₁ σ₂ i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ)) ≤
      q * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ)) := by
  rw [worstCaseMarginal_def]
  split_ifs with hlt
  · have hpos : (0 : ℝ) ≤ (σ₂.symm i : ℝ) - (σ₁.symm i : ℝ) := by
      have hlt' : (σ₁.symm i : ℝ) < (σ₂.symm i : ℝ) := Nat.cast_lt.mpr hlt
      linarith
    exact mul_le_mul_of_nonneg_right hq.1 hpos
  · have hle : σ₂.symm i ≤ σ₁.symm i := Nat.le_of_not_lt hlt
    have hneg : (0 : ℝ) ≤ (σ₁.symm i : ℝ) - (σ₂.symm i : ℝ) := by
      have hle' : (σ₂.symm i : ℝ) ≤ (σ₁.symm i : ℝ) := Nat.cast_le.mpr hle
      linarith
    have hmul : (M.hi i - q) * ((σ₁.symm i : ℝ) - (σ₂.symm i : ℝ)) ≥ 0 :=
      mul_nonneg (sub_nonneg.mpr hq.2) hneg
    linarith

private lemma sInf_mul_pos_sub_Icc {m : ℕ} (M : MarginalIntervals m) (σ₁ σ₂ : Ranking m)
    (i : Fin m) :
    sInf ((fun q : ℝ ↦ q * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ))) ''
        Set.Icc (M.lo i) (M.hi i)) =
      worstCaseMarginal M σ₁ σ₂ i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ)) := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨worstCaseMarginal M σ₁ σ₂ i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ)), ?_⟩ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact worstCaseMarginal_mul_le M σ₁ σ₂ hq
    · exact ⟨worstCaseMarginal M σ₁ σ₂ i, worstCaseMarginal_mem_Icc M σ₁ σ₂ i, rfl⟩
  · refine le_csInf ⟨worstCaseMarginal M σ₁ σ₂ i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ)),
        worstCaseMarginal M σ₁ σ₂ i, worstCaseMarginal_mem_Icc M σ₁ σ₂ i, rfl⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    exact worstCaseMarginal_mul_le M σ₁ σ₂ hq

/-- Characterization of Maximality preference under `rankLoss` over any probability set
$\mathscr{P}$ via the position-difference sum on `posDiffSet σ₁ σ₂`:
$\sigma_1 \sqsupset_{\ell_R, \mathscr{P}} \sigma_2 \iff
\inf_{P \in \mathscr{P}} \sum_{i \in \mathscr{J}^{\sigma_1 \neq \sigma_2}}
P(Y_i = 1)(\sigma_2^{-1}(i) - \sigma_1^{-1}(i)) > 0$. -/
theorem maximalPref_rankLoss_iff_posDiffSet {m : ℕ} (Pset : Set (LabelVec m → ℝ))
    (σ₁ σ₂ : Ranking m) :
    MaximalPref rankLoss Pset σ₁ σ₂ ↔
      0 < sInf ((fun P ↦ ∑ i ∈ posDiffSet σ₁ σ₂,
        marginalProb P i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ))) '' Pset) := by
  rw [maximalPref_rankLoss_iff]
  have hfun :
      (fun P : LabelVec m → ℝ ↦
        ∑ p ∈ disagreementSet σ₁ σ₂, (marginalProb P p.1 - marginalProb P p.2)) =
      (fun P : LabelVec m → ℝ ↦
        ∑ i ∈ posDiffSet σ₁ σ₂, marginalProb P i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ))) := by
    ext P
    exact sum_disagreement_eq_sum_posDiffSet (marginalProb P) σ₁ σ₂
  rw [hfun]

/-- Characterization of Maximality preference over `indepCredalSet M` via the sum of
coordinatewise infima over $q_i \in [M.\mathrm{lo}\, i, M.\mathrm{hi}\, i]$. -/
theorem maximalPref_indepCredalSet_iff {m : ℕ} (M : MarginalIntervals m)
    (σ₁ σ₂ : Ranking m) :
    MaximalPref rankLoss (indepCredalSet M) σ₁ σ₂ ↔
      0 < ∑ i ∈ posDiffSet σ₁ σ₂,
        sInf ((fun q : ℝ ↦ q * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ))) ''
          Set.Icc (M.lo i) (M.hi i)) := by
  rw [maximalPref_rankLoss_iff_posDiffSet]
  let Pstar : LabelVec m → ℝ := indepJointDist (worstCaseMarginal M σ₁ σ₂)
  have hPstar_mem : Pstar ∈ indepCredalSet M :=
    indepJointDist_mem_indepCredalSet M (worstCaseMarginal_mem_Icc M σ₁ σ₂)
  have hPstar_val :
      (∑ i ∈ posDiffSet σ₁ σ₂,
        marginalProb Pstar i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ))) =
      ∑ i ∈ posDiffSet σ₁ σ₂,
        worstCaseMarginal M σ₁ σ₂ i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [marginalProb_indepJointDist]
  have hmin :
      ∀ P ∈ indepCredalSet M,
        (∑ i ∈ posDiffSet σ₁ σ₂,
          worstCaseMarginal M σ₁ σ₂ i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ))) ≤
        ∑ i ∈ posDiffSet σ₁ σ₂, marginalProb P i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ)) := by
    rintro P ⟨q, hq, rfl⟩
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [marginalProb_indepJointDist]
    exact worstCaseMarginal_mul_le M σ₁ σ₂ (hq i)
  have hsInf :
      sInf ((fun P ↦ ∑ i ∈ posDiffSet σ₁ σ₂,
          marginalProb P i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ))) '' indepCredalSet M) =
        ∑ i ∈ posDiffSet σ₁ σ₂,
          worstCaseMarginal M σ₁ σ₂ i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ)) := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨∑ i ∈ posDiffSet σ₁ σ₂,
          worstCaseMarginal M σ₁ σ₂ i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ)), ?_⟩
        ⟨Pstar, hPstar_mem, hPstar_val⟩
      rintro _ ⟨P, hP, rfl⟩
      exact hmin P hP
    · refine le_csInf ⟨_, Pstar, hPstar_mem, hPstar_val⟩ ?_
      rintro _ ⟨P, hP, rfl⟩
      exact hmin P hP
  rw [hsInf]
  simp_rw [sInf_mul_pos_sub_Icc]

/-- Closed-form worst-case marginal characterization of Maximality preference over
`indepCredalSet M`. -/
theorem maximalPref_indepCredalSet_iff_worstCase {m : ℕ} (M : MarginalIntervals m)
    (σ₁ σ₂ : Ranking m) :
    MaximalPref rankLoss (indepCredalSet M) σ₁ σ₂ ↔
      0 < ∑ i ∈ posDiffSet σ₁ σ₂,
        worstCaseMarginal M σ₁ σ₂ i * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ)) := by
  rw [maximalPref_indepCredalSet_iff M]
  simp_rw [sInf_mul_pos_sub_Icc M]

/-- Counterexample showing that pulling $(\sigma_2^{-1}(i) - \sigma_1^{-1}(i))$ outside the
infimum over $P(Y_i = 1) \in [M.\mathrm{lo}\, i, M.\mathrm{hi}\, i]$ is invalid: for intervals
$[0.45, 0.50]$ and $[0.40, 0.60]$ with $\sigma_1 = \mathrm{id}$ and $\sigma_2 = (0\;1)$, the
sum with $(\sigma_2^{-1}(i) - \sigma_1^{-1}(i))$ outside `sInf` equals $1/20 > 0$, whereas
$\sigma_1 \not\sqsupset_{\ell_R, \mathfrak{P}} \sigma_2$ because $0.45 - 0.60 = -3/20 < 0$. -/
theorem exists_counterexample_lemma2_middle_expr :
    ∃ (M : MarginalIntervals 2) (σ₁ σ₂ : Ranking 2),
      (0 < ∑ i ∈ posDiffSet σ₁ σ₂,
        sInf (Set.Icc (M.lo i) (M.hi i)) * ((σ₂.symm i : ℝ) - (σ₁.symm i : ℝ))) ∧
      ¬ MaximalPref rankLoss (indepCredalSet M) σ₁ σ₂ := by
  let M : MarginalIntervals 2 :=
    { lo := ![45 / 100, 40 / 100]
      hi := ![50 / 100, 60 / 100]
      nonneg_lo := fun i ↦ by fin_cases i <;> norm_num
      lo_le_hi := fun i ↦ by fin_cases i <;> norm_num
      hi_le_one := fun i ↦ by fin_cases i <;> norm_num }
  let σ₁ : Ranking 2 := Equiv.refl (Fin 2)
  let σ₂ : Ranking 2 := Equiv.swap (0 : Fin 2) 1
  have hpos : posDiffSet σ₁ σ₂ = {0, 1} := by
    decide
  have hsInf_Icc : ∀ i : Fin 2, sInf (Set.Icc (M.lo i) (M.hi i)) = M.lo i := fun i ↦
    le_antisymm
      (csInf_le ⟨M.lo i, fun _ hx ↦ hx.1⟩ (M.lo_mem_Icc i))
      (le_csInf ⟨M.lo i, M.lo_mem_Icc i⟩ fun _ hx ↦ hx.1)
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h0_s1 : σ₁.symm 0 = 0 := by decide
  have h0_s2 : σ₂.symm 0 = 1 := by decide
  have h1_s1 : σ₁.symm 1 = 1 := by decide
  have h1_s2 : σ₂.symm 1 = 0 := by decide
  refine ⟨M, σ₁, σ₂, ?_, ?_⟩
  · rw [hpos, Finset.sum_insert h01, Finset.sum_singleton, hsInf_Icc 0, hsInf_Icc 1,
      h0_s1, h0_s2, h1_s1, h1_s2]
    norm_num [M]
  · rw [maximalPref_indepCredalSet_iff_worstCase, hpos, Finset.sum_insert h01, Finset.sum_singleton,
      worstCaseMarginal_def, worstCaseMarginal_def]
    have hlt0 : σ₁.symm 0 < σ₂.symm 0 := by decide
    have hlt1 : ¬ (σ₁.symm 1 < σ₂.symm 1) := by decide
    split_ifs
    rw [h0_s1, h0_s2, h1_s1, h1_s2]
    norm_num [M]

/-! ### Imprecise rank intervals, linear extensions, and prefix-minimum witness -/

/-- Precedence matrix $\zeta_{i,j}$ of the interval order induced by `M`: equals $1$ if
$M.\mathrm{hi}\, j < M.\mathrm{lo}\, i$ with $i \neq j$, or if $i = j$, and $0$ otherwise. -/
@[expose] noncomputable def zetaMatrix {m : ℕ} (M : MarginalIntervals m) (i j : Fin m) : ℕ :=
  if M.hi j < M.lo i ∧ i ≠ j then 1 else if i = j then 1 else 0

/-- Unfolding formula for `zetaMatrix`. -/
lemma zetaMatrix_def {m : ℕ} (M : MarginalIntervals m) (i j : Fin m) :
    zetaMatrix M i j =
      if M.hi j < M.lo i ∧ i ≠ j then 1 else if i = j then 1 else 0 :=
  rfl

/-- Lower one-based imprecise rank $\underline{\sigma}_i = \sum_{j=1}^m \zeta_{j,i}$ of label $i$.
-/
@[expose] noncomputable def lowerImpreciseRank {m : ℕ} (M : MarginalIntervals m) (i : Fin m) : ℕ :=
  ∑ j : Fin m, zetaMatrix M j i

/-- Unfolding formula for `lowerImpreciseRank`. -/
lemma lowerImpreciseRank_def {m : ℕ} (M : MarginalIntervals m) (i : Fin m) :
    lowerImpreciseRank M i = ∑ j : Fin m, zetaMatrix M j i :=
  rfl

/-- Upper one-based imprecise rank $\overline{\sigma}_i = m + 1 - \sum_{j=1}^m \zeta_{i,j}$ of
label $i$. -/
@[expose] noncomputable def upperImpreciseRank {m : ℕ} (M : MarginalIntervals m) (i : Fin m) : ℕ :=
  m + 1 - ∑ j : Fin m, zetaMatrix M i j

/-- Unfolding formula for `upperImpreciseRank`. -/
lemma upperImpreciseRank_def {m : ℕ} (M : MarginalIntervals m) (i : Fin m) :
    upperImpreciseRank M i = m + 1 - ∑ j : Fin m, zetaMatrix M i j :=
  rfl

/-- `zetaMatrix M i j = 1` if and only if `Order.intervalLE M.lo M.hi i j`. -/
theorem zetaMatrix_eq_one_iff_intervalLE {m : ℕ} (M : MarginalIntervals m) (i j : Fin m) :
    zetaMatrix M i j = 1 ↔ Order.intervalLE M.lo M.hi i j := by
  rw [zetaMatrix_def, Order.intervalLE_iff]
  split_ifs with hlt heq
  · simp [hlt.1]
  · simp [heq]
  · simp only [false_iff, not_or]
    exact ⟨heq, fun hlt' ↦ hlt ⟨hlt', heq⟩⟩

private lemma zetaMatrix_eq_ite_intervalLE {m : ℕ} (M : MarginalIntervals m) (i j : Fin m)
    [Decidable (Order.intervalLE M.lo M.hi i j)] :
    zetaMatrix M i j = if Order.intervalLE M.lo M.hi i j then 1 else 0 := by
  split_ifs with h
  · exact (zetaMatrix_eq_one_iff_intervalLE M i j).mpr h
  · rw [zetaMatrix_def]
    split_ifs with h1 h2
    · exact (h ((zetaMatrix_eq_one_iff_intervalLE M i j).mp (by simp [zetaMatrix_def, h1]))).elim
    · exact (h ((zetaMatrix_eq_one_iff_intervalLE M i j).mp (by simp [zetaMatrix_def, h2]))).elim
    · rfl

/-- `lowerImpreciseRank M i` agrees with `Order.minRank` on `Order.IntervalOrdered M.lo M.hi`. -/
theorem lowerImpreciseRank_eq_minRank {m : ℕ} (M : MarginalIntervals m) (i : Fin m) :
    lowerImpreciseRank M i =
      let _ := Order.instPartialOrderIntervalOrdered M.lo_le_hi
      Order.minRank (⟨i⟩ : Order.IntervalOrdered M.lo M.hi) := by
  classical
  let _ := Order.instPartialOrderIntervalOrdered M.lo_le_hi
  rw [lowerImpreciseRank_def, Order.minRank_def]
  simp_rw [zetaMatrix_eq_ite_intervalLE]
  rw [Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij (fun j _ ↦ (⟨j⟩ : Order.IntervalOrdered M.lo M.hi)) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (Order.intervalOrdered_le_iff M.lo_le_hi ⟨j⟩ ⟨i⟩).mpr hj
  · intro j₁ _ j₂ _ h
    exact congrArg Order.IntervalOrdered.val h
  · rintro ⟨j⟩ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Order.intervalOrdered_le_iff M.lo_le_hi ⟨j⟩ ⟨i⟩).mp hj⟩, rfl⟩

/-- `upperImpreciseRank M i` agrees with `Order.maxRank` on `Order.IntervalOrdered M.lo M.hi`. -/
theorem upperImpreciseRank_eq_maxRank {m : ℕ} (M : MarginalIntervals m) (i : Fin m) :
    upperImpreciseRank M i =
      let _ := Order.instPartialOrderIntervalOrdered M.lo_le_hi
      Order.maxRank (⟨i⟩ : Order.IntervalOrdered M.lo M.hi) := by
  classical
  let _ := Order.instPartialOrderIntervalOrdered M.lo_le_hi
  rw [upperImpreciseRank_def, Order.maxRank_def, Order.card_intervalOrdered, Fintype.card_fin]
  simp_rw [zetaMatrix_eq_ite_intervalLE]
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  refine Finset.card_bij (fun j _ ↦ (⟨j⟩ : Order.IntervalOrdered M.lo M.hi)) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (Order.intervalOrdered_le_iff M.lo_le_hi ⟨i⟩ ⟨j⟩).mpr hj
  · intro j₁ _ j₂ _ h
    exact congrArg Order.IntervalOrdered.val h
  · rintro ⟨j⟩ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Order.intervalOrdered_le_iff M.lo_le_hi ⟨i⟩ ⟨j⟩).mp hj⟩, rfl⟩

/-- Nonemptiness of the imprecise rank interval: for every label $i$,
$\underline{\sigma}_i \le \overline{\sigma}_i$. -/
theorem lowerImpreciseRank_le_upperImpreciseRank {m : ℕ} (M : MarginalIntervals m) (i : Fin m) :
    lowerImpreciseRank M i ≤ upperImpreciseRank M i := by
  rw [lowerImpreciseRank_eq_minRank, upperImpreciseRank_eq_maxRank]
  let _ := Order.instPartialOrderIntervalOrdered M.lo_le_hi
  exact Order.minRank_le_maxRank (⟨i⟩ : Order.IntervalOrdered M.lo M.hi)

/-- Set $\hat{\mathbb{R}}^{LE}_{\ell_R, \mathfrak{P}}$ of linear extensions of the interval partial
order induced by `M`. -/
@[expose] def linearExtensionSet {m : ℕ} (M : MarginalIntervals m) : Set (Ranking m) :=
  {σ | Order.IsIntervalLinearExt M.lo M.hi
    ((Fin.castOrderIso (Fintype.card_fin m)).toEquiv.trans σ)}

/-- Unfolding formula for `linearExtensionSet`. -/
lemma linearExtensionSet_def {m : ℕ} (M : MarginalIntervals m) :
    linearExtensionSet M =
      {σ | Order.IsIntervalLinearExt M.lo M.hi
        ((Fin.castOrderIso (Fintype.card_fin m)).toEquiv.trans σ)} :=
  rfl

/-- Membership characterization for `linearExtensionSet`. -/
@[simp, grind =]
lemma mem_linearExtensionSet_iff {m : ℕ} (M : MarginalIntervals m) (σ : Ranking m) :
    σ ∈ linearExtensionSet M ↔
      Order.IsIntervalLinearExt M.lo M.hi
        ((Fin.castOrderIso (Fintype.card_fin m)).toEquiv.trans σ) := by
  rw [linearExtensionSet_def M]
  exact Iff.rfl

/-- Position-level characterization for `linearExtensionSet`. -/
lemma mem_linearExtensionSet_iff_forall {m : ℕ} (M : MarginalIntervals m) (σ : Ranking m) :
    σ ∈ linearExtensionSet M ↔ ∀ ⦃a b : Fin m⦄, a < b → M.lo (σ b) ≤ M.hi (σ a) := by
  let eCard := Fin.castOrderIso (Fintype.card_fin m)
  rw [mem_linearExtensionSet_iff, Order.isIntervalLinearExt_iff]
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · have hle := h (eCard.symm.lt_iff_lt.mpr hab)
    simpa [eCard] using hle
  · have hle := h (eCard.lt_iff_lt.mpr hab)
    simpa [eCard] using hle

/-- Set of complete rankings whose one-based label ranks lie in the coordinatewise imprecise rank
box $[M.\mathrm{lowerImpreciseRank}\, i, M.\mathrm{upperImpreciseRank}\, i]$ for every $i$. -/
@[expose] def boxRankSet {m : ℕ} (M : MarginalIntervals m) : Set (Ranking m) :=
  {σ | ∀ i, lowerImpreciseRank M i ≤ (σ.symm i : ℕ) + 1 ∧
    (σ.symm i : ℕ) + 1 ≤ upperImpreciseRank M i}

/-- Unfolding formula for `boxRankSet`. -/
lemma boxRankSet_def {m : ℕ} (M : MarginalIntervals m) :
    boxRankSet M =
      {σ | ∀ i, lowerImpreciseRank M i ≤ (σ.symm i : ℕ) + 1 ∧
        (σ.symm i : ℕ) + 1 ≤ upperImpreciseRank M i} :=
  rfl

/-- Membership characterization for `boxRankSet`. -/
@[simp, grind =]
lemma mem_boxRankSet_iff {m : ℕ} (M : MarginalIntervals m) (σ : Ranking m) :
    σ ∈ boxRankSet M ↔
      ∀ i, lowerImpreciseRank M i ≤ (σ.symm i : ℕ) + 1 ∧
        (σ.symm i : ℕ) + 1 ≤ upperImpreciseRank M i := by
  rw [boxRankSet_def M]
  exact Iff.rfl

/-- Independent joint distribution constructed from a ranking $\sigma$ by assigning each label
$\sigma(k)$ the cumulative prefix minimum $\min_{a \le k} M.\mathrm{hi}\,(\sigma(a))$ of upper
marginal bounds. -/
@[expose] noncomputable def alg2Dist {m : ℕ} (M : MarginalIntervals m) (σ : Ranking m) :
    LabelVec m → ℝ :=
  indepJointDist
    (Order.intervalSelector M.hi ((Fin.castOrderIso (Fintype.card_fin m)).toEquiv.trans σ))

/-- Unfolding formula for `alg2Dist`. -/
lemma alg2Dist_def {m : ℕ} (M : MarginalIntervals m) (σ : Ranking m) :
    alg2Dist M σ =
      indepJointDist
        (Order.intervalSelector M.hi ((Fin.castOrderIso (Fintype.card_fin m)).toEquiv.trans σ)) :=
  rfl

/-- Marginal relevance probability of `alg2Dist M σ` at label $i$. -/
@[simp, grind =]
lemma alg2Dist_marginal {m : ℕ} (M : MarginalIntervals m) (σ : Ranking m) (i : Fin m) :
    marginalProb (alg2Dist M σ) i =
      Order.intervalSelector M.hi ((Fin.castOrderIso (Fintype.card_fin m)).toEquiv.trans σ) i := by
  rw [alg2Dist_def M, marginalProb_indepJointDist]

/-- For any interval linear extension $\sigma \in \mathrm{linearExtensionSet}\, M$, the distribution
`alg2Dist M σ` belongs to `indepCredalSet M`. -/
theorem alg2Dist_mem_indepCredalSet {m : ℕ} (M : MarginalIntervals m) {σ : Ranking m}
    (hσ : σ ∈ linearExtensionSet M) :
    alg2Dist M σ ∈ indepCredalSet M := by
  rw [alg2Dist_def]
  refine indepJointDist_mem_indepCredalSet M fun i ↦ ?_
  rw [mem_linearExtensionSet_iff] at hσ
  let τ : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    (Fin.castOrderIso (Fintype.card_fin m)).toEquiv.trans σ
  have hlo := Order.le_prefixMin_of_isIntervalLinearExt M.lo_le_hi hσ (τ.symm i)
  have hhi := Order.prefixMin_le_hi M.hi τ (τ.symm i)
  rw [← Order.intervalSelector_apply M.hi τ (τ.symm i), Equiv.apply_symm_apply] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- For any ranking $\sigma$, $\sigma$ is Bayes-optimal for `alg2Dist M σ` under `rankLoss`. -/
theorem isBayesOptimal_alg2Dist {m : ℕ} (M : MarginalIntervals m) (σ : Ranking m) :
    IsBayesOptimal (alg2Dist M σ) rankLoss σ := by
  rw [isBayesOptimal_rankLoss_iff_antitone]
  intro a b hab
  dsimp only
  let eCard := Fin.castOrderIso (Fintype.card_fin m)
  let τ : Fin (Fintype.card (Fin m)) ≃ Fin m := eCard.toEquiv.trans σ
  have ha : σ a = τ (eCard.symm a) := by simp [τ]
  have hb : σ b = τ (eCard.symm b) := by simp [τ]
  rw [alg2Dist_marginal, alg2Dist_marginal, ha, hb,
    Order.intervalSelector_apply, Order.intervalSelector_apply]
  exact Order.prefixMin_antitone M.hi τ (eCard.symm.le_iff_le.mpr hab)

/-- For any interval linear extension $\sigma \in \mathrm{linearExtensionSet}\, M$, `alg2Dist M σ`
lies in `indepCredalSet M` and $\sigma$ is Bayes-optimal for `alg2Dist M σ` under `rankLoss`. -/
theorem alg2Dist_mem_and_isBayesOptimal {m : ℕ} (M : MarginalIntervals m) {σ : Ranking m}
    (hσ : σ ∈ linearExtensionSet M) :
    alg2Dist M σ ∈ indepCredalSet M ∧ IsBayesOptimal (alg2Dist M σ) rankLoss σ :=
  ⟨alg2Dist_mem_indepCredalSet M hσ, isBayesOptimal_alg2Dist M σ⟩

/-- Exact equality between the linear extensions of the interval partial order and the E-admissible
rankings for `rankLoss` over `indepCredalSet M`. -/
theorem linearExtensionSet_eq_eAdmissibleSet {m : ℕ} (M : MarginalIntervals m) :
    linearExtensionSet M = eAdmissibleSet rankLoss (indepCredalSet M) := by
  ext σ
  rw [mem_linearExtensionSet_iff, mem_eAdmissibleSet_iff]
  constructor
  · intro hσ
    exact ⟨alg2Dist M σ, alg2Dist_mem_and_isBayesOptimal M hσ⟩
  · rintro ⟨P, ⟨q, hq, rfl⟩, hopt⟩
    rw [isBayesOptimal_rankLoss_iff_antitone] at hopt
    let eCard := Fin.castOrderIso (Fintype.card_fin m)
    let τ : Fin (Fintype.card (Fin m)) ≃ Fin m := eCard.toEquiv.trans σ
    have hant : Antitone (q ∘ τ) := by
      intro a b hab
      have h := hopt (eCard.le_iff_le.mpr hab)
      dsimp only at h
      rw [marginalProb_indepJointDist, marginalProb_indepJointDist] at h
      exact h
    exact (Order.isIntervalLinearExt_iff_exists_antitone_selector M.lo_le_hi τ).mpr
      ⟨q, hq, hant⟩

/-- Necessity of the imprecise rank interval: every E-admissible ranking places each label $i$ in
$[\underline{\sigma}_i, \overline{\sigma}_i]$. -/
theorem rank_mem_impreciseRank_of_mem_eAdmissibleSet {m : ℕ} (M : MarginalIntervals m)
    {σ : Ranking m} (hσ : σ ∈ eAdmissibleSet rankLoss (indepCredalSet M)) (i : Fin m) :
    lowerImpreciseRank M i ≤ (σ.symm i : ℕ) + 1 ∧
      (σ.symm i : ℕ) + 1 ≤ upperImpreciseRank M i := by
  rw [← linearExtensionSet_eq_eAdmissibleSet, mem_linearExtensionSet_iff] at hσ
  rw [lowerImpreciseRank_eq_minRank, upperImpreciseRank_eq_maxRank]
  have hmem := Order.rank_mem_interval_of_isIntervalLinearExt M.lo_le_hi hσ i
  have hval :
      (((Fin.castOrderIso (Fintype.card_fin m)).toEquiv.trans σ).symm i : ℕ) =
        (σ.symm i : ℕ) :=
    rfl
  simpa only [hval] using hmem

/-- Patil–Taillie intermediate rank attainment for E-admissible rankings: for every label $i$ and
every integer rank $r \in [\underline{\sigma}_i, \overline{\sigma}_i]$, there exists an
E-admissible ranking $\sigma$ assigning label $i$ rank $r$. -/
theorem exists_mem_eAdmissibleSet_rank_eq {m : ℕ} (M : MarginalIntervals m) (i : Fin m)
    (r : ℕ) (hlo : lowerImpreciseRank M i ≤ r) (hhi : r ≤ upperImpreciseRank M i) :
    ∃ σ ∈ eAdmissibleSet rankLoss (indepCredalSet M), (σ.symm i : ℕ) + 1 = r := by
  rw [lowerImpreciseRank_eq_minRank] at hlo
  rw [upperImpreciseRank_eq_maxRank] at hhi
  let _ := Order.instPartialOrderIntervalOrdered M.lo_le_hi
  obtain ⟨e, he, hsymm⟩ :=
    Order.exists_isLinearExtension_rank_eq (⟨i⟩ : Order.IntervalOrdered M.lo M.hi) r hlo hhi
  have hcard : Fintype.card (Order.IntervalOrdered M.lo M.hi) = m :=
    (Order.card_intervalOrdered M.lo M.hi).trans (Fintype.card_fin m)
  let σ : Ranking m :=
    (Fin.castOrderIso hcard).symm.toEquiv.trans (e.trans (Order.intervalOrderedEquiv M.lo M.hi))
  have hlin : σ ∈ linearExtensionSet M := by
    rw [mem_linearExtensionSet_iff, Order.isIntervalLinearExt_iff_isLinearExtension M.lo_le_hi,
      Equiv.isLinearExtension_iff]
    intro a b hab
    let eIso : Fin (Fintype.card (Fin m)) ≃o Fin (Fintype.card (Order.IntervalOrdered M.lo M.hi)) :=
      (Fin.castOrderIso (Fintype.card_fin m)).trans (Fin.castOrderIso hcard).symm
    have hcomp :
        (((Fin.castOrderIso (Fintype.card_fin m)).toEquiv.trans σ).trans
            (Order.intervalOrderedEquiv M.lo M.hi).symm) =
          eIso.toEquiv.trans e := by
      ext x
      rfl
    rw [hcomp, Equiv.trans_apply, Equiv.trans_apply] at hab
    exact eIso.le_iff_le.mp (he hab)
  rw [← linearExtensionSet_eq_eAdmissibleSet]
  refine ⟨σ, hlin, ?_⟩
  have hval : (σ.symm i : ℕ) = (e.symm ⟨i⟩ : ℕ) := rfl
  rw [hval, hsymm]

/-! ### Five-label numerical example -/

/-- Five-label marginal interval instance with intervals $[0.3, 0.5]$, $[0.1, 0.2]$,
$[0.15, 0.45]$, $[0.4, 0.65]$, $[0.8, 0.9]$. -/
@[expose] noncomputable def exaIntervals : MarginalIntervals 5 where
  lo := ![3 / 10, 1 / 10, 15 / 100, 4 / 10, 8 / 10]
  hi := ![5 / 10, 2 / 10, 45 / 100, 65 / 100, 9 / 10]
  nonneg_lo := fun i ↦ by fin_cases i <;> norm_num
  lo_le_hi := fun i ↦ by fin_cases i <;> norm_num
  hi_le_one := fun i ↦ by fin_cases i <;> norm_num

/-- Explicit precedence matrix $\zeta$ for `exaIntervals`. -/
theorem exaZetaMatrix_eq (i j : Fin 5) :
    zetaMatrix exaIntervals i j =
      (![ ![1, 1, 0, 0, 0],
          ![0, 1, 0, 0, 0],
          ![0, 0, 1, 0, 0],
          ![0, 1, 0, 1, 0],
          ![1, 1, 1, 1, 1] ] : Fin 5 → Fin 5 → ℕ) i j := by
  rw [zetaMatrix_def]
  fin_cases i <;> fin_cases j <;> dsimp [exaIntervals] <;> split_ifs <;> norm_num

/-- Explicit lower imprecise ranks $(2, 4, 2, 2, 1)$ for `exaIntervals`. -/
theorem exaLowerImpreciseRank_eq (i : Fin 5) :
    lowerImpreciseRank exaIntervals i = (![2, 4, 2, 2, 1] : Fin 5 → ℕ) i := by
  rw [lowerImpreciseRank_def]
  simp_rw [exaZetaMatrix_eq]
  fin_cases i <;> decide

/-- Explicit upper imprecise ranks $(4, 5, 5, 4, 1)$ for `exaIntervals`. -/
theorem exaUpperImpreciseRank_eq (i : Fin 5) :
    upperImpreciseRank exaIntervals i = (![4, 5, 5, 4, 1] : Fin 5 → ℕ) i := by
  rw [upperImpreciseRank_def]
  simp_rw [exaZetaMatrix_eq]
  fin_cases i <;> decide

/-! ### Coordinatewise rank box, Maximality = E-admissibility, and convex hull -/

/-- Every E-admissible ranking lies in the coordinatewise imprecise rank box `boxRankSet M`. -/
theorem eAdmissibleSet_subset_boxRankSet {m : ℕ} (M : MarginalIntervals m) :
    eAdmissibleSet rankLoss (indepCredalSet M) ⊆ boxRankSet M := by
  intro σ hσ
  rw [mem_boxRankSet_iff]
  exact rank_mem_impreciseRank_of_mem_eAdmissibleSet M hσ

/-- Counterexample showing that `boxRankSet M` strictly contains `eAdmissibleSet rankLoss
(indepCredalSet M)` for $m = 4$: with marginal intervals $[0, 1/4], [1/2, 3/4], [0, 1], [0, 1]$,
the ranking $2 \succ 0 \succ 1 \succ 3$ places every label inside its imprecise rank interval yet
reverses the strict precedence $1 \succ 0$ and is not E-admissible. -/
theorem exists_boxRankSet_not_mem_eAdmissibleSet :
    ∃ (M : MarginalIntervals 4) (σ : Ranking 4),
      σ ∈ boxRankSet M ∧ σ ∉ eAdmissibleSet rankLoss (indepCredalSet M) := by
  let M : MarginalIntervals 4 :=
    { lo := ![0, 1 / 2, 0, 0]
      hi := ![1 / 4, 3 / 4, 1, 1]
      nonneg_lo := fun i ↦ by fin_cases i <;> norm_num
      lo_le_hi := fun i ↦ by fin_cases i <;> norm_num
      hi_le_one := fun i ↦ by fin_cases i <;> norm_num }
  let σ : Ranking 4 := (Equiv.swap (1 : Fin 4) 2).trans (Equiv.swap (0 : Fin 4) 2)
  have hzeta : ∀ i j : Fin 4,
      zetaMatrix M i j = if (i = 1 ∧ j = 0) ∨ i = j then 1 else 0 := by
    intro i j
    rw [zetaMatrix_def]
    fin_cases i <;> fin_cases j <;> dsimp [M] <;> split_ifs <;> norm_num
  refine ⟨M, σ, ?_, ?_⟩
  · rw [mem_boxRankSet_iff]
    intro i
    rw [lowerImpreciseRank_def, upperImpreciseRank_def]
    simp_rw [hzeta]
    fin_cases i <;> decide
  · rw [← linearExtensionSet_eq_eAdmissibleSet, mem_linearExtensionSet_iff_forall]
    intro h
    have hle := h (by decide : (1 : Fin 4) < 2)
    have h1 : σ 1 = 0 := by decide
    have h2 : σ 2 = 1 := by decide
    rw [h1, h2] at hle
    norm_num [M] at hle

/-- Equality of E-admissibility and Maximality for `rankLoss` over the independent interval
probability set `indepCredalSet M`. -/
theorem eAdmissibleSet_indepCredalSet_eq_maximalSet {m : ℕ} (M : MarginalIntervals m) :
    eAdmissibleSet rankLoss (indepCredalSet M) = maximalSet rankLoss (indepCredalSet M) := by
  refine le_antisymm (eAdmissibleSet_subset_maximalSet (isProbSet_indepCredalSet M) rankLoss) ?_
  rw [← linearExtensionSet_eq_eAdmissibleSet]
  intro σ hσ
  rw [mem_linearExtensionSet_iff_forall]
  intro a b hab
  by_contra! hlt
  have hpref : HeuristicPref (indepCredalSet M) (σ b) (σ a) := by
    classical
    rw [heuristicPref_iff, upperProb_indepCredalSet, lowerProb_indepCredalSet]
    exact hlt
  have hord := maximalSet_rankLoss_subset_heuristic (isProbSet_indepCredalSet M) hσ hpref
  rw [prefers_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hord
  exact lt_asymm hab hord

private lemma convex_isProbDist_set (m : ℕ) :
    Convex ℝ {P : LabelVec m → ℝ | ProbabilityTheory.IsProbDist P} := by
  intro P₀ hP₀ P₁ hP₁ a b ha hb hab
  change ProbabilityTheory.IsProbDist P₀ at hP₀
  change ProbabilityTheory.IsProbDist P₁ at hP₁
  change ProbabilityTheory.IsProbDist (a • P₀ + b • P₁)
  rw [ProbabilityTheory.isProbDist_iff] at hP₀ hP₁ ⊢
  refine ⟨fun y ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hP₀.1 y)) (mul_nonneg hb (hP₁.1 y))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP₀.2, hP₁.2, mul_one, hab]

private lemma isProbSet_convexHull {m : ℕ} {Pset : Set (LabelVec m → ℝ)}
    (hPset : IsProbSet Pset) :
    IsProbSet (convexHull ℝ Pset) := by
  rw [isProbSet_iff] at hPset ⊢
  refine ⟨hPset.1.mono (subset_convexHull ℝ Pset), ?_⟩
  exact convexHull_min (fun P hP ↦ hPset.2 P hP) (convex_isProbDist_set m)

/-- Taking the convex hull of `indepCredalSet M` yields a convex credal set (`IsCredalSet`). -/
theorem isCredalSet_convexHull_indepCredalSet {m : ℕ} (M : MarginalIntervals m) :
    IsCredalSet (convexHull ℝ (indepCredalSet M)) :=
  (isCredalSet_iff _).mpr
    ⟨isProbSet_convexHull (isProbSet_indepCredalSet M), convex_convexHull ℝ (indepCredalSet M)⟩

/-- Maximality over the convex hull of `indepCredalSet M` coincides with Maximality over
`indepCredalSet M`. -/
theorem maximalSet_convexHull_indepCredalSet_eq {m : ℕ} (M : MarginalIntervals m)
    (ℓ : Ranking m → LabelVec m → ℝ) :
    maximalSet ℓ (convexHull ℝ (indepCredalSet M)) = maximalSet ℓ (indepCredalSet M) := by
  have hS := isProbSet_indepCredalSet M
  have hconv := (isCredalSet_convexHull_indepCredalSet M).1
  ext σ
  simp only [mem_maximalSet_iff, maximalPref_iff, lowerExp_def]
  refine forall_congr' fun σ' ↦ not_congr ?_
  let f : LabelVec m → ℝ := fun y ↦ ℓ σ y - ℓ σ' y
  let L : (LabelVec m → ℝ) → ℝ := fun P ↦ ∑ y : LabelVec m, P y * f y
  have hL_lin : ∀ (P₀ P₁ : LabelVec m → ℝ) (a b : ℝ),
      L (a • P₀ + b • P₁) = a * L P₀ + b * L P₁ := by
    intro P₀ P₁ a b
    simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsInf_eq : sInf (L '' convexHull ℝ (indepCredalSet M)) = sInf (L '' indepCredalSet M) := by
    refine le_antisymm ?_ ?_
    · exact csInf_le_csInf (bddBelow_expImage hconv f) (hS.1.image L)
        (Set.image_mono (subset_convexHull ℝ (indepCredalSet M)))
    · let c := sInf (L '' indepCredalSet M)
      have hconv_half : Convex ℝ {P : LabelVec m → ℝ | c ≤ L P} := by
        intro P₀ hP₀ P₁ hP₁ a b ha hb hab
        change c ≤ L (a • P₀ + b • P₁)
        rw [hL_lin]
        have h1 : a * c ≤ a * L P₀ := mul_le_mul_of_nonneg_left hP₀ ha
        have h2 : b * c ≤ b * L P₁ := mul_le_mul_of_nonneg_left hP₁ hb
        calc
          c = (a + b) * c := by rw [hab, one_mul]
          _ = a * c + b * c := add_mul a b c
          _ ≤ a * L P₀ + b * L P₁ := add_le_add h1 h2
      have hsub : indepCredalSet M ⊆ {P : LabelVec m → ℝ | c ≤ L P} := fun P hP ↦
        csInf_le (bddBelow_expImage hS f) ⟨P, hP, rfl⟩
      have hsub_conv := convexHull_min hsub hconv_half
      refine le_csInf (hconv.1.image L) ?_
      rintro _ ⟨P, hP, rfl⟩
      exact hsub_conv hP
  change 0 < sInf (L '' convexHull ℝ (indepCredalSet M)) ↔ 0 < sInf (L '' indepCredalSet M)
  rw [hsInf_eq]

/-- E-admissibility for `rankLoss` over the convex hull of `indepCredalSet M` coincides with
E-admissibility over `indepCredalSet M`. -/
theorem eAdmissibleSet_convexHull_indepCredalSet_eq {m : ℕ} (M : MarginalIntervals m) :
    eAdmissibleSet rankLoss (convexHull ℝ (indepCredalSet M)) =
      eAdmissibleSet rankLoss (indepCredalSet M) := by
  refine le_antisymm ?_ ?_
  · calc
      eAdmissibleSet rankLoss (convexHull ℝ (indepCredalSet M))
        ⊆ maximalSet rankLoss (convexHull ℝ (indepCredalSet M)) :=
          eAdmissibleSet_subset_maximalSet (isCredalSet_convexHull_indepCredalSet M).1 rankLoss
      _ = maximalSet rankLoss (indepCredalSet M) :=
          maximalSet_convexHull_indepCredalSet_eq M rankLoss
      _ = eAdmissibleSet rankLoss (indepCredalSet M) :=
          (eAdmissibleSet_indepCredalSet_eq_maximalSet M).symm
  · intro σ ⟨P, hP, hopt⟩
    exact ⟨P, subset_convexHull ℝ (indepCredalSet M) hP, hopt⟩

attribute [nolint defsWithUnderscore] MarginalIntervals.lo MarginalIntervals.hi indepJointDist
  indepCredalSet posDiffSet worstCaseMarginal zetaMatrix lowerImpreciseRank upperImpreciseRank
  linearExtensionSet boxRankSet alg2Dist exaIntervals

end Papers.arxiv_2210_08576
