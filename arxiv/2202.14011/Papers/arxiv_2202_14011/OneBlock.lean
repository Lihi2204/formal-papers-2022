module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Måns Karlsson, Ola Hössjer, "Classification
   Under Partial Reject Options", arXiv:2202.14011v1, https://arxiv.org/abs/2202.14011. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_14011.StatisticalModel
public import PaperLib.Order.Monotone.DiscreteConvex
public import TauCeti.Probability.Distributions.Mixture.Basic
public import TauCeti.Probability.Quantile

/-!
# Partial Rejection for One Homogeneous Block of Categories

Formalization of Section 3 of Karlsson and Hössjer, *Classification Under
Partial Reject Options* (`arXiv:2202.14011v1`), covering permutation-invariant and size-penalized
reward functions, $m$-most-probable ($m$-MP) classifiers, optimality of $m$-MP classifiers, Ripley's
reject-option classifier, convex penalty simplification, proportion-based reward functions, and
conformal prediction via mixture score quantiles.

## Main declarations

* `Papers.arxiv_2202_14011.IsPermInvariantReward`,
  `Papers.arxiv_2202_14011.sizePenalizedReward`,
  `Papers.arxiv_2202_14011.isPermInvariantReward_sizePenalizedReward`: permutation-invariant
  reward predicate and size-penalized reward functions $R(\mathcal{I}, i) = 1(i \in \mathcal{I}) -
  g(|\mathcal{I}|)$.
* `Papers.arxiv_2202_14011.mMPClassifier`, `Papers.arxiv_2202_14011.topKSum`,
  `Papers.arxiv_2202_14011.sum_subset_le_topKSum`,
  `Papers.arxiv_2202_14011.isBayesOptimalAt_sizePenalizedReward_mMPClassifier`,
  `Papers.arxiv_2202_14011.expectedReward_le_sizePenalizedReward_mMPClassifier`: $m$-MP
  classifiers, top-$m$ posterior sums $v(m; z)$, majorization bound, and pointwise/global Bayes
  optimality.
* `Papers.arxiv_2202_14011.ripleyReward`, `Papers.arxiv_2202_14011.ripleyPenalty`,
  `Papers.arxiv_2202_14011.ripleyClassifier`,
  `Papers.arxiv_2202_14011.isBayesOptimalAt_ripleyReward_ripleyClassifier`,
  `Papers.arxiv_2202_14011.isBayesOptimalAt_ripleyReward_iff_sizePenalizedReward`: Ripley's
  reject-option reward, Bayes-optimality equivalence with its size-penalized representation, and
  optimality of the thresholded reject classifier.
* `Papers.arxiv_2202_14011.convexInclusionIdx`,
  `Papers.arxiv_2202_14011.topKSum_sub_le_convexInclusionIdx`,
  `Papers.arxiv_2202_14011.isBayesOptimalAt_sizePenalizedReward_convexInclusionIdx`: discrete
  convexity simplification for optimal subset cardinality.
* `Papers.arxiv_2202_14011.propPenalty`, `Papers.arxiv_2202_14011.propReward`,
  `Papers.arxiv_2202_14011.propInclusionIdx`,
  `Papers.arxiv_2202_14011.convexInclusionIdx_propPenalty_eq`,
  `Papers.arxiv_2202_14011.mMPClassifier_propInclusionIdx_eq_filter`,
  `Papers.arxiv_2202_14011.isBayesOptimalAt_propReward_mMPClassifier`: proportion-based reward
  functions, threshold representation, and relative-to-MAP reparametrization.
* `Papers.arxiv_2202_14011.linearPenalty`, `Papers.arxiv_2202_14011.conformalInclusionIdx`,
  `Papers.arxiv_2202_14011.conformalClassifier`,
  `Papers.arxiv_2202_14011.conformalScoreLaw`,
  `Papers.arxiv_2202_14011.conformalThreshold`,
  `Papers.arxiv_2202_14011.cdf_conformalScoreLaw`,
  `Papers.arxiv_2202_14011.conformal_coverage_ge_one_sub`,
  `Papers.arxiv_2202_14011.bayesConformal_coverage_ge_one_sub`: conformal prediction regions,
  mixture score distribution functions, quantile thresholds, marginal coverage guarantees, and Bayes
  optimality.
* `Papers.arxiv_2202_14011.exists_nondegenerate_oneBlock_witness`: concrete three-class
  (`Fin 3`) witness verifying all Section 3 constructions.

## Source correspondence

From `Class_part_reject_6.tex`, Section 3 (lines 145--347):

* Definition 1, equations (9), (10): `IsPermInvariantReward`, `sizePenalizedReward`,
  `isPermInvariantReward_sizePenalizedReward`.
* Definition 2, equation (11): `mMPClassifier`, `mem_mMPClassifier_iff`, `card_mMPClassifier`,
  `mMPClassifier_zero`, `mMPClassifier_one_eq_mapSingleton`, `mMPClassifier_full`.
* Proposition 1, equations (12), (13), (14): `topKSum`,
  `sum_mMPClassifier_eq`, `sum_subset_le_topKSum`, `condValue_sizePenalizedReward_eq`,
  `condValue_sizePenalizedReward_le_topKSum`, `condValue_sizePenalizedReward_mMPClassifier`,
  `isBayesOptimalAt_sizePenalizedReward_mMPClassifier`,
  `expectedReward_le_sizePenalizedReward_mMPClassifier`.
* Example 1, equations (15), (16), (17): `ripleyReward`,
  `ripleyPenalty`, `ripleyClassifier`, `ripleyReward_eq_sizePenalizedReward_of_card_mem`,
  `isBayesOptimalAt_ripleyReward_iff_sizePenalizedReward`,
  `isBayesOptimalAt_ripleyReward_ripleyClassifier`, `expectedReward_le_ripleyClassifier`.
* Corollary 1, Remark 1, equations (18), (19), (20):
  `convexInclusionIdx`, `convexInclusionIdx_eq_sup_Icc`, `topKSum_sub_le_convexInclusionIdx`,
  `isBayesOptimalAt_sizePenalizedReward_convexInclusionIdx`,
  `expectedReward_le_sizePenalizedReward_convexInclusionIdx`.
* Example 2, Definition 3, Corollary 2, equations (21), (22), (23), (24), (25): `propPenalty`,
  `propReward`, `isDiscreteConvex_propPenalty`, `propInclusionIdx`,
  `convexInclusionIdx_propPenalty_eq`, `isBayesOptimalAt_propReward_mMPClassifier`,
  `mMPClassifier_propInclusionIdx_eq_filter`, `isBayesOptimalAt_propReward_relThreshold`.
* Example 3, equations (26), (27), (28), (30): `linearPenalty`,
  `conformalInclusionIdx`, `conformalInclusionIdx_eq_card`, `conformalClassifier`,
  `mMPClassifier_conformalInclusionIdx_eq`, `isBayesOptimalAt_sizePenalizedReward_conformal`,
  `conformalClassifier_eq_relThreshold`, `conformalScoreLaw`, `cdf_conformalScoreLaw`,
  `conformalThreshold`, `conformalThreshold_le_iff`, `conformal_coverage_ge_one_sub`,
  `bayesConformal_coverage_ge_one_sub`.

## Formalization Notes

* Section 3, Example 1 (`Class_part_reject_6.tex`, lines 208--237, equations (15)--(17)):
  equation (16) omits $g(0)$ and collides at $N = 1$ (where $1/N < r < 1$ is also empty), and for
  $N \ge 3$ on intermediate subsets $2 \le |\mathcal{I}| \le N - 1$ the rewards (15) and (10)+(16)
  differ pointwise ($0$ vs. $1(i \in \mathcal{I}) - 1$, proved at $N = 3$ by
  `exists_ne_ripleyReward_sizePenalizedReward`). Setting `ripleyPenalty N r 0 = 0` and requiring
  `2 ≤ N` gives exact pointwise agreement on $|\mathcal{I}| \in \{0, 1, N\}$ and at $N = 2$
  (`ripleyReward_eq_sizePenalizedReward_of_card_mem`, `ripleyReward_eq_sizePenalizedReward_two`),
  the bound `sizePenalizedReward (ripleyPenalty N r) ≤ ripleyReward r`
  (`sizePenalizedReward_ripleyPenalty_le_ripleyReward`), and exact Bayes-optimality equivalence for
  `2 ≤ N` and `1 / N < r` (`isBayesOptimalAt_ripleyReward_iff_sizePenalizedReward`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Papers.arxiv_2202_14011

/-! ### Permutation-invariant and size-penalized reward functions -/

section InvariantRewards

variable {κ : Type*} [DecidableEq κ]

private lemma mem_image_perm_iff (τ : Equiv.Perm κ) (I : Finset κ) (i : κ) :
    τ i ∈ I.image τ ↔ i ∈ I :=
  ⟨fun h ↦ let ⟨_, hj, hji⟩ := Finset.mem_image.mp h; τ.injective hji ▸ hj,
   fun h ↦ Finset.mem_image_of_mem τ h⟩

/-- A reward function $R : \mathcal{P}(\kappa) \times \kappa \to \mathbb{R}$ is
permutation-invariant if relabeling both $\mathcal{I}$ and $i$ by any permutation $\tau$ of
$\kappa$ preserves $R(\mathcal{I}, i)$. -/
def IsPermInvariantReward (R : Finset κ → κ → ℝ) : Prop :=
  ∀ (τ : Equiv.Perm κ) (I : Finset κ) (i : κ), R (I.image τ) (τ i) = R I i

lemma isPermInvariantReward_def (R : Finset κ → κ → ℝ) :
    IsPermInvariantReward R =
      (∀ (τ : Equiv.Perm κ) (I : Finset κ) (i : κ), R (I.image τ) (τ i) = R I i) := by rfl

@[grind =]
lemma isPermInvariantReward_iff (R : Finset κ → κ → ℝ) :
    IsPermInvariantReward R ↔
      ∀ (τ : Equiv.Perm κ) (I : Finset κ) (i : κ), R (I.image τ) (τ i) = R I i := by rfl

/-- Size-penalized reward function $R(\mathcal{I}, i) = 1(i \in \mathcal{I}) - g(|\mathcal{I}|)$
associated with a cardinality penalty $g : \mathbb{N} \to \mathbb{R}$. -/
def sizePenalizedReward (g : ℕ → ℝ) (I : Finset κ) (i : κ) : ℝ :=
  (if i ∈ I then 1 else 0) - g I.card

lemma sizePenalizedReward_def (g : ℕ → ℝ) :
    sizePenalizedReward (κ := κ) g = fun I i ↦ (if i ∈ I then 1 else 0) - g I.card := by rfl

@[simp, grind =]
lemma sizePenalizedReward_apply (g : ℕ → ℝ) (I : Finset κ) (i : κ) :
    sizePenalizedReward g I i = (if i ∈ I then 1 else 0) - g I.card := by rfl

/-- Every size-penalized reward function is permutation-invariant. -/
theorem isPermInvariantReward_sizePenalizedReward (g : ℕ → ℝ) :
    IsPermInvariantReward (sizePenalizedReward (κ := κ) g) := by
  intro τ I i
  simp only [sizePenalizedReward_apply, Finset.card_image_of_injective I τ.injective,
    mem_image_perm_iff]

/-- The zero-one MAP reward function is permutation-invariant. -/
theorem isPermInvariantReward_mapReward :
    IsPermInvariantReward (mapReward (κ := κ)) := by
  intro τ I i
  rw [mapReward_apply, mapReward_apply]
  have heq : I.image τ = {τ i} ↔ I = {i} := by
    rw [← Finset.image_singleton]
    exact (Finset.image_injective τ.injective).eq_iff
  simp only [heq]

end InvariantRewards

/-! ### The $m$-MP classifiers, top-$m$ posterior sums, and Bayes optimality -/

section MMPClassifier

variable {N : ℕ}

/-- The $m$-most-probable ($m$-MP) classifier $\hat{I}_m$, selecting the $m$ categories with the
largest posterior probabilities via `Tuple.sortDesc p` (or all $N$ categories if $N \le m$). -/
noncomputable def mMPClassifier (p : Fin N → ℝ) (m : ℕ) : Finset (Fin N) :=
  (Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < m).image (Tuple.sortDesc p)

lemma mMPClassifier_def (p : Fin N → ℝ) (m : ℕ) :
    mMPClassifier p m =
      (Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < m).image (Tuple.sortDesc p) := by rfl

@[simp, grind =]
lemma mem_mMPClassifier_iff (p : Fin N → ℝ) (m : ℕ) (i : Fin N) :
    i ∈ mMPClassifier p m ↔ ((Tuple.sortDesc p).symm i : ℕ) < m := by
  rw [mMPClassifier_def, Finset.mem_image]
  exact ⟨fun ⟨_, hk, h⟩ ↦ h ▸ (by simpa using (Finset.mem_filter.mp hk).2),
    fun hi ↦ ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Equiv.apply_symm_apply _ _⟩⟩

private lemma card_filter_lt_eq_min (N m : ℕ) :
    (Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < m).card = min m N := by
  have heq : Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < m) =
      (Finset.range (min m N)).attach.map
        ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) (min_le_right m N)⟩,
          fun x y h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_range, lt_min_iff]
    exact ⟨fun hk ↦ ⟨k.1, ⟨hk, k.2⟩, rfl⟩, fun ⟨_, ⟨ham, _⟩, hk⟩ ↦ hk ▸ ham⟩
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

lemma card_mMPClassifier_eq_min (p : Fin N → ℝ) (m : ℕ) :
    (mMPClassifier p m).card = min m N := by
  rw [mMPClassifier_def, Finset.card_image_of_injective _ (Tuple.sortDesc p).injective,
    card_filter_lt_eq_min]

/-- Whenever $m \le N$, the $m$-MP classifier has exact cardinality $m$. -/
lemma card_mMPClassifier (p : Fin N → ℝ) {m : ℕ} (hm : m ≤ N) :
    (mMPClassifier p m).card = m := by rw [card_mMPClassifier_eq_min, min_eq_left hm]

@[simp]
lemma mMPClassifier_zero (p : Fin N → ℝ) : mMPClassifier p 0 = ∅ := by ext i; simp

/-- The $1$-MP classifier coincides with the singleton MAP classifier `mapSingleton`. -/
lemma mMPClassifier_one_eq_mapSingleton [NeZero N] (p : Fin N → ℝ) :
    mMPClassifier p 1 = mapSingleton p := by
  ext i
  rw [mem_mMPClassifier_iff, mem_mapSingleton_iff, Nat.lt_one_iff, ← Fin.val_zero (n := N),
    Fin.val_inj, Equiv.symm_apply_eq, eq_comm]

/-- Whenever $N \le m$, the $m$-MP classifier selects all categories. -/
lemma mMPClassifier_full (p : Fin N → ℝ) {m : ℕ} (hN : N ≤ m) :
    mMPClassifier p m = Finset.univ := by
  ext i; simp only [mem_mMPClassifier_iff, Finset.mem_univ, iff_true]
  exact lt_of_lt_of_le ((Tuple.sortDesc p).symm i).isLt hN

lemma mMPClassifier_mono (p : Fin N → ℝ) : Monotone (mMPClassifier p) := fun _ _ hm i hi ↦
  (mem_mMPClassifier_iff p _ i).mpr (lt_of_lt_of_le ((mem_mMPClassifier_iff p _ i).mp hi) hm)

/-- Sum of the $m$ largest entries $v(m; z) = \sum_{j=1}^m p_{(N+1-j)}$ of $p : \mathrm{Fin}\,N \to
\mathbb{R}$ (evaluating to $0$ when $m = 0$ and $\sum_i p_i$ when $N \le m$). -/
noncomputable def topKSum (p : Fin N → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < m), orderedDesc p k

lemma topKSum_def (p : Fin N → ℝ) (m : ℕ) :
    topKSum p m =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < m), orderedDesc p k := by rfl

@[simp]
lemma topKSum_zero (p : Fin N → ℝ) : topKSum p 0 = 0 := by rw [topKSum_def]; simp

lemma topKSum_one [NeZero N] (p : Fin N → ℝ) : topKSum p 1 = orderedDesc p 0 := by
  have hfilt : Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < 1) = {0} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, Fin.val_zero]; omega
  rw [topKSum_def, hfilt, Finset.sum_singleton]

lemma topKSum_eq_sum_of_le (p : Fin N → ℝ) {m : ℕ} (hN : N ≤ m) :
    topKSum p m = ∑ i : Fin N, p i := by
  have hfilt : Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < m) = Finset.univ := by
    ext k; simp [lt_of_lt_of_le k.isLt hN]
  rw [topKSum_def, hfilt, sum_orderedDesc_eq_sum]

lemma topKSum_succ_of_lt (p : Fin N → ℝ) {m : ℕ} (hm : m < N) :
    topKSum p (m + 1) = topKSum p m + orderedDesc p ⟨m, hm⟩ := by
  have hfilt : Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < m) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨m, hm⟩ : Fin N) ∉ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < m) := by simp
  rw [topKSum_def, hfilt, Finset.sum_insert hnot, topKSum_def, add_comm]

lemma topKSum_succ_sub_of_lt (p : Fin N → ℝ) {m : ℕ} (hm : m < N) :
    topKSum p (m + 1) - topKSum p m = orderedDesc p ⟨m, hm⟩ := by
  rw [topKSum_succ_of_lt p hm, add_sub_cancel_left]

lemma sum_mMPClassifier_eq (p : Fin N → ℝ) (m : ℕ) :
    ∑ i ∈ mMPClassifier p m, p i = topKSum p m := by
  rw [mMPClassifier_def, Finset.sum_image (fun a _ b _ h ↦ (Tuple.sortDesc p).injective h),
    topKSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ (orderedDesc_apply p k).symm

/-- Majorization upper bound: every subset `I : Finset (Fin N)` satisfies
$\sum_{i \in I} p_i \le v(|I|; z)$. -/
theorem sum_subset_le_topKSum (p : Fin N → ℝ) (I : Finset (Fin N)) :
    ∑ i ∈ I, p i ≤ topKSum p I.card := by
  let e := Tuple.sortDesc p
  let J : Finset (Fin N) := I.image e.symm
  let K : Finset (Fin N) := Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < I.card)
  have hI_le : I.card ≤ N := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ I
  have hJ_card : J.card = I.card := Finset.card_image_of_injective I e.symm.injective
  have hK_card : K.card = I.card := by rw [card_filter_lt_eq_min, min_eq_left hI_le]
  have hsumJ : ∑ i ∈ I, p i = ∑ k ∈ J, orderedDesc p k := by
    rw [Finset.sum_image (fun a _ b _ h ↦ e.symm.injective h)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [orderedDesc_apply, Equiv.apply_symm_apply]
  rw [hsumJ, topKSum_def]
  change ∑ k ∈ J, orderedDesc p k ≤ ∑ k ∈ K, orderedDesc p k
  rcases eq_or_lt_of_le hI_le with hfull | hlt
  · rw [Finset.eq_univ_of_card J (by simp [hJ_card, hfull]),
      Finset.eq_univ_of_card K (by simp [hK_card, hfull])]
  · let m₀ : Fin N := ⟨I.card, hlt⟩
    have hcard_diff : (J \ K).card = (K \ J).card := by
      have h1 := Finset.card_sdiff_add_card_inter J K
      have h2 := Finset.card_sdiff_add_card_inter K J
      rw [Finset.inter_comm K J, hK_card] at h2; rw [hJ_card] at h1; omega
    have hleft : ∑ j ∈ J \ K, orderedDesc p j ≤ ∑ _j ∈ J \ K, orderedDesc p m₀ := by
      refine Finset.sum_le_sum fun j hj ↦ antitone_orderedDesc p ?_
      rw [Fin.le_def]; by_contra hlt_j
      exact (Finset.mem_sdiff.mp hj).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by dsimp [m₀] at hlt_j; omega⟩)
    have hright : ∑ _k ∈ K \ J, orderedDesc p m₀ ≤ ∑ k ∈ K \ J, orderedDesc p k := by
      refine Finset.sum_le_sum fun k hk ↦ antitone_orderedDesc p ?_
      rw [Fin.le_def]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2.le
    have hsdiff_le : ∑ j ∈ J \ K, orderedDesc p j ≤ ∑ k ∈ K \ J, orderedDesc p k :=
      hleft.trans (le_trans (by simp only [Finset.sum_const, nsmul_eq_mul, hcard_diff, le_refl])
        hright)
    have hdisj1 : Disjoint (J \ K) (J ∩ K) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hdisj2 : Disjoint (K \ J) (J ∩ K) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
    have hsplitJ : ∑ j ∈ J, orderedDesc p j =
        (∑ j ∈ J \ K, orderedDesc p j) + ∑ j ∈ J ∩ K, orderedDesc p j := by
      rw [← Finset.sum_union hdisj1, Finset.sdiff_union_inter]
    have hsplitK : ∑ k ∈ K, orderedDesc p k =
        (∑ k ∈ K \ J, orderedDesc p k) + ∑ k ∈ J ∩ K, orderedDesc p k := by
      rw [← Finset.sum_union hdisj2, Finset.inter_comm J K, Finset.sdiff_union_inter]
    rw [hsplitJ, hsplitK]
    exact add_le_add hsdiff_le le_rfl

lemma sum_subset_le_topKSum_of_card_eq (p : Fin N → ℝ) {I : Finset (Fin N)} {m : ℕ}
    (hI : I.card = m) : ∑ i ∈ I, p i ≤ topKSum p m :=
  hI ▸ sum_subset_le_topKSum p I

/-- Conditional value function of `sizePenalizedReward g` when posterior probabilities sum to
$1$: $V(z; \mathcal{I}) = \sum_{i \in \mathcal{I}} p_i - g(|\mathcal{I}|)$. -/
lemma condValue_sizePenalizedReward_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (g : ℕ → ℝ)
    {p : κ → ℝ} (hsum : ∑ i : κ, p i = 1) (I : Finset κ) :
    condValue (sizePenalizedReward g) p I = (∑ i ∈ I, p i) - g I.card := by
  rw [condValue_apply]
  have hterm : ∀ i : κ, sizePenalizedReward g I i * p i =
      (if i ∈ I then p i else 0) - g I.card * p i := fun i ↦ by
    rw [sizePenalizedReward_apply]; by_cases hi : i ∈ I <;> simp [hi, sub_mul]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one,
    Finset.sum_ite_mem, Finset.univ_inter]

theorem condValue_sizePenalizedReward_le_topKSum (g : ℕ → ℝ) {p : Fin N → ℝ}
    (hsum : ∑ i : Fin N, p i = 1) (I : Finset (Fin N)) :
    condValue (sizePenalizedReward g) p I ≤ topKSum p I.card - g I.card := by
  rw [condValue_sizePenalizedReward_eq g hsum]; exact sub_le_sub_right (sum_subset_le_topKSum p I) _

lemma condValue_sizePenalizedReward_mMPClassifier (g : ℕ → ℝ) {p : Fin N → ℝ}
    (hsum : ∑ i : Fin N, p i = 1) {m : ℕ} (hm : m ≤ N) :
    condValue (sizePenalizedReward g) p (mMPClassifier p m) = topKSum p m - g m := by
  rw [condValue_sizePenalizedReward_eq g hsum, card_mMPClassifier p hm, sum_mMPClassifier_eq]

/-- Existence of a maximizer `mStar ≤ N` for `m ↦ topKSum p m - g m`. -/
theorem exists_max_topKSum_sub (N : ℕ) (p : Fin N → ℝ) (g : ℕ → ℝ) :
    ∃ mStar ≤ N, ∀ m ≤ N, topKSum p m - g m ≤ topKSum p mStar - g mStar := by
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  obtain ⟨mStar, hmStar_mem, hmStar_max⟩ :=
    Finset.exists_max_image (Finset.range (N + 1)) (fun m ↦ topKSum p m - g m) hne
  exact ⟨mStar, Nat.lt_succ_iff.mp (Finset.mem_range.mp hmStar_mem),
    fun m hm ↦ hmStar_max m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))⟩

/-- Pointwise Bayes optimality of `mMPClassifier p mStar` when `mStar ≤ N` maximizes
`m ↦ topKSum p m - g m` over `0 ≤ m ≤ N`. -/
theorem isBayesOptimalAt_sizePenalizedReward_mMPClassifier (g : ℕ → ℝ) {p : Fin N → ℝ}
    (hsum : ∑ i : Fin N, p i = 1) {mStar : ℕ} (hmStar : mStar ≤ N)
    (hmax : ∀ m ≤ N, topKSum p m - g m ≤ topKSum p mStar - g mStar) :
    IsBayesOptimalAt (sizePenalizedReward g) p (mMPClassifier p mStar) := by
  intro I
  have hI_le : I.card ≤ N := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ I
  exact (condValue_sizePenalizedReward_le_topKSum g hsum I).trans
    ((hmax I.card hI_le).trans (condValue_sizePenalizedReward_mMPClassifier g hsum hmStar).symm.le)

/-- Any classified subset is Bayes optimal at the zero vector of conditional probabilities. -/
lemma isBayesOptimalAt_zero {κ : Type*} [Fintype κ] (R : Finset κ → κ → ℝ)
    (Istar : Finset κ) : IsBayesOptimalAt R (fun _ ↦ 0) Istar := fun I ↦ by
  simp only [condValue_apply, mul_zero, Finset.sum_const_zero, le_refl]

private lemma isBayesOptimalAt_posterior_of_nonzero {N : ℕ} {Z : Type*}
    (R : Finset (Fin N) → Fin N → ℝ) {π : Fin N → ℝ} {f : Fin N → Z → ℝ}
    (Istar : Z → Finset (Fin N))
    (hopt : ∀ z, bayesMarginalDensity π f z ≠ 0 →
      (∑ i : Fin N, bayesPosterior π f i z = 1) →
      IsBayesOptimalAt R (fun i ↦ bayesPosterior π f i z) (Istar z))
    (z : Z) : IsBayesOptimalAt R (fun i ↦ bayesPosterior π f i z) (Istar z) := by
  by_cases hmarg : bayesMarginalDensity π f z = 0
  · have hzero : (fun i ↦ bayesPosterior π f i z) = fun _ ↦ 0 := by
      ext i; rw [bayesPosterior_apply, hmarg, div_zero]
    rw [hzero]; exact isBayesOptimalAt_zero R (Istar z)
  · exact hopt z hmarg (sum_bayesPosterior_eq_one hmarg)

/-- Global expected-reward Bayes optimality of an observation-dependent `mMPClassifier` rule
choosing a pointwise maximizer `mStar z ≤ N` of `m ↦ topKSum (post z) m - g m`. -/
theorem expectedReward_le_sizePenalizedReward_mMPClassifier {Z : Type*} [MeasurableSpace Z]
    (g : ℕ → ℝ) {π : Fin N → ℝ} {f : Fin N → Z → ℝ} (Ihat : Z → Finset (Fin N))
    (mStar : Z → ℕ) (ν : Measure Z) (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i z, 0 ≤ f i z)
    (hmStar : ∀ z, mStar z ≤ N)
    (hmax : ∀ z m, m ≤ N →
      topKSum (fun i ↦ bayesPosterior π f i z) m - g m ≤
        topKSum (fun i ↦ bayesPosterior π f i z) (mStar z) - g (mStar z))
    (hint_hat : ∀ i, Integrable (fun z ↦ sizePenalizedReward g (Ihat z) i * f i z) ν)
    (hint_star : ∀ i, Integrable
      (fun z ↦ sizePenalizedReward g
        (mMPClassifier (fun j ↦ bayesPosterior π f j z) (mStar z)) i * f i z) ν) :
    expectedReward (sizePenalizedReward g) π f Ihat ν ≤
      expectedReward (sizePenalizedReward g) π f
        (fun z ↦ mMPClassifier (fun j ↦ bayesPosterior π f j z) (mStar z)) ν :=
  expectedReward_le_of_isBayesOptimalAt (sizePenalizedReward g) Ihat _ ν hπ hf
    (isBayesOptimalAt_posterior_of_nonzero (sizePenalizedReward g) _ fun z _ hsum ↦
      isBayesOptimalAt_sizePenalizedReward_mMPClassifier g hsum (hmStar z) (hmax z))
    hint_hat hint_star

end MMPClassifier

/-! ### Example 1: Ripley's reject-option reward and classifier -/

section RipleyReject

/-- Ripley's reject-option reward function awarding `1` for an exact singleton match `{i}`,
`r` for full rejection `Finset.univ` (when `I.card ≠ 1`), and `0` for all other subset sizes. -/
def ripleyReward {κ : Type*} [Fintype κ] [DecidableEq κ] (r : ℝ)
    (I : Finset κ) (i : κ) : ℝ :=
  if I.card = 1 then (if i ∈ I then 1 else 0) else if I = Finset.univ then r else 0

lemma ripleyReward_def {κ : Type*} [Fintype κ] [DecidableEq κ] (r : ℝ) :
    ripleyReward (κ := κ) r = fun I i ↦
      if I.card = 1 then (if i ∈ I then 1 else 0) else if I = Finset.univ then r else 0 := by rfl

@[simp, grind =]
lemma ripleyReward_apply {κ : Type*} [Fintype κ] [DecidableEq κ] (r : ℝ)
    (I : Finset κ) (i : κ) :
    ripleyReward r I i =
      if I.card = 1 then (if i ∈ I then 1 else 0) else if I = Finset.univ then r else 0 := by rfl

/-- Ripley's reject-option reward function is permutation-invariant. -/
theorem isPermInvariantReward_ripleyReward {κ : Type*} [Fintype κ] [DecidableEq κ] (r : ℝ) :
    IsPermInvariantReward (ripleyReward (κ := κ) r) := by
  intro τ I i
  have huniv : I.image τ = Finset.univ ↔ I = Finset.univ := by
    conv_lhs => rw [← Finset.image_univ_of_surjective τ.surjective]
    exact (Finset.image_injective τ.injective).eq_iff
  simp only [ripleyReward_apply, Finset.card_image_of_injective I τ.injective,
    mem_image_perm_iff, huniv]

/-- Penalty function `g` corresponding to Ripley's reject option on `N` categories. -/
def ripleyPenalty (N : ℕ) (r : ℝ) (m : ℕ) : ℝ :=
  if m ≤ 1 then 0 else if m = N then 1 - r else 1

lemma ripleyPenalty_def (N : ℕ) (r : ℝ) :
    ripleyPenalty N r = fun m ↦ if m ≤ 1 then 0 else if m = N then 1 - r else 1 := by rfl

@[simp, grind =]
lemma ripleyPenalty_apply (N : ℕ) (r : ℝ) (m : ℕ) :
    ripleyPenalty N r m = if m ≤ 1 then 0 else if m = N then 1 - r else 1 := by rfl

/-- Pointwise agreement between `ripleyReward r` and `sizePenalizedReward (ripleyPenalty N r)` for
subset sizes `|I| ∈ {0, 1, N}` when `2 ≤ N`. -/
theorem ripleyReward_eq_sizePenalizedReward_of_card_mem {N : ℕ} (hN : 2 ≤ N) (r : ℝ)
    {I : Finset (Fin N)} (hcard : I.card = 0 ∨ I.card = 1 ∨ I.card = N) (i : Fin N) :
    ripleyReward r I i = sizePenalizedReward (ripleyPenalty N r) I i := by
  rw [ripleyReward_apply, sizePenalizedReward_apply, ripleyPenalty_apply]
  rcases hcard with h0 | h1 | hfull
  · have hI_ne : I ≠ Finset.univ := fun h ↦ by
      have : I.card = N := by rw [h, Finset.card_univ, Fintype.card_fin]
      omega
    have hnot : i ∉ I := Finset.card_eq_zero.mp h0 ▸ Finset.notMem_empty i
    simp [h0, hI_ne, hnot]
  · simp [h1]
  · have hI_univ : I = Finset.univ := Finset.eq_univ_of_card I (by simpa [Fintype.card_fin])
    have hN1 : N ≠ 1 := by omega
    have hN_le1 : ¬ N ≤ 1 := by omega
    simp [hI_univ, hN1, hN_le1]

/-- When `N = 2`, `ripleyReward r` and `sizePenalizedReward (ripleyPenalty 2 r)` agree
identically. -/
theorem ripleyReward_eq_sizePenalizedReward_two (r : ℝ) (I : Finset (Fin 2)) (i : Fin 2) :
    ripleyReward r I i = sizePenalizedReward (ripleyPenalty 2 r) I i :=
  ripleyReward_eq_sizePenalizedReward_of_card_mem (le_refl 2) r (by
    have hle : I.card ≤ 2 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ I
    omega) i

/-- For `2 ≤ N`, `sizePenalizedReward (ripleyPenalty N r) I i ≤ ripleyReward r I i` everywhere. -/
theorem sizePenalizedReward_ripleyPenalty_le_ripleyReward {N : ℕ} (hN : 2 ≤ N) (r : ℝ)
    (I : Finset (Fin N)) (i : Fin N) :
    sizePenalizedReward (ripleyPenalty N r) I i ≤ ripleyReward r I i := by
  by_cases hcard : I.card = 0 ∨ I.card = 1 ∨ I.card = N
  · exact (ripleyReward_eq_sizePenalizedReward_of_card_mem hN r hcard i).symm.le
  · have hnot1 : I.card ≠ 1 := fun h ↦ hcard (Or.inr (Or.inl h))
    have hnot_le1 : ¬ I.card ≤ 1 := fun h ↦ hcard (by omega)
    have hnotN : I.card ≠ N := fun h ↦ hcard (Or.inr (Or.inr h))
    have hnot_univ : I ≠ Finset.univ := fun h ↦
      hnotN (by rw [h, Finset.card_univ, Fintype.card_fin])
    rw [ripleyReward_apply, sizePenalizedReward_apply, ripleyPenalty_apply]
    simp only [hnot1, ↓reduceIte, hnot_univ, hnot_le1, hnotN]
    split_ifs <;> norm_num

/-- For `N = 3`, `ripleyReward` and `sizePenalizedReward (ripleyPenalty 3 r)` differ pointwise on
an intermediate-cardinality subset `{0, 1}` when the true category is `2`. -/
theorem exists_ne_ripleyReward_sizePenalizedReward (r : ℝ) :
    ∃ (I : Finset (Fin 3)) (i : Fin 3),
      ripleyReward r I i ≠ sizePenalizedReward (ripleyPenalty 3 r) I i := by
  refine ⟨{0, 1}, 2, ?_⟩
  rw [ripleyReward_apply, sizePenalizedReward_apply, ripleyPenalty_apply]
  have h1 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have h2 : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h3 : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
  simp [h1, h2, h3]

/-- Ripley's thresholded reject-option classifier: returns `mapSingleton p` when $p_{(N)} > r$,
and `Finset.univ` otherwise. -/
noncomputable def ripleyClassifier {N : ℕ} [NeZero N] (r : ℝ) (p : Fin N → ℝ) : Finset (Fin N) :=
  if orderedDesc p 0 > r then mapSingleton p else Finset.univ

lemma ripleyClassifier_def {N : ℕ} [NeZero N] (r : ℝ) (p : Fin N → ℝ) :
    ripleyClassifier r p = if orderedDesc p 0 > r then mapSingleton p else Finset.univ := by rfl

@[simp, grind =]
lemma ripleyClassifier_apply {N : ℕ} [NeZero N] (r : ℝ) (p : Fin N → ℝ) :
    ripleyClassifier r p = if orderedDesc p 0 > r then mapSingleton p else Finset.univ := by rfl

lemma ripleyClassifier_eq_mMPClassifier {N : ℕ} [NeZero N] (r : ℝ) (p : Fin N → ℝ) :
    ripleyClassifier r p = mMPClassifier p (if orderedDesc p 0 > r then 1 else N) := by
  rw [ripleyClassifier_apply]; split_ifs
  · exact (mMPClassifier_one_eq_mapSingleton p).symm
  · exact (mMPClassifier_full p (le_refl N)).symm

lemma condValue_ripleyReward_singleton {N : ℕ} (r : ℝ) (p : Fin N → ℝ) (j : Fin N) :
    condValue (ripleyReward r) p {j} = p j := by
  rw [condValue_apply]
  have hterm : ∀ i : Fin N, ripleyReward r ({j} : Finset (Fin N)) i * p i =
      if i = j then p j else 0 := fun i ↦ by
    rw [ripleyReward_apply]; simp only [Finset.card_singleton, ↓reduceIte, Finset.mem_singleton]
    split_ifs with hij <;> [subst hij; skip] <;> ring
  simp_rw [hterm]; simp

lemma condValue_ripleyReward_univ {N : ℕ} (hN : 2 ≤ N) (r : ℝ) {p : Fin N → ℝ}
    (hsum : ∑ i : Fin N, p i = 1) : condValue (ripleyReward r) p Finset.univ = r := by
  have hne : (Finset.univ : Finset (Fin N)).card ≠ 1 := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  rw [condValue_apply]; simp only [ripleyReward_apply, hne, ↓reduceIte]
  rw [← Finset.mul_sum, hsum, mul_one]

lemma condValue_ripleyReward_eq_zero {N : ℕ} (r : ℝ) (p : Fin N → ℝ) {I : Finset (Fin N)}
    (h1 : I.card ≠ 1) (huniv : I ≠ Finset.univ) : condValue (ripleyReward r) p I = 0 := by
  rw [condValue_apply]; simp [ripleyReward_apply, h1, huniv]

lemma condValue_ripleyReward_ripleyClassifier {N : ℕ} [NeZero N] (hN : 2 ≤ N) (r : ℝ)
    {p : Fin N → ℝ} (hsum : ∑ i : Fin N, p i = 1) :
    condValue (ripleyReward r) p (ripleyClassifier r p) = max (orderedDesc p 0) r := by
  rw [ripleyClassifier_apply]
  split_ifs with hgt
  · rw [mapSingleton_def, condValue_ripleyReward_singleton, ← orderedDesc_apply p 0,
      max_eq_left hgt.le]
  · rw [condValue_ripleyReward_univ hN r hsum, max_eq_right (not_lt.mp hgt)]

theorem condValue_ripleyReward_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) {r : ℝ}
    (hr : 1 / (N : ℝ) < r) {p : Fin N → ℝ} (hsum : ∑ i : Fin N, p i = 1)
    (I : Finset (Fin N)) :
    condValue (ripleyReward r) p I ≤ max (orderedDesc p 0) r := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) hN
  have hr_pos : 0 < r := lt_trans (one_div_pos.mpr hNpos) hr
  by_cases h1 : I.card = 1
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
    rw [condValue_ripleyReward_singleton]
    exact (le_orderedDesc_zero p j).trans (le_max_left _ _)
  · by_cases huniv : I = Finset.univ
    · rw [huniv, condValue_ripleyReward_univ hN r hsum]; exact le_max_right _ _
    · rw [condValue_ripleyReward_eq_zero r p h1 huniv]; exact hr_pos.le.trans (le_max_right _ _)

/-- Bayes optimality of `ripleyClassifier r p` for `ripleyReward r` when `2 ≤ N` and
`1 / N < r`. -/
theorem isBayesOptimalAt_ripleyReward_ripleyClassifier {N : ℕ} [NeZero N] (hN : 2 ≤ N) {r : ℝ}
    (hr : 1 / (N : ℝ) < r) {p : Fin N → ℝ} (hsum : ∑ i : Fin N, p i = 1) :
    IsBayesOptimalAt (ripleyReward r) p (ripleyClassifier r p) := fun I ↦
  (condValue_ripleyReward_le hN hr hsum I).trans
    (condValue_ripleyReward_ripleyClassifier hN r hsum).symm.le

lemma condValue_sizePenalizedReward_ripleyPenalty_ripleyClassifier {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (r : ℝ) {p : Fin N → ℝ} (hsum : ∑ i : Fin N, p i = 1) :
    condValue (sizePenalizedReward (ripleyPenalty N r)) p (ripleyClassifier r p) =
      max (orderedDesc p 0) r := by
  have heq : ∀ i : Fin N, sizePenalizedReward (ripleyPenalty N r) (ripleyClassifier r p) i =
      ripleyReward r (ripleyClassifier r p) i := fun i ↦ by
    refine (ripleyReward_eq_sizePenalizedReward_of_card_mem hN r ?_ i).symm
    rw [ripleyClassifier_apply]
    split_ifs
    · exact Or.inr (Or.inl (card_mapSingleton p))
    · exact Or.inr (Or.inr (by simp))
  rw [condValue_apply]
  simp_rw [heq, ← condValue_apply]
  exact condValue_ripleyReward_ripleyClassifier hN r hsum

/-- Bayes optimality of `ripleyClassifier r p` for `sizePenalizedReward (ripleyPenalty N r)`. -/
theorem isBayesOptimalAt_sizePenalizedReward_ripleyPenalty_ripleyClassifier {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) {r : ℝ} (hr : 1 / (N : ℝ) < r) {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin N, p i = 1) :
    IsBayesOptimalAt (sizePenalizedReward (ripleyPenalty N r)) p (ripleyClassifier r p) := by
  intro I
  have hcond_le : condValue (sizePenalizedReward (ripleyPenalty N r)) p I ≤
      condValue (ripleyReward r) p I := by
    rw [condValue_apply, condValue_apply]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (sizePenalizedReward_ripleyPenalty_le_ripleyReward hN r I i) (hp i)
  exact hcond_le.trans ((condValue_ripleyReward_le hN hr hsum I).trans
    (condValue_sizePenalizedReward_ripleyPenalty_ripleyClassifier hN r hsum).symm.le)

/-- Exact Bayes-optimality equivalence: for `2 ≤ N`, `1 / N < r`, `0 ≤ p`, and `∑ p = 1`, a
subset `I` is Bayes optimal for `ripleyReward r` if and only if it is Bayes optimal for
`sizePenalizedReward (ripleyPenalty N r)`. -/
theorem isBayesOptimalAt_ripleyReward_iff_sizePenalizedReward {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {r : ℝ} (hr : 1 / (N : ℝ) < r) {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin N, p i = 1) (I : Finset (Fin N)) :
    IsBayesOptimalAt (ripleyReward r) p I ↔
      IsBayesOptimalAt (sizePenalizedReward (ripleyPenalty N r)) p I := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) hN
  have hr_pos : 0 < r := lt_trans (one_div_pos.mpr hNpos) hr
  have hmax_pos : 0 < max (orderedDesc p 0) r := lt_of_lt_of_le hr_pos (le_max_right _ _)
  have hval1 := condValue_ripleyReward_ripleyClassifier hN r hsum
  have hval2 := condValue_sizePenalizedReward_ripleyPenalty_ripleyClassifier hN r hsum
  have hiff1 : IsBayesOptimalAt (ripleyReward r) p I ↔
      condValue (ripleyReward r) p I = max (orderedDesc p 0) r :=
    ⟨fun h ↦ le_antisymm (condValue_ripleyReward_le hN hr hsum I)
      (hval1 ▸ h (ripleyClassifier r p)),
     fun heq J ↦ (condValue_ripleyReward_le hN hr hsum J).trans heq.symm.le⟩
  have hiff2 : IsBayesOptimalAt (sizePenalizedReward (ripleyPenalty N r)) p I ↔
      condValue (sizePenalizedReward (ripleyPenalty N r)) p I = max (orderedDesc p 0) r := by
    refine ⟨fun h ↦ le_antisymm ?_ (hval2 ▸ h (ripleyClassifier r p)), fun heq J ↦ ?_⟩
    · have hle : condValue (sizePenalizedReward (ripleyPenalty N r)) p I ≤
          condValue (ripleyReward r) p I := by
        rw [condValue_apply, condValue_apply]
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (sizePenalizedReward_ripleyPenalty_le_ripleyReward hN r I i) (hp i)
      exact hle.trans (condValue_ripleyReward_le hN hr hsum I)
    · have hopt := isBayesOptimalAt_sizePenalizedReward_ripleyPenalty_ripleyClassifier
        hN hr hp hsum
      exact (hopt J).trans (hval2.trans heq.symm).le
  rw [hiff1, hiff2]
  by_cases hcard : I.card = 0 ∨ I.card = 1 ∨ I.card = N
  · have hcond_eq : condValue (ripleyReward r) p I =
        condValue (sizePenalizedReward (ripleyPenalty N r)) p I := by
      rw [condValue_apply, condValue_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ripleyReward_eq_sizePenalizedReward_of_card_mem hN r hcard i]
    rw [hcond_eq]
  · have hne1 : I.card ≠ 1 := fun h ↦ hcard (Or.inr (Or.inl h))
    have hneN : I.card ≠ N := fun h ↦ hcard (Or.inr (Or.inr h))
    have hne_univ : I ≠ Finset.univ := fun h ↦
      hneN (by rw [h, Finset.card_univ, Fintype.card_fin])
    have hv1 : condValue (ripleyReward r) p I = 0 :=
      condValue_ripleyReward_eq_zero r p hne1 hne_univ
    have hv2 : condValue (sizePenalizedReward (ripleyPenalty N r)) p I ≤ 0 := by
      rw [condValue_sizePenalizedReward_eq _ hsum, ripleyPenalty_apply]
      have hnot_le1 : ¬ I.card ≤ 1 := fun h ↦ hcard (by omega)
      simp only [hnot_le1, ↓reduceIte, hneN]
      have hsub : ∑ i ∈ I, p i ≤ 1 := by rw [← hsum]; exact Finset.sum_le_univ_sum_of_nonneg hp
      linarith
    exact ⟨fun h ↦ absurd h (by rw [hv1]; exact hmax_pos.ne),
           fun h ↦ absurd h (lt_of_le_of_lt hv2 hmax_pos).ne⟩

/-- Global expected-reward Bayes optimality of `ripleyClassifier` under `ripleyReward r`. -/
theorem expectedReward_le_ripleyClassifier {N : ℕ} [NeZero N] (hN : 2 ≤ N) {r : ℝ}
    (hr : 1 / (N : ℝ) < r) {Z : Type*} [MeasurableSpace Z] {π : Fin N → ℝ} {f : Fin N → Z → ℝ}
    (Ihat : Z → Finset (Fin N)) (ν : Measure Z) (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i z, 0 ≤ f i z)
    (hint_hat : ∀ i, Integrable (fun z ↦ ripleyReward r (Ihat z) i * f i z) ν)
    (hint_star : ∀ i, Integrable
      (fun z ↦ ripleyReward r
        (ripleyClassifier r (fun j ↦ bayesPosterior π f j z)) i * f i z) ν) :
    expectedReward (ripleyReward r) π f Ihat ν ≤
      expectedReward (ripleyReward r) π f
        (fun z ↦ ripleyClassifier r (fun j ↦ bayesPosterior π f j z)) ν :=
  expectedReward_le_of_isBayesOptimalAt (ripleyReward r) Ihat _ ν hπ hf
    (isBayesOptimalAt_posterior_of_nonzero (ripleyReward r) _ fun _ _ hsum ↦
      isBayesOptimalAt_ripleyReward_ripleyClassifier hN hr hsum)
    hint_hat hint_star

end RipleyReject

/-! ### Convex penalty simplification -/

section ConvexPenalty

variable {N : ℕ}

/-- Optimal inclusion cardinality under a discretely convex penalty `g`:
`max {0, max {1 ≤ m ≤ N : p_{(N+1-m)} ≥ g(m) - g(m-1)}}`, represented as a supremum over
`Fin N` of `k.1 + 1` where `g (k.1 + 1) - g k.1 ≤ orderedDesc p k`. -/
noncomputable def convexInclusionIdx (p : Fin N → ℝ) (g : ℕ → ℝ) : ℕ :=
  (Finset.univ.filter fun k : Fin N ↦ g (k.1 + 1) - g k.1 ≤ orderedDesc p k).sup
    (fun k : Fin N ↦ k.1 + 1)

lemma convexInclusionIdx_def (p : Fin N → ℝ) (g : ℕ → ℝ) :
    convexInclusionIdx p g =
      (Finset.univ.filter fun k : Fin N ↦ g (k.1 + 1) - g k.1 ≤ orderedDesc p k).sup
        (fun k : Fin N ↦ k.1 + 1) := by rfl

lemma convexInclusionIdx_le_card (p : Fin N → ℝ) (g : ℕ → ℝ) :
    convexInclusionIdx p g ≤ N := by
  rw [convexInclusionIdx_def]
  exact Finset.sup_le fun k _ ↦ k.isLt

/-- Equivalent presentation of `convexInclusionIdx p g` as a supremum over `{1, ..., N}` matching
`max {0, max {1 ≤ m ≤ N : p_{(N+1-m)} ≥ g(m) - g(m-1)}}`. -/
lemma convexInclusionIdx_eq_sup_Icc (p : Fin N → ℝ) (g : ℕ → ℝ) :
    convexInclusionIdx p g =
      ((Finset.Icc 1 N).filter fun m ↦
        ∃ hm : m - 1 < N, g m - g (m - 1) ≤ orderedDesc p ⟨m - 1, hm⟩).sup id := by
  rw [convexInclusionIdx_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun k hk ↦ ?_
    have hmem : k.1 + 1 ∈ (Finset.Icc 1 N).filter fun m ↦
        ∃ hm : m - 1 < N, g m - g (m - 1) ≤ orderedDesc p ⟨m - 1, hm⟩ := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.succ_pos _, k.isLt⟩, k.isLt, by
        simpa only [Nat.add_sub_cancel] using (Finset.mem_filter.mp hk).2⟩
    exact Finset.le_sup (f := id) hmem
  · refine Finset.sup_le fun m hm ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, _⟩, hm_lt, hcond⟩
    have hmem : (⟨m - 1, hm_lt⟩ : Fin N) ∈
        Finset.univ.filter (fun k : Fin N ↦ g (k.1 + 1) - g k.1 ≤ orderedDesc p k) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa only [Nat.sub_add_cancel hm1] using hcond⟩
    simpa only [id_eq, Nat.sub_add_cancel hm1] using
      Finset.le_sup (f := fun k : Fin N ↦ k.1 + 1) hmem

private lemma sub_le_sub_of_bounded_discreteConvex {N : ℕ} {g : ℕ → ℝ}
    (hg : ∀ k : ℕ, k + 2 ≤ N → g (k + 1) + g (k + 1) ≤ g (k + 2) + g k)
    {a b : ℕ} (hab : a ≤ b) (hb : b + 1 ≤ N) :
    g (a + 1) - g a ≤ g (b + 1) - g b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => have h2 := hg b (by omega); exact (ih (by omega)).trans (by linarith)

private lemma seq_le_of_step {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ k, a ≤ k → k < b → f k ≤ f (k + 1)) : f a ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hle ih =>
      exact (ih fun k hk1 hk2 ↦ hstep k hk1 (Nat.lt_succ_of_lt hk2)).trans
        (hstep b hle (Nat.lt_succ_self b))

private lemma seq_lt_of_step {f : ℕ → ℝ} {a b : ℕ} (hab : a < b)
    (hstep : ∀ k, a ≤ k → k < b → f (k + 1) < f k) : f b < f a := by
  induction b, hab using Nat.le_induction with
  | base => exact hstep a (le_refl a) (Nat.lt_succ_self a)
  | succ b hle ih =>
      exact (hstep b (Nat.le_of_succ_le hle) (Nat.lt_succ_self b)).trans
        (ih fun k hk1 hk2 ↦ hstep k hk1 (Nat.lt_succ_of_lt hk2))

/-- Key optimality lemma under bounded discrete convexity on `{0, ..., N}`:
`convexInclusionIdx p g` maximizes `m ↦ topKSum p m - g m` over `0 ≤ m ≤ N`, and strictly improves
on all larger cardinalities `convexInclusionIdx p g < m ≤ N`. -/
theorem topKSum_sub_le_convexInclusionIdx_of_bounded (p : Fin N → ℝ) {g : ℕ → ℝ}
    (hg : ∀ k : ℕ, k + 2 ≤ N → g (k + 1) + g (k + 1) ≤ g (k + 2) + g k) :
    (∀ m ≤ N, topKSum p m - g m ≤
      topKSum p (convexInclusionIdx p g) - g (convexInclusionIdx p g)) ∧
    (∀ m, convexInclusionIdx p g < m → m ≤ N →
      topKSum p m - g m < topKSum p (convexInclusionIdx p g) - g (convexInclusionIdx p g)) := by
  set mStar := convexInclusionIdx p g
  have hstep_le : ∀ k < mStar, topKSum p k - g k ≤ topKSum p (k + 1) - g (k + 1) := by
    intro k hk_lt
    have hmStar_pos : 0 < mStar := Nat.lt_of_le_of_lt (Nat.zero_le k) hk_lt
    have hfilt_ne : (Finset.univ.filter fun j : Fin N ↦
        g (j.1 + 1) - g j.1 ≤ orderedDesc p j).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have : mStar = 0 := by
        simp only [mStar, convexInclusionIdx_def, hempty, Finset.sup_empty, bot_eq_zero]
      omega
    obtain ⟨jStar, hjStar_mem, hjStar_max⟩ :=
      Finset.exists_mem_eq_sup _ hfilt_ne (fun j : Fin N ↦ j.1 + 1)
    have hjStar_eq : jStar.1 + 1 = mStar := hjStar_max.symm
    have hjStar_cond := (Finset.mem_filter.mp hjStar_mem).2
    have hk_le_j : k ≤ jStar.1 := by omega
    have hk_lt_N : k < N := lt_of_le_of_lt hk_le_j jStar.isLt
    have hdiff_g := sub_le_sub_of_bounded_discreteConvex hg hk_le_j jStar.isLt
    have hdesc : orderedDesc p jStar ≤ orderedDesc p ⟨k, hk_lt_N⟩ :=
      antitone_orderedDesc p (Fin.le_def.mpr hk_le_j)
    have hstep_val := topKSum_succ_sub_of_lt p hk_lt_N
    linarith
  have hstep_gt : ∀ k, mStar ≤ k → k < N →
      topKSum p (k + 1) - g (k + 1) < topKSum p k - g k := by
    intro k hk_ge hk_lt
    have hnot : (⟨k, hk_lt⟩ : Fin N) ∉
        Finset.univ.filter fun j : Fin N ↦ g (j.1 + 1) - g j.1 ≤ orderedDesc p j := fun hmem ↦ by
      have hle := Finset.le_sup (f := fun j : Fin N ↦ j.1 + 1) hmem
      change k + 1 ≤ mStar at hle; omega
    rw [Finset.mem_filter] at hnot
    have hlt_ord : orderedDesc p ⟨k, hk_lt⟩ < g (k + 1) - g k :=
      lt_of_not_ge fun h ↦ hnot ⟨Finset.mem_univ _, h⟩
    have hstep_val := topKSum_succ_sub_of_lt p hk_lt
    linarith
  have hanti_right : ∀ m, mStar < m → m ≤ N →
      topKSum p m - g m < topKSum p mStar - g mStar := fun m hm_gt hm_le ↦
    seq_lt_of_step (f := fun k ↦ topKSum p k - g k) hm_gt
      fun k hk1 hk2 ↦ hstep_gt k hk1 (lt_of_lt_of_le hk2 hm_le)
  refine ⟨fun m hm ↦ ?_, hanti_right⟩
  rcases le_or_gt m mStar with hle | hgt
  · exact seq_le_of_step (f := fun k ↦ topKSum p k - g k) hle fun k _ hk2 ↦ hstep_le k hk2
  · exact (hanti_right m hgt hm).le

/-- Under `IsDiscreteConvex g`, `convexInclusionIdx p g` maximizes `m ↦ topKSum p m - g m` over
`0 ≤ m ≤ N`. -/
theorem topKSum_sub_le_convexInclusionIdx (p : Fin N → ℝ) {g : ℕ → ℝ} (hg : IsDiscreteConvex g)
    {m : ℕ} (hm : m ≤ N) :
    topKSum p m - g m ≤ topKSum p (convexInclusionIdx p g) - g (convexInclusionIdx p g) :=
  (topKSum_sub_le_convexInclusionIdx_of_bounded p fun k _ ↦ hg k).1 m hm

/-- Bayes optimality of `mMPClassifier p (convexInclusionIdx p g)` for `sizePenalizedReward g`
when `g` is discretely convex. -/
theorem isBayesOptimalAt_sizePenalizedReward_convexInclusionIdx {g : ℕ → ℝ}
    (hg : IsDiscreteConvex g) {p : Fin N → ℝ} (hsum : ∑ i : Fin N, p i = 1) :
    IsBayesOptimalAt (sizePenalizedReward g) p (mMPClassifier p (convexInclusionIdx p g)) :=
  isBayesOptimalAt_sizePenalizedReward_mMPClassifier g hsum (convexInclusionIdx_le_card p g)
    (fun _ hm ↦ topKSum_sub_le_convexInclusionIdx p hg hm)

/-- Global expected-reward Bayes optimality under a discretely convex penalty `g`. -/
theorem expectedReward_le_sizePenalizedReward_convexInclusionIdx {Z : Type*} [MeasurableSpace Z]
    {g : ℕ → ℝ} (hg : IsDiscreteConvex g) {π : Fin N → ℝ} {f : Fin N → Z → ℝ}
    (Ihat : Z → Finset (Fin N)) (ν : Measure Z) (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i z, 0 ≤ f i z)
    (hint_hat : ∀ i, Integrable (fun z ↦ sizePenalizedReward g (Ihat z) i * f i z) ν)
    (hint_star : ∀ i, Integrable
      (fun z ↦ sizePenalizedReward g
        (mMPClassifier (fun j ↦ bayesPosterior π f j z)
          (convexInclusionIdx (fun j ↦ bayesPosterior π f j z) g)) i * f i z) ν) :
    expectedReward (sizePenalizedReward g) π f Ihat ν ≤
      expectedReward (sizePenalizedReward g) π f
        (fun z ↦ mMPClassifier (fun j ↦ bayesPosterior π f j z)
          (convexInclusionIdx (fun j ↦ bayesPosterior π f j z) g)) ν :=
  expectedReward_le_sizePenalizedReward_mMPClassifier g Ihat
    (fun z ↦ convexInclusionIdx (fun j ↦ bayesPosterior π f j z) g) ν hπ hf
    (fun _ ↦ convexInclusionIdx_le_card _ g)
    (fun _ _ hm ↦ topKSum_sub_le_convexInclusionIdx _ hg hm) hint_hat hint_star

end ConvexPenalty

/-! ### Shared initial-segment helpers for antitone superlevel sets -/

section SuperlevelHelpers

private lemma filter_orderedDesc_eq_image {N : ℕ} (p : Fin N → ℝ) (c : ℝ) :
    Finset.univ.filter (fun i : Fin N ↦ c ≤ p i) =
      (Finset.univ.filter fun k : Fin N ↦ c ≤ orderedDesc p k).image (Tuple.sortDesc p) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hi; refine ⟨(Tuple.sortDesc p).symm i, ?_, Equiv.apply_symm_apply _ _⟩
    rwa [orderedDesc_apply, Equiv.apply_symm_apply]
  · rintro ⟨k, hk, rfl⟩; rwa [← orderedDesc_apply p k]

private lemma filter_le_antitone_eq_lt_card {N : ℕ} {f : Fin N → ℝ} (hf : Antitone f) (c : ℝ) :
    Finset.univ.filter (fun k : Fin N ↦ c ≤ f k) =
      Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (Finset.univ.filter fun j : Fin N ↦
        c ≤ f j).card) := by
  set S : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ c ≤ f k
  by_cases hne : S.Nonempty
  · let kmax : Fin N := S.max' hne
    have hkmax_mem : kmax ∈ S := S.max'_mem hne
    have hS_eq : S = Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < kmax.1 + 1) := by
      ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hk ↦ Nat.lt_succ_of_le (Fin.le_def.mp (S.le_max' k
               (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))),
             fun hk ↦ ((Finset.mem_filter.mp hkmax_mem).2).trans
               (hf (Fin.le_def.mpr (Nat.lt_succ_iff.mp hk)))⟩
    have hcard : S.card = kmax.1 + 1 := by
      rw [hS_eq, card_filter_lt_eq_min, min_eq_left kmax.isLt]
    rw [hcard]; exact hS_eq
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [S, hne]

private lemma sup_filter_le_antitone {N : ℕ} {f : Fin N → ℝ} (hf : Antitone f) (c : ℝ) :
    (Finset.univ.filter fun k : Fin N ↦ c ≤ f k).sup (fun k : Fin N ↦ k.1 + 1) =
      (Finset.univ.filter fun k : Fin N ↦ c ≤ f k).card := by
  set S : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ c ≤ f k
  have hS_lt := filter_le_antitone_eq_lt_card hf c
  by_cases hS_ne : S.Nonempty
  · obtain ⟨kmax, hkmax_mem, hkmax_max⟩ :=
      Finset.exists_mem_eq_sup S hS_ne (fun k : Fin N ↦ k.1 + 1)
    have hmem' : kmax ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < S.card) := by
      rwa [← hS_lt]
    have h1 : kmax.1 + 1 ≤ S.card := (Finset.mem_filter.mp hmem').2
    have h2 : S.card ≤ kmax.1 + 1 := by
      by_contra hlt
      have hlt' : kmax.1 + 1 < S.card := lt_of_not_ge hlt
      have hcard_lt : S.card ≤ N := by
        simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
      let k' : Fin N := ⟨kmax.1 + 1, lt_of_lt_of_le hlt' hcard_lt⟩
      have hk'_mem : k' ∈ S := by
        rw [show S = Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < S.card) from hS_lt,
          Finset.mem_filter]; exact ⟨Finset.mem_univ k', hlt'⟩
      have hk'_le : k'.1 + 1 ≤ S.sup (fun k : Fin N ↦ k.1 + 1) :=
        Finset.le_sup (f := fun k : Fin N ↦ k.1 + 1) hk'_mem
      rw [hkmax_max] at hk'_le
      change kmax.1 + 1 + 1 ≤ kmax.1 + 1 at hk'_le; omega
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS_ne; simp [S, hS_ne]

end SuperlevelHelpers

/-! ### Example 2: Proportion-based reward functions -/

section ProportionReward

/-- Penalty function $g(m) = c \max(0, m - 1)$ for proportion-based reward functions. -/
def propPenalty (c : ℝ) (m : ℕ) : ℝ := c * max 0 ((m : ℝ) - 1)

lemma propPenalty_def (c : ℝ) : propPenalty c = fun m : ℕ ↦ c * max 0 ((m : ℝ) - 1) := by rfl

@[simp, grind =]
lemma propPenalty_apply (c : ℝ) (m : ℕ) : propPenalty c m = c * max 0 ((m : ℝ) - 1) := by rfl

lemma propPenalty_zero (c : ℝ) : propPenalty c 0 = 0 := by rw [propPenalty_apply]; norm_num
lemma propPenalty_one (c : ℝ) : propPenalty c 1 = 0 := by rw [propPenalty_apply]; norm_num
lemma propPenalty_diff_one (c : ℝ) : propPenalty c 1 - propPenalty c 0 = 0 := by
  rw [propPenalty_one, propPenalty_zero, sub_zero]

lemma propPenalty_diff_succ (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    propPenalty c (k + 1) - propPenalty c k = c := by
  rw [propPenalty_apply, propPenalty_apply]
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
  have hk2 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
  rw [max_eq_right hk1, max_eq_right hk2]; push_cast; ring

/-- For `0 ≤ c`, `propPenalty c` is discretely convex. -/
theorem isDiscreteConvex_propPenalty {c : ℝ} (hc : 0 ≤ c) :
    IsDiscreteConvex (propPenalty c) := by
  rw [isDiscreteConvex_iff_monotone_sub]
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [propPenalty_diff_one, propPenalty_diff_succ c (le_refl 1)]; exact hc
  · rw [propPenalty_diff_succ c hk, propPenalty_diff_succ c (Nat.le_succ_of_le hk)]

/-- Proportion-based reward function $R(\mathcal{I}, i) = 1(i \in \mathcal{I}) - c \max(0,
|\mathcal{I}| - 1)$. -/
def propReward {κ : Type*} [DecidableEq κ] (c : ℝ)
    (I : Finset κ) (i : κ) : ℝ :=
  (if i ∈ I then 1 else 0) - c * max 0 ((I.card : ℝ) - 1)

lemma propReward_def {κ : Type*} [DecidableEq κ] (c : ℝ) :
    propReward (κ := κ) c = fun I i ↦ (if i ∈ I then 1 else 0) - c * max 0 ((I.card : ℝ) - 1) := by
  rfl

@[simp, grind =]
lemma propReward_apply {κ : Type*} [DecidableEq κ] (c : ℝ)
    (I : Finset κ) (i : κ) :
    propReward c I i = (if i ∈ I then 1 else 0) - c * max 0 ((I.card : ℝ) - 1) := by rfl

lemma propReward_eq_sizePenalizedReward {κ : Type*} [DecidableEq κ] (c : ℝ) :
    propReward (κ := κ) c = sizePenalizedReward (propPenalty c) := by rfl

theorem isPermInvariantReward_propReward {κ : Type*} [DecidableEq κ] (c : ℝ) :
    IsPermInvariantReward (propReward (κ := κ) c) := by
  rw [propReward_eq_sizePenalizedReward]
  exact isPermInvariantReward_sizePenalizedReward (propPenalty c)

/-- Optimal inclusion cardinality for a proportion-based reward with parameter `c`:
`max {1, max {2 ≤ m ≤ N : p_{(N+1-m)} ≥ c}}`. -/
noncomputable def propInclusionIdx {N : ℕ} (p : Fin N → ℝ) (c : ℝ) : ℕ :=
  max 1 ((Finset.univ.filter fun k : Fin N ↦ 1 ≤ k.1 ∧ c ≤ orderedDesc p k).sup
    (fun k : Fin N ↦ k.1 + 1))

lemma propInclusionIdx_def {N : ℕ} (p : Fin N → ℝ) (c : ℝ) :
    propInclusionIdx p c =
      max 1 ((Finset.univ.filter fun k : Fin N ↦ 1 ≤ k.1 ∧ c ≤ orderedDesc p k).sup
        (fun k : Fin N ↦ k.1 + 1)) := by rfl

lemma one_le_propInclusionIdx {N : ℕ} (p : Fin N → ℝ) (c : ℝ) :
    1 ≤ propInclusionIdx p c := le_max_left 1 _

lemma propInclusionIdx_le_card {N : ℕ} [NeZero N] (p : Fin N → ℝ) (c : ℝ) :
    propInclusionIdx p c ≤ N := by
  rw [propInclusionIdx_def]
  exact max_le (Nat.pos_of_ne_zero (NeZero.ne N)) (Finset.sup_le fun k _ ↦ k.isLt)

/-- Identification of `convexInclusionIdx p (propPenalty c)` with `propInclusionIdx p c` whenever
`0 ≤ orderedDesc p 0` and `0 < N`. -/
theorem convexInclusionIdx_propPenalty_eq {N : ℕ} [NeZero N] {p : Fin N → ℝ}
    (hp0 : 0 ≤ orderedDesc p 0) (c : ℝ) :
    convexInclusionIdx p (propPenalty c) = propInclusionIdx p c := by
  rw [convexInclusionIdx_def, propInclusionIdx_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun k hk ↦ ?_
    have hcond := (Finset.mem_filter.mp hk).2
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
    · rw [show k.1 + 1 = 1 by omega]; exact le_max_left 1 _
    · rw [propPenalty_diff_succ c hk_pos] at hcond
      exact (Finset.le_sup (f := fun j : Fin N ↦ j.1 + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_pos, hcond⟩)).trans (le_max_right 1 _)
  · refine max_le ?_ ?_
    · exact Finset.le_sup (f := fun k : Fin N ↦ k.1 + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ 0,
        by simpa only [Fin.val_zero, zero_add, propPenalty_diff_one] using hp0⟩)
    · refine Finset.sup_le fun k hk ↦ ?_
      rcases (Finset.mem_filter.mp hk).2 with ⟨hk1, hck⟩
      exact Finset.le_sup (f := fun j : Fin N ↦ j.1 + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ k,
        by rwa [propPenalty_diff_succ c hk1]⟩)

/-- Pointwise Bayes optimality of `mMPClassifier p (propInclusionIdx p c)` for `propReward c`. -/
theorem isBayesOptimalAt_propReward_mMPClassifier {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 ≤ c)
    {p : Fin N → ℝ} (hp0 : 0 ≤ orderedDesc p 0) (hsum : ∑ i : Fin N, p i = 1) :
    IsBayesOptimalAt (propReward c) p (mMPClassifier p (propInclusionIdx p c)) := by
  rw [propReward_eq_sizePenalizedReward, ← convexInclusionIdx_propPenalty_eq hp0 c]
  exact isBayesOptimalAt_sizePenalizedReward_convexInclusionIdx (isDiscreteConvex_propPenalty hc)
    hsum

/-- Global expected-reward Bayes optimality under a proportion-based reward function `propReward c`
for `0 ≤ c`. -/
theorem expectedReward_le_propReward {N : ℕ} [NeZero N] {Z : Type*} [MeasurableSpace Z]
    {c : ℝ} (hc : 0 ≤ c) {π : Fin N → ℝ} {f : Fin N → Z → ℝ} (Ihat : Z → Finset (Fin N))
    (ν : Measure Z) (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i z, 0 ≤ f i z)
    (hint_hat : ∀ i, Integrable (fun z ↦ propReward c (Ihat z) i * f i z) ν)
    (hint_star : ∀ i, Integrable
      (fun z ↦ propReward c
        (mMPClassifier (fun j ↦ bayesPosterior π f j z)
          (propInclusionIdx (fun j ↦ bayesPosterior π f j z) c)) i * f i z) ν) :
    expectedReward (propReward c) π f Ihat ν ≤
      expectedReward (propReward c) π f
        (fun z ↦ mMPClassifier (fun j ↦ bayesPosterior π f j z)
          (propInclusionIdx (fun j ↦ bayesPosterior π f j z) c)) ν :=
  expectedReward_le_of_isBayesOptimalAt (propReward c) Ihat _ ν hπ hf
    (isBayesOptimalAt_posterior_of_nonzero (propReward c) _ fun z _ hsum ↦
      isBayesOptimalAt_propReward_mMPClassifier hc
        (orderedDesc_nonneg (fun _ ↦ bayesPosterior_nonneg hπ (fun k ↦ hf k z)) 0) hsum)
    hint_hat hint_star

/-- When $c > p_{(N)}$, `propInclusionIdx p c = 1` and the optimal classifier reduces to the
singleton MAP classifier `mapSingleton p`. -/
theorem propInclusionIdx_eq_one_of_gt {N : ℕ} [NeZero N] {p : Fin N → ℝ} {c : ℝ}
    (hgt : orderedDesc p 0 < c) :
    propInclusionIdx p c = 1 ∧ mMPClassifier p (propInclusionIdx p c) = mapSingleton p := by
  have hempty : Finset.univ.filter (fun k : Fin N ↦ 1 ≤ k.1 ∧ c ≤ orderedDesc p k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k _ hk
    exact not_le.mpr (lt_of_le_of_lt (antitone_orderedDesc p (Fin.zero_le k)) hgt) hk.2
  have hidx : propInclusionIdx p c = 1 := by
    rw [propInclusionIdx_def, hempty, Finset.sup_empty, bot_eq_zero]; norm_num
  exact ⟨hidx, by rw [hidx, mMPClassifier_one_eq_mapSingleton]⟩

/-- Whenever `c ≤ orderedDesc p 0`, `propInclusionIdx p c` equals `#{i | c ≤ p i}` and the $m$-MP
classifier equals the superlevel set `{i | c ≤ p i}`, even in the presence of ties. -/
theorem mMPClassifier_propInclusionIdx_eq_filter {N : ℕ} [NeZero N] {p : Fin N → ℝ} {c : ℝ}
    (hle : c ≤ orderedDesc p 0) :
    propInclusionIdx p c = (Finset.univ.filter fun i : Fin N ↦ c ≤ p i).card ∧
    mMPClassifier p (propInclusionIdx p c) = Finset.univ.filter fun i : Fin N ↦ c ≤ p i := by
  set S : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ c ≤ orderedDesc p k
  have hS_eq_filter := filter_orderedDesc_eq_image p c
  have hcard_eq : (Finset.univ.filter fun i : Fin N ↦ c ≤ p i).card = S.card := by
    rw [hS_eq_filter, Finset.card_image_of_injective _ (Tuple.sortDesc p).injective]
  have hS_lt := filter_le_antitone_eq_lt_card (antitone_orderedDesc p) c
  have hkmax_eq := sup_filter_le_antitone (antitone_orderedDesc p) c
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩
  have hprop_eq : propInclusionIdx p c = S.card := by
    rw [propInclusionIdx_def]
    by_cases hS1 : (Finset.univ.filter fun k : Fin N ↦ 1 ≤ k.1 ∧ c ≤ orderedDesc p k).Nonempty
    · have hsup_eq :
          (Finset.univ.filter fun k : Fin N ↦ 1 ≤ k.1 ∧ c ≤ orderedDesc p k).sup
            (fun k : Fin N ↦ k.1 + 1) = S.sup (fun k : Fin N ↦ k.1 + 1) := by
        refine le_antisymm
          (Finset.sup_le fun k hk ↦ Finset.le_sup (f := fun j : Fin N ↦ j.1 + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.2⟩))
          (Finset.sup_le fun k hk ↦ ?_)
        rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
        · obtain ⟨j, hj⟩ := hS1
          have hj_le := Finset.le_sup (f := fun m : Fin N ↦ m.1 + 1) hj
          have hj1 : 1 ≤ j.1 := (Finset.mem_filter.mp hj).2.1
          omega
        · exact Finset.le_sup (f := fun m : Fin N ↦ m.1 + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_pos, (Finset.mem_filter.mp hk).2⟩)
      rw [hsup_eq, hkmax_eq, max_eq_right (Finset.card_pos.mpr hS_ne)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS1
      have hS_sub : S ⊆ {0} := fun k hk ↦ Finset.mem_singleton.mpr <| by
        by_contra hk0
        have hk1 : 1 ≤ k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
        have hmem : k ∈ Finset.univ.filter fun j : Fin N ↦ 1 ≤ j.1 ∧ c ≤ orderedDesc p j :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, (Finset.mem_filter.mp hk).2⟩
        rw [hS1] at hmem; exact Finset.notMem_empty k hmem
      have hS_eq0 : S = {0} := Finset.Subset.antisymm hS_sub
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
      rw [hS1, Finset.sup_empty, bot_eq_zero, hS_eq0, Finset.card_singleton]; norm_num
  refine ⟨hprop_eq.trans hcard_eq.symm, ?_⟩
  rw [hprop_eq, mMPClassifier_def, ← hS_lt, hS_eq_filter]

/-- Reparametrization `c = ρ * p_{(N)}` (`0 ≤ ρ ≤ 1`): the optimal proportion-based classifier
equals `{i | ρ * p_{(N)} ≤ p_i}` and is Bayes optimal for `propReward (ρ * orderedDesc p 0)`. -/
theorem isBayesOptimalAt_propReward_relThreshold {N : ℕ} [NeZero N] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {p : Fin N → ℝ} (hp0 : 0 ≤ orderedDesc p 0)
    (hsum : ∑ i : Fin N, p i = 1) :
    mMPClassifier p (propInclusionIdx p (ρ * orderedDesc p 0)) =
        (Finset.univ.filter fun i : Fin N ↦ ρ * orderedDesc p 0 ≤ p i) ∧
    IsBayesOptimalAt (propReward (ρ * orderedDesc p 0)) p
      (Finset.univ.filter fun i : Fin N ↦ ρ * orderedDesc p 0 ≤ p i) := by
  have hc_le : ρ * orderedDesc p 0 ≤ orderedDesc p 0 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hρ1 hp0
  have hfilt := (mMPClassifier_propInclusionIdx_eq_filter hc_le).2
  have hopt := isBayesOptimalAt_propReward_mMPClassifier (mul_nonneg hρ0 hp0) hp0 hsum
  rw [hfilt] at hopt; exact ⟨hfilt, hopt⟩

end ProportionReward

/-! ### Example 3: Conformal prediction and mixture score quantiles -/

section ConformalPrediction

/-- Linear cardinality penalty $g(m) = c \cdot m$. -/
def linearPenalty (c : ℝ) (m : ℕ) : ℝ := c * (m : ℝ)

lemma linearPenalty_def (c : ℝ) : linearPenalty c = fun m : ℕ ↦ c * (m : ℝ) := by rfl

@[simp, grind =]
lemma linearPenalty_apply (c : ℝ) (m : ℕ) : linearPenalty c m = c * (m : ℝ) := by rfl

theorem isDiscreteConvex_linearPenalty (c : ℝ) : IsDiscreteConvex (linearPenalty c) := fun k ↦ by
  simp only [linearPenalty_apply]; push_cast; linarith

/-- Optimal subset cardinality under the linear penalty `linearPenalty c`. -/
noncomputable def conformalInclusionIdx {N : ℕ} (p : Fin N → ℝ) (c : ℝ) : ℕ :=
  convexInclusionIdx p (linearPenalty c)

lemma conformalInclusionIdx_def {N : ℕ} (p : Fin N → ℝ) (c : ℝ) :
    conformalInclusionIdx p c = convexInclusionIdx p (linearPenalty c) := by rfl

/-- Conformal prediction region $\{i \in \mathrm{Fin}\,N \mid c \le p_i\}$ for threshold `c`. -/
noncomputable def conformalClassifier {N : ℕ} (p : Fin N → ℝ) (c : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ c ≤ p i

lemma conformalClassifier_def {N : ℕ} (p : Fin N → ℝ) (c : ℝ) :
    conformalClassifier p c = Finset.univ.filter fun i : Fin N ↦ c ≤ p i := by rfl

@[simp, grind =]
lemma mem_conformalClassifier_iff {N : ℕ} (p : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    i ∈ conformalClassifier p c ↔ c ≤ p i := by
  simp only [conformalClassifier_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `conformalInclusionIdx p c` equals the exact cardinality `#{i | c ≤ p i}`. -/
theorem conformalInclusionIdx_eq_card {N : ℕ} (p : Fin N → ℝ) (c : ℝ) :
    conformalInclusionIdx p c = (conformalClassifier p c).card := by
  have hdiff : ∀ k : Fin N, linearPenalty c (k.1 + 1) - linearPenalty c k.1 = c := fun k ↦ by
    rw [linearPenalty_apply, linearPenalty_apply]; push_cast; ring
  have hfilt : (Finset.univ.filter fun k : Fin N ↦
      linearPenalty c (k.1 + 1) - linearPenalty c k.1 ≤ orderedDesc p k) =
      Finset.univ.filter fun k : Fin N ↦ c ≤ orderedDesc p k := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdiff k]
  rw [conformalInclusionIdx_def, convexInclusionIdx_def, hfilt,
    sup_filter_le_antitone (antitone_orderedDesc p) c, conformalClassifier_def,
    filter_orderedDesc_eq_image p c, Finset.card_image_of_injective _ (Tuple.sortDesc p).injective]

/-- The optimal $m$-MP classifier for `linearPenalty c` equals `conformalClassifier p c`,
even in the presence of ties. -/
theorem mMPClassifier_conformalInclusionIdx_eq {N : ℕ} (p : Fin N → ℝ) (c : ℝ) :
    mMPClassifier p (conformalInclusionIdx p c) = conformalClassifier p c := by
  have hS_eq := filter_orderedDesc_eq_image p c
  have hcard : (conformalClassifier p c).card =
      (Finset.univ.filter fun k : Fin N ↦ c ≤ orderedDesc p k).card := by
    rw [conformalClassifier_def, hS_eq,
      Finset.card_image_of_injective _ (Tuple.sortDesc p).injective]
  rw [conformalInclusionIdx_eq_card, hcard, mMPClassifier_def,
    ← filter_le_antitone_eq_lt_card (antitone_orderedDesc p) c, ← hS_eq, conformalClassifier_def]

/-- Pointwise Bayes optimality of `conformalClassifier p c` for
`sizePenalizedReward (linearPenalty c)`. -/
theorem isBayesOptimalAt_sizePenalizedReward_conformal {N : ℕ} {p : Fin N → ℝ}
    (hsum : ∑ i : Fin N, p i = 1) (c : ℝ) :
    IsBayesOptimalAt (sizePenalizedReward (linearPenalty c)) p (conformalClassifier p c) := by
  rw [← mMPClassifier_conformalInclusionIdx_eq, conformalInclusionIdx_def]
  exact isBayesOptimalAt_sizePenalizedReward_convexInclusionIdx
    (isDiscreteConvex_linearPenalty c) hsum

/-- Global expected-reward Bayes optimality of `conformalClassifier` under
`sizePenalizedReward (linearPenalty c)`. -/
theorem expectedReward_le_conformal {N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (c : ℝ) {π : Fin N → ℝ} {f : Fin N → Z → ℝ} (Ihat : Z → Finset (Fin N)) (ν : Measure Z)
    (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i z, 0 ≤ f i z)
    (hint_hat : ∀ i, Integrable
      (fun z ↦ sizePenalizedReward (linearPenalty c) (Ihat z) i * f i z) ν)
    (hint_star : ∀ i, Integrable
      (fun z ↦ sizePenalizedReward (linearPenalty c)
        (conformalClassifier (fun j ↦ bayesPosterior π f j z) c) i * f i z) ν) :
    expectedReward (sizePenalizedReward (linearPenalty c)) π f Ihat ν ≤
      expectedReward (sizePenalizedReward (linearPenalty c)) π f
        (fun z ↦ conformalClassifier (fun j ↦ bayesPosterior π f j z) c) ν :=
  expectedReward_le_of_isBayesOptimalAt (sizePenalizedReward (linearPenalty c)) Ihat _ ν hπ hf
    (isBayesOptimalAt_posterior_of_nonzero (sizePenalizedReward (linearPenalty c)) _
      fun _ _ hsum ↦ isBayesOptimalAt_sizePenalizedReward_conformal hsum c)
    hint_hat hint_star

/-- Relative-threshold equivalence: whenever $0 < p_{(N)}$ and $\rho = c / p_{(N)}$,
`conformalClassifier p c` coincides with `{i | ρ * p_{(N)} ≤ p_i}` for any `ρ`. -/
theorem conformalClassifier_eq_relThreshold {N : ℕ} [NeZero N] {p : Fin N → ℝ}
    (hpos : 0 < orderedDesc p 0) {c ρ : ℝ} (hρ : ρ = c / orderedDesc p 0) :
    conformalClassifier p c = Finset.univ.filter fun i : Fin N ↦ ρ * orderedDesc p 0 ≤ p i := by
  have hc : ρ * orderedDesc p 0 = c := by rw [hρ]; exact div_mul_cancel₀ c hpos.ne'
  simp_rw [conformalClassifier_def, hc]

/-- Mixture law on `ℝ` of the category-conditional score distributions `(μ i).map (score i)` under
simplex weights `π`. -/
noncomputable def conformalScoreLaw {N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (π : Convexity.StdSimplex ℝ≥0 (Fin N)) (μ : Fin N → Measure Z)
    (score : Fin N → Z → ℝ) : Measure ℝ :=
  TauCeti.Probability.finiteMixtureMeasure π (fun i ↦ (μ i).map (score i))

lemma conformalScoreLaw_def {N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (π : Convexity.StdSimplex ℝ≥0 (Fin N)) (μ : Fin N → Measure Z)
    (score : Fin N → Z → ℝ) :
    conformalScoreLaw π μ score =
      TauCeti.Probability.finiteMixtureMeasure π (fun i ↦ (μ i).map (score i)) := by rfl

lemma isProbabilityMeasure_conformalScoreLaw {N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (π : Convexity.StdSimplex ℝ≥0 (Fin N)) (μ : Fin N → Measure Z)
    (score : Fin N → Z → ℝ) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (hscore : ∀ i, AEMeasurable (score i) (μ i)) :
    IsProbabilityMeasure (conformalScoreLaw π μ score) := by
  have hcomp : ∀ i, IsProbabilityMeasure ((μ i).map (score i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hscore i)).mpr (hμ i)
  rw [conformalScoreLaw_def]
  exact TauCeti.Probability.isProbabilityMeasure_finiteMixtureMeasure (hK := hcomp)

/-- Exact mixture cumulative distribution function formula:
$F(x) = \sum_{i=1}^N \pi_i F_i(x)$ where $F_i$ is the cdf of `score i` under `μ i`. -/
theorem cdf_conformalScoreLaw {N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (π : Convexity.StdSimplex ℝ≥0 (Fin N)) (μ : Fin N → Measure Z)
    (score : Fin N → Z → ℝ) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (hscore : ∀ i, AEMeasurable (score i) (μ i)) (x : ℝ) :
    cdf (conformalScoreLaw π μ score) x =
      ∑ i : Fin N, (π.weights i : ℝ) * cdf ((μ i).map (score i)) x := by
  have hcomp : ∀ i, IsProbabilityMeasure ((μ i).map (score i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hscore i)).mpr (hμ i)
  rw [conformalScoreLaw_def, TauCeti.Probability.finiteMixtureMeasure_eq_bind,
    Measure.cdf_bind (TauCeti.Probability.categoricalMeasure π)
      (fun i ↦ (μ i).map (score i)) Measurable.of_discrete.aemeasurable
      (Filter.Eventually.of_forall hcomp) x,
    TauCeti.Probability.integral_categoricalMeasure]
  simp only [smul_eq_mul]

/-- Conformal cutoff $c = F^{-1}(\delta)$ defined as the lower quantile of `conformalScoreLaw`. -/
noncomputable def conformalThreshold {N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (π : Convexity.StdSimplex ℝ≥0 (Fin N)) (μ : Fin N → Measure Z)
    (score : Fin N → Z → ℝ) (δ : ℝ) : ℝ :=
  (conformalScoreLaw π μ score).quantile δ

lemma conformalThreshold_def {N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (π : Convexity.StdSimplex ℝ≥0 (Fin N)) (μ : Fin N → Measure Z)
    (score : Fin N → Z → ℝ) (δ : ℝ) :
    conformalThreshold π μ score δ = (conformalScoreLaw π μ score).quantile δ := by rfl

/-- Galois characterization of the conformal threshold $c = F^{-1}(\delta)$ for $\delta \in (0, 1)$
in terms of the mixture cdf $F = \sum_i \pi_i F_i$. -/
theorem conformalThreshold_le_iff {N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (π : Convexity.StdSimplex ℝ≥0 (Fin N)) (μ : Fin N → Measure Z)
    (score : Fin N → Z → ℝ) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (hscore : ∀ i, AEMeasurable (score i) (μ i)) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (x : ℝ) :
    conformalThreshold π μ score δ ≤ x ↔
      δ ≤ ∑ i : Fin N, (π.weights i : ℝ) * cdf ((μ i).map (score i)) x := by
  rw [conformalThreshold_def, Measure.quantile_le_iff _ hδ0 hδ1,
    cdf_conformalScoreLaw π μ score hμ hscore x]

theorem le_mixtureCdf_conformalThreshold {N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (π : Convexity.StdSimplex ℝ≥0 (Fin N)) (μ : Fin N → Measure Z)
    (score : Fin N → Z → ℝ) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (hscore : ∀ i, AEMeasurable (score i) (μ i)) {δ : ℝ} (hδ1 : δ < 1) :
    δ ≤ ∑ i : Fin N, (π.weights i : ℝ) *
      cdf ((μ i).map (score i)) (conformalThreshold π μ score δ) := by
  rw [← cdf_conformalScoreLaw π μ score hμ hscore]; exact Measure.le_cdf_quantile _ hδ1

/-- Marginal coverage guarantee of the conformal prediction region at confidence level $1 - \delta$:
under the joint mixture $(I, Z)$ with $I \sim \pi$ and $Z \mid (I = i) \sim \mu_i$, the coverage
probability $\sum_i \pi_i \mu_i(\{z \mid i \in \Gamma^\delta(z)\})$ is at least $1 - \delta$. -/
theorem conformal_coverage_ge_one_sub {N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (π : Convexity.StdSimplex ℝ≥0 (Fin N)) (μ : Fin N → Measure Z)
    (score : Fin N → Z → ℝ) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (hscore : ∀ i, AEMeasurable (score i) (μ i)) {δ : ℝ} (hδ0 : 0 < δ) :
    1 - δ ≤ ∑ i : Fin N, (π.weights i : ℝ) *
      (μ i).real {z | i ∈ conformalClassifier (fun j ↦ score j z)
        (conformalThreshold π μ score δ)} := by
  let c := conformalThreshold π μ score δ
  let _ := isProbabilityMeasure_conformalScoreLaw π μ score hμ hscore
  have htail : (conformalScoreLaw π μ score).real (Set.Iio c) ≤ δ := by
    simpa only [c, conformalThreshold_def] using
      Measure.measureReal_Iio_quantile_le (conformalScoreLaw π μ score) hδ0
  have hmix_real : (conformalScoreLaw π μ score).real (Set.Iio c) =
      ∑ i : Fin N, (π.weights i : ℝ) * ((μ i).map (score i)).real (Set.Iio c) := by
    rw [conformalScoreLaw_def, TauCeti.Probability.finiteMixtureMeasure_def, measureReal_def,
      _root_.sum_apply]
    have hfin : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        ((π.weights i : ℝ≥0∞) • (μ i).map (score i)) (Set.Iio c) ≠ ∞ := fun i _ ↦ by
      let _ := (Measure.isProbabilityMeasure_map_iff (hscore i)).mpr (hμ i)
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
    rw [ENNReal.toReal_sum hfin]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [_root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
        measureReal_def]
  have hcomp_eq : ∀ i : Fin N,
      (μ i).real {z | i ∈ conformalClassifier (fun j ↦ score j z) c} =
        1 - ((μ i).map (score i)).real (Set.Iio c) := by
    intro i
    let _ := hμ i
    let s : Set Z := score i ⁻¹' Set.Iio c
    have hs : NullMeasurableSet s (μ i) := (hscore i).nullMeasurableSet_preimage measurableSet_Iio
    have hset : {z | i ∈ conformalClassifier (fun j ↦ score j z) c} = sᶜ := by
      ext z; simp only [s, mem_conformalClassifier_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
        Set.mem_preimage, Set.mem_Iio, not_lt]
    have hadd : (μ i) s + (μ i) sᶜ = 1 := by rw [measure_add_measure_compl₀ hs, measure_univ]
    have hreal_add : (μ i).real s + (μ i).real sᶜ = 1 := by
      rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _)
        (measure_ne_top _ _), hadd, ENNReal.toReal_one]
    rw [hset, eq_sub_of_add_eq' hreal_add,
      map_measureReal_apply_of_aemeasurable (hscore i) measurableSet_Iio]
  have hsum_pi : ∑ i : Fin N, (π.weights i : ℝ) = 1 := by exact_mod_cast π.total_of_fintype
  have hcov_eq : ∑ i : Fin N, (π.weights i : ℝ) *
      (μ i).real {z | i ∈ conformalClassifier (fun j ↦ score j z) c} =
      1 - (conformalScoreLaw π μ score).real (Set.Iio c) := by
    simp_rw [hcomp_eq, mul_sub, mul_one, Finset.sum_sub_distrib, hsum_pi, hmix_real]
  rw [hcov_eq]; linarith

/-- Specialization of the conformal coverage guarantee and pointwise Bayes optimality to the Bayes
posterior nonconformity score $p_i(z)$. -/
theorem bayesConformal_coverage_ge_one_sub {N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (π : Convexity.StdSimplex ℝ≥0 (Fin N)) (μ : Fin N → Measure Z) (f : Fin N → Z → ℝ)
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (hf_meas : ∀ i, Measurable (f i))
    {δ : ℝ} (hδ0 : 0 < δ) :
    let post : Z → Fin N → ℝ :=
      fun z j ↦ bayesPosterior (fun k ↦ (π.weights k : ℝ)) f j z
    let c := conformalThreshold π μ (fun j z ↦ post z j) δ
    1 - δ ≤ ∑ i : Fin N, (π.weights i : ℝ) *
        (μ i).real {z | i ∈ conformalClassifier (post z) c} ∧
      ∀ z, bayesMarginalDensity (fun k ↦ (π.weights k : ℝ)) f z ≠ 0 →
        IsBayesOptimalAt (sizePenalizedReward (linearPenalty c)) (post z)
          (conformalClassifier (post z) c) := by
  intro post c
  have hpost_meas : ∀ i, AEMeasurable (fun z ↦ post z i) (μ i) := fun i ↦ by
    have hm : Measurable (fun z ↦ post z i) := by
      simp only [post, bayesPosterior_apply, bayesDiscriminant_apply, bayesMarginalDensity_apply]
      exact (measurable_const.mul (hf_meas i)).div
        (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (hf_meas j))
    exact hm.aemeasurable
  refine ⟨conformal_coverage_ge_one_sub π μ (fun j z ↦ post z j) hμ hpost_meas hδ0, ?_⟩
  intro z hmarg
  exact isBayesOptimalAt_sizePenalizedReward_conformal (sum_bayesPosterior_eq_one hmarg) c

end ConformalPrediction

/-! ### Non-degenerate three-class witness -/

section Witness

private lemma sortDesc_eq_refl_of_strictAnti {N : ℕ} {p : Fin N → ℝ} (hp : StrictAnti p) :
    Tuple.sortDesc p = Equiv.refl (Fin N) := by
  have hval : ∀ m : ℕ, ∀ k : Fin N, k.1 = m → Tuple.sortDesc p k = k := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro k hk; subst hk
        let j : Fin N := (Tuple.sortDesc p).symm k
        have hj_ge : k.1 ≤ j.1 := by
          by_contra hlt; have hlt' : j.1 < k.1 := lt_of_not_ge hlt
          have hinv : Tuple.sortDesc p j = k := Equiv.apply_symm_apply _ _
          rw [ih j.1 hlt' j rfl] at hinv; exact absurd (congrArg Fin.val hinv) (ne_of_lt hlt')
        have hk_le_ord : p k ≤ orderedDesc p k := by
          have h1 := antitone_orderedDesc p (Fin.le_def.mpr hj_ge)
          simpa only [orderedDesc_apply, j, Equiv.apply_symm_apply] using h1
        rw [orderedDesc_apply] at hk_le_ord
        have hsort_le : Tuple.sortDesc p k ≤ k := by
          by_contra hgt; exact absurd hk_le_ord (not_le.mpr (hp (lt_of_not_ge hgt)))
        rcases eq_or_lt_of_le (Fin.le_def.mp hsort_le) with heq | hlt
        · exact Fin.ext heq
        · have hinj := (Tuple.sortDesc p).injective (ih (Tuple.sortDesc p k).1 hlt _ rfl)
          exact absurd (congrArg Fin.val hinj) (ne_of_lt hlt)
  ext k; exact congrArg Fin.val (hval k.1 k rfl)

/-- Non-degenerate three-class (`N = 3`, `Z = Fin 2`) witness checking the single-block
constructions: permutation invariance (positive and negative witnesses), strict partial rejection of
size `2` under a nonlinear strictly discretely convex penalty, Ripley reject switching between firm
decision and full rejection, proportion-based optimality, and conformal `1 - δ` coverage. -/
theorem exists_nondegenerate_oneBlock_witness :
    ∃ (π : Convexity.StdSimplex ℝ≥0 (Fin 3)) (f : Fin 3 → Fin 2 → ℝ),
      (∀ i, 0 < π.weights i) ∧
      (∀ i z, 0 < f i z) ∧
      (∀ i, f i 0 + f i 1 = 1) ∧
      (∀ z, 0 < bayesMarginalDensity (fun j ↦ (π.weights j : ℝ)) f z) ∧
      IsPermInvariantReward (sizePenalizedReward (κ := Fin 3) (fun m ↦ (m : ℝ) ^ 2 / 10)) ∧
      ¬ IsPermInvariantReward (fun (I : Finset (Fin 3)) _ ↦ if (0 : Fin 3) ∈ I then 1 else 0) ∧
      (mMPClassifier (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 0)
        (convexInclusionIdx (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 0)
          (fun m ↦ (m : ℝ) ^ 2 / 10))).card = 2 ∧
      ripleyClassifier (1 / 2 : ℝ) (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 0) =
        {0} ∧
      ripleyClassifier (1 / 2 : ℝ) (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 1) =
        Finset.univ ∧
      IsBayesOptimalAt (sizePenalizedReward (fun m ↦ (m : ℝ) ^ 2 / 10))
        (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 0)
        (mMPClassifier (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 0)
          (convexInclusionIdx (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 0)
            (fun m ↦ (m : ℝ) ^ 2 / 10))) ∧
      IsBayesOptimalAt (propReward (3 / 10 : ℝ))
        (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 0)
        (mMPClassifier (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 0)
          (propInclusionIdx (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 0)
            (3 / 10 : ℝ))) ∧
      (let post : Fin 2 → Fin 3 → ℝ :=
        fun z i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i z
       let μ : Fin 3 → Measure (Fin 2) := fun i ↦
         ((f i 0).toNNReal : ℝ≥0∞) • Measure.dirac 0 +
           ((f i 1).toNNReal : ℝ≥0∞) • Measure.dirac 1
       let c := conformalThreshold π μ (fun j z ↦ post z j) (1 / 5 : ℝ)
       4 / 5 ≤ ∑ i : Fin 3, (π.weights i : ℝ) *
         (μ i).real {z | i ∈ conformalClassifier (post z) c}) := by
  let w : Fin 3 → ℝ≥0 := ![1 / 2, 1 / 3, 1 / 6]
  let π : Convexity.StdSimplex ℝ≥0 (Fin 3) :=
    { weights := Finsupp.equivFunOnFinite.symm w, nonneg := fun _ ↦ bot_le
      total := by rw [Finsupp.sum_fintype _ _ (by simp)]
                  simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_three, w]; norm_num }
  let f : Fin 3 → Fin 2 → ℝ := ![ ![2 / 3, 1 / 3], ![3 / 5, 2 / 5], ![1 / 5, 4 / 5] ]
  let g : ℕ → ℝ := fun m ↦ (m : ℝ) ^ 2 / 10
  have hg_conv : IsDiscreteConvex g := fun k ↦ by
    dsimp only [g]; push_cast; linarith [sq_nonneg (k : ℝ)]
  have hpi_i : ∀ i : Fin 3, (π.weights i : ℝ) = (w i : ℝ) := fun i ↦ by
    simp only [π, Finsupp.coe_equivFunOnFinite_symm]
  have hpi_pos : ∀ i : Fin 3, 0 < π.weights i := fun i ↦ by
    simp only [π, Finsupp.coe_equivFunOnFinite_symm]; fin_cases i <;> simp [w]
  have hf_pos : ∀ (i : Fin 3) (z : Fin 2), 0 < f i z := fun i z ↦ by
    fin_cases i <;> fin_cases z <;> simp only [f] <;> norm_num
  have hf_sum : ∀ i : Fin 3, f i 0 + f i 1 = 1 := fun i ↦ by
    fin_cases i <;> simp only [f] <;> norm_num
  have hmarg0 : bayesMarginalDensity (fun j ↦ (π.weights j : ℝ)) f 0 = 17 / 30 := by
    rw [bayesMarginalDensity_apply, Fin.sum_univ_three]
    simp only [bayesDiscriminant_apply, hpi_i, w, f]; norm_num
  have hmarg1 : bayesMarginalDensity (fun j ↦ (π.weights j : ℝ)) f 1 = 13 / 30 := by
    rw [bayesMarginalDensity_apply, Fin.sum_univ_three]
    simp only [bayesDiscriminant_apply, hpi_i, w, f]; norm_num
  have hmarg_pos : ∀ z : Fin 2, 0 < bayesMarginalDensity (fun j ↦ (π.weights j : ℝ)) f z :=
    fun z ↦ by
      fin_cases z
      · exact lt_of_lt_of_eq (by norm_num) hmarg0.symm
      · exact lt_of_lt_of_eq (by norm_num) hmarg1.symm
  have hp0 : (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 0) =
      ![10 / 17, 6 / 17, 1 / 17] := by
    ext i; rw [bayesPosterior_apply, bayesDiscriminant_apply, hmarg0, hpi_i]
    fin_cases i <;> simp only [w, f] <;> norm_num
  have hp1 : (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 1) =
      ![5 / 13, 4 / 13, 4 / 13] := by
    ext i; rw [bayesPosterior_apply, bayesDiscriminant_apply, hmarg1, hpi_i]
    fin_cases i <;> simp only [w, f] <;> norm_num
  have hsum0 : ∑ i : Fin 3, bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 0 = 1 :=
    sum_bayesPosterior_eq_one (by rw [hmarg0]; norm_num)
  have hneg : ¬ IsPermInvariantReward
      (fun (I : Finset (Fin 3)) _ ↦ if (0 : Fin 3) ∈ I then 1 else 0) := fun h ↦ by
    have h0 := h (Equiv.swap (0 : Fin 3) 1) {0} 0; simp at h0
  have hanti0 : StrictAnti (![10 / 17, 6 / 17, 1 / 17] : Fin 3 → ℝ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  have hsort0 := sortDesc_eq_refl_of_strictAnti hanti0
  have hord0 : orderedDesc (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 0) =
      ![10 / 17, 6 / 17, 1 / 17] := by rw [orderedDesc_def, hp0, hsort0]; rfl
  have hidx0 : convexInclusionIdx (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 0) g =
      2 := by
    rw [convexInclusionIdx_def, hord0]
    have hfilt : Finset.univ.filter (fun k : Fin 3 ↦ g (k.1 + 1) - g k.1 ≤
        (![10 / 17, 6 / 17, 1 / 17] : Fin 3 → ℝ) k) = {0, 1} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, g]
      fin_cases k <;> norm_num
    rw [hfilt]; decide
  have hcard2 : (mMPClassifier (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 0)
      (convexInclusionIdx (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 0) g)).card =
      2 := by rw [hidx0, card_mMPClassifier _ (by decide)]
  have hrip0 : ripleyClassifier (1 / 2 : ℝ)
      (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 0) = {0} := by
    rw [ripleyClassifier_apply, hord0]
    have hgt : (1 / 2 : ℝ) < (![10 / 17, 6 / 17, 1 / 17] : Fin 3 → ℝ) 0 := by norm_num
    simp only [gt_iff_lt, hgt, ↓reduceIte, mapSingleton_def, hp0, hsort0, Equiv.refl_apply]
  have hrip1 : ripleyClassifier (1 / 2 : ℝ)
      (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 1) = Finset.univ := by
    have hle : orderedDesc (fun i ↦ bayesPosterior (fun j ↦ (π.weights j : ℝ)) f i 1) 0 ≤
        1 / 2 := by
      rw [hp1, orderedDesc_apply]
      generalize Tuple.sortDesc (![5 / 13, 4 / 13, 4 / 13] : Fin 3 → ℝ) 0 = idx
      fin_cases idx <;> norm_num
    rw [ripleyClassifier_apply]; simp only [gt_iff_lt, not_lt.mpr hle, ↓reduceIte]
  have hopt_conv := isBayesOptimalAt_sizePenalizedReward_convexInclusionIdx hg_conv hsum0
  have hopt_prop := isBayesOptimalAt_propReward_mMPClassifier (by norm_num : (0 : ℝ) ≤ 3 / 10)
    (by rw [hord0]; norm_num) hsum0
  let μ : Fin 3 → Measure (Fin 2) := fun i ↦
    ((f i 0).toNNReal : ℝ≥0∞) • Measure.dirac 0 + ((f i 1).toNNReal : ℝ≥0∞) • Measure.dirac 1
  have hμ_prob : ∀ i : Fin 3, IsProbabilityMeasure (μ i) := fun i ↦ by
    constructor; simp only [μ, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ,
      mul_one]
    fin_cases i <;> simp only [f] <;>
      · rw [← ENNReal.coe_add, ← Real.toNNReal_add (by norm_num) (by norm_num)]; norm_num
  have hcov := (bayesConformal_coverage_ge_one_sub π μ f hμ_prob
    (fun _ ↦ Measurable.of_discrete) (by norm_num : (0 : ℝ) < 1 / 5)).1
  exact ⟨π, f, hpi_pos, hf_pos, hf_sum, hmarg_pos,
    isPermInvariantReward_sizePenalizedReward g, hneg, hcard2, hrip0, hrip1,
    hopt_conv, hopt_prop, by linarith⟩

end Witness

end Papers.arxiv_2202_14011
