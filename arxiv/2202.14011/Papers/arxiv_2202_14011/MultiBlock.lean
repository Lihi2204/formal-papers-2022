module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Måns Karlsson, Ola Hössjer, "Classification
   Under Partial Reject Options", arXiv:2202.14011, https://arxiv.org/abs/2202.14011. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_14011.StatisticalModel
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Several Blocks of Categories and Composite Classifiers

Formalization of Section 4 through Example 4 of Karlsson and Hössjer,
*Classification Under Partial Reject Options* (`arXiv:2202.14011`), covering partitioned category
spaces, block-invariant and block-penalized reward functions, composite classifiers, and Bayes
optimality for general and composite proportion-based rewards. Example 5 (indifference zones) and
the concrete multi-block witness live in `Papers.arxiv_2202_14011.IndifferenceZones`.

## Main declarations

* `Papers.arxiv_2202_14011.blockSet`, `Papers.arxiv_2202_14011.blockSlice`,
  `Papers.arxiv_2202_14011.adjacentBlockOf`,
  `Papers.arxiv_2202_14011.mem_blockSet_adjacentBlockOf_iff`: block-partition projections and
  the canonical adjacent-interval partition of $\mathrm{Fin}\,(\sum_k N_k)$.
* `Papers.arxiv_2202_14011.IsBlockInvariantReward`,
  `Papers.arxiv_2202_14011.blockPenalizedReward`,
  `Papers.arxiv_2202_14011.withinBlockPosterior`,
  `Papers.arxiv_2202_14011.blockOrderedDesc`, `Papers.arxiv_2202_14011.blockProb`,
  `Papers.arxiv_2202_14011.blockTopKSum`, `Papers.arxiv_2202_14011.compositeClassifier`:
  block-invariant rewards, within-block ordered posteriors, and composite classifiers
  $\hat{I}_{\mathbf{m}}$.
* `Papers.arxiv_2202_14011.blockObjective`,
  `Papers.arxiv_2202_14011.isBayesOptimalAt_blockPenalizedReward_compositeClassifier`,
  `Papers.arxiv_2202_14011.expectedReward_le_blockPenalizedReward_compositeClassifier`:
  pointwise and global Bayes optimality of composite classifiers for block-penalized rewards.
* `Papers.arxiv_2202_14011.compositePropReward`,
  `Papers.arxiv_2202_14011.compositePropOptCount`,
  `Papers.arxiv_2202_14011.isBayesOptimalAt_compositePropReward_compositeClassifier`,
  `Papers.arxiv_2202_14011.compositeClassifier_compositePropOptCount_nonempty_iff`,
  `Papers.arxiv_2202_14011.compositePropReward_eq_same_cost`,
  `Papers.arxiv_2202_14011.compositePropOptCount_eq_of_blockProb_eq_one`:
  composite proportion-based reward functions, separable thresholding rule, nonemptiness bound, and
  equal-cost / single-block specializations.

## Source correspondence

From `Class_part_reject_6.tex`, Section 4:

* Equation `(\ref{cNk})`: `adjacentBlockOf`, `mem_blockSet_adjacentBlockOf_iff`,
  `card_blockSet_adjacentBlockOf`.
* Definition `\ref{def4}`, `(\ref{Rgk})`, `(\ref{cIk})`: `IsBlockInvariantReward`,
  `blockPenalizedReward`, `isBlockInvariantReward_blockPenalizedReward`, `blockSlice`.
* Equations `(\ref{bn})`, `(\ref{Ibnz})`, `(\ref{nzSum})`: `withinBlockPosterior`,
  `blockOrderedDesc`, `compositeClassifier`, `card_blockSlice_compositeClassifier`,
  `card_compositeClassifier`.
* Proposition `\ref{Prop:Several}`, `(\ref{nkz})`, `(\ref{vk})`, `(\ref{VzProof2})`: `blockProb`,
  `blockTopKSum`, `blockObjective`, `condValue_blockPenalizedReward_le`,
  `condValue_blockPenalizedReward_compositeClassifier`,
  `isBayesOptimalAt_blockPenalizedReward_compositeClassifier`,
  `expectedReward_le_blockPenalizedReward_compositeClassifier`.
* Example 4 (`(\ref{Rgkab})`, Corollary `\ref{cor:3}`, `(\ref{nkzab})`, `(\ref{mkprimbis})`,
  `(\ref{VzSeveral})`, `(\ref{RcMany})`): `compositePropReward`,
  `condValue_compositePropReward_compositeClassifier_eq_sum_term`, `compositePropOptCount`,
  `isBayesOptimalAt_compositePropReward_compositeClassifier`,
  `compositeClassifier_compositePropOptCount_nonempty_iff`, `compositePropReward_eq_same_cost`,
  `compositePropOptCount_eq_of_blockProb_eq_one`,
  `isBayesOptimalAt_compositePropReward_knownBlock`,
  `compositePropOptCount_ne_zero_of_blockProb_eq_one_of_b_eq_zero`,
  `exists_compositePropOptCount_ne_zero_of_b_eq_zero`.

## Formalization Notes

* Section 4 (`Class_part_reject_6.tex`, lines 522--528, special case $P_k = 1$): under Definition 6
  (`0 ≤ a ≤ b`), `b = 0` is permitted, and when `b = 0` the threshold formula `(\ref{mkprimbis})`
  gives `m_l(z) ≥ 1` (`compositePropOptCount ... a 0 l ≠ 0`,
  `compositePropOptCount_ne_zero_of_blockProb_eq_one_of_b_eq_zero`,
  `exists_compositePropOptCount_ne_zero_of_b_eq_zero`) whenever `blockSizes l > 0` and `l ≠ k`,
  because every count ties in `compositePropTerm` at `P_l = 0, b = 0`. Requiring `b > 0` yields
  `m_l(z) = 0` (`compositePropOptCount_eq_of_blockProb_eq_one`), while `m_l = 0` remains Bayes
  optimal for all `b ≥ 0` (`isBayesOptimalAt_compositePropReward_knownBlock`).
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2202_14011

/-! ### Block partitions and adjacent intervals -/

section BlockPartitions

/-- The finset of categories belonging to block `k` under assignment `blockOf : κ → Fin K`. -/
def blockSet {K : ℕ} {κ : Type*} [Fintype κ] (blockOf : κ → Fin K) (k : Fin K) : Finset κ :=
  Finset.univ.filter fun i ↦ blockOf i = k

lemma blockSet_def {K : ℕ} {κ : Type*} [Fintype κ] (blockOf : κ → Fin K) (k : Fin K) :
    blockSet blockOf k = Finset.univ.filter fun i ↦ blockOf i = k := rfl

@[simp, grind =]
lemma mem_blockSet_iff {K : ℕ} {κ : Type*} [Fintype κ] (blockOf : κ → Fin K) (k : Fin K)
    (i : κ) :
    i ∈ blockSet blockOf k ↔ blockOf i = k := by
  simp [blockSet]

lemma pairwiseDisjoint_blockSet {K : ℕ} {κ : Type*} [Fintype κ] (blockOf : κ → Fin K) :
    Pairwise fun k l ↦ Disjoint (blockSet blockOf k) (blockSet blockOf l) := by
  intro k l hkl
  refine Finset.disjoint_left.mpr fun i hik hil ↦ ?_
  rw [mem_blockSet_iff] at hik hil
  exact hkl (hik.symm.trans hil)

lemma biUnion_blockSet {K : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (blockOf : κ → Fin K) :
    Finset.univ.biUnion (blockSet blockOf) = Finset.univ := by
  ext i
  simp

/-- The slice $\mathcal{I}_k = \mathcal{I} \cap \mathcal{N}_k$ of classified categories in
block `k`. -/
def blockSlice {K : ℕ} {κ : Type*} (blockOf : κ → Fin K) (I : Finset κ) (k : Fin K) :
    Finset κ :=
  I.filter fun i ↦ blockOf i = k

lemma blockSlice_def {K : ℕ} {κ : Type*} (blockOf : κ → Fin K) (I : Finset κ) (k : Fin K) :
    blockSlice blockOf I k = I.filter fun i ↦ blockOf i = k := rfl

@[simp, grind =]
lemma mem_blockSlice_iff {K : ℕ} {κ : Type*} (blockOf : κ → Fin K) (I : Finset κ) (k : Fin K)
    (i : κ) :
    i ∈ blockSlice blockOf I k ↔ i ∈ I ∧ blockOf i = k :=
  Finset.mem_filter

lemma blockSlice_eq_inter {K : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (blockOf : κ → Fin K) (I : Finset κ) (k : Fin K) :
    blockSlice blockOf I k = I ∩ blockSet blockOf k := by
  ext i
  simp

lemma card_blockSlice_le {K : ℕ} {κ : Type*} (blockOf : κ → Fin K) (I : Finset κ) (k : Fin K) :
    (blockSlice blockOf I k).card ≤ I.card :=
  Finset.card_filter_le I _

lemma pairwiseDisjoint_blockSlice {K : ℕ} {κ : Type*} (blockOf : κ → Fin K) (I : Finset κ) :
    Pairwise fun k l ↦ Disjoint (blockSlice blockOf I k) (blockSlice blockOf I l) := by
  intro k l hkl
  refine Finset.disjoint_left.mpr fun i hik hil ↦ ?_
  rw [mem_blockSlice_iff] at hik hil
  exact hkl (hik.2.symm.trans hil.2)

lemma biUnion_blockSlice {K : ℕ} {κ : Type*} [DecidableEq κ] (blockOf : κ → Fin K)
    (I : Finset κ) :
    Finset.univ.biUnion (blockSlice blockOf I) = I := by
  ext i
  simp

lemma card_eq_sum_card_blockSlice {K : ℕ} {κ : Type*} (blockOf : κ → Fin K) (I : Finset κ) :
    I.card = ∑ k : Fin K, (blockSlice blockOf I k).card := by
  classical
  conv_lhs => rw [← biUnion_blockSlice blockOf I]
  exact Finset.card_biUnion fun k _ l _ hkl ↦ pairwiseDisjoint_blockSlice blockOf I hkl

lemma card_sdiff_blockSlice {K : ℕ} {κ : Type*} [DecidableEq κ]
    (blockOf : κ → Fin K) (I : Finset κ) (k : Fin K) :
    (I \ blockSlice blockOf I k).card = I.card - (blockSlice blockOf I k).card :=
  Finset.card_sdiff_of_subset (Finset.filter_subset _ I)

lemma card_sub_card_blockSlice_eq_sum {K : ℕ} {κ : Type*} (blockOf : κ → Fin K)
    (I : Finset κ) (k : Fin K) :
    I.card - (blockSlice blockOf I k).card =
      ∑ l ∈ Finset.univ.erase k, (blockSlice blockOf I l).card := by
  rw [card_eq_sum_card_blockSlice blockOf I,
    ← Finset.add_sum_erase Finset.univ (fun l ↦ (blockSlice blockOf I l).card) (Finset.mem_univ k),
    Nat.add_sub_cancel_left]

lemma sum_blockSlice_eq {K : ℕ} {κ : Type*} {M : Type*} [AddCommMonoid M]
    (blockOf : κ → Fin K) (I : Finset κ) (f : κ → M) :
    ∑ k : Fin K, ∑ i ∈ blockSlice blockOf I k, f i = ∑ i ∈ I, f i := by
  classical
  conv_rhs => rw [← biUnion_blockSlice blockOf I]
  exact (Finset.sum_biUnion fun k _ l _ hkl ↦ pairwiseDisjoint_blockSlice blockOf I hkl).symm

lemma sum_comp_blockOf {K : ℕ} {κ : Type*} [Fintype κ]
    (blockOf : κ → Fin K) (h : Fin K → ℝ) (p : κ → ℝ) :
    ∑ i : κ, h (blockOf i) * p i = ∑ k : Fin K, (∑ i ∈ blockSet blockOf k, p i) * h k := by
  classical
  calc ∑ i : κ, h (blockOf i) * p i
      = ∑ i ∈ Finset.univ.biUnion (blockSet blockOf), h (blockOf i) * p i := by
          rw [biUnion_blockSet]
    _ = ∑ k : Fin K, ∑ i ∈ blockSet blockOf k, h (blockOf i) * p i :=
          Finset.sum_biUnion fun k _ l _ hkl ↦ pairwiseDisjoint_blockSet blockOf hkl
    _ = ∑ k : Fin K, ∑ i ∈ blockSet blockOf k, h k * p i := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(mem_blockSet_iff blockOf k i).mp hi]
    _ = ∑ k : Fin K, h k * ∑ i ∈ blockSet blockOf k, p i := by
          refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ k : Fin K, (∑ i ∈ blockSet blockOf k, p i) * h k := by
          refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Canonical block assignment partitioning `Fin (∑ k : Fin K, blockSizes k)` into adjacent
intervals of sizes `blockSizes k`. -/
def adjacentBlockOf {K : ℕ} (blockSizes : Fin K → ℕ)
    (i : Fin (∑ k : Fin K, blockSizes k)) : Fin K :=
  (finSigmaFinEquiv.symm i).1

lemma adjacentBlockOf_def {K : ℕ} (blockSizes : Fin K → ℕ) :
    adjacentBlockOf blockSizes = fun i ↦ (finSigmaFinEquiv.symm i).1 := rfl

@[simp, grind =]
lemma adjacentBlockOf_apply {K : ℕ} (blockSizes : Fin K → ℕ)
    (i : Fin (∑ k : Fin K, blockSizes k)) :
    adjacentBlockOf blockSizes i = (finSigmaFinEquiv.symm i).1 := rfl

lemma adjacentBlockOf_finSigmaFinEquiv {K : ℕ} (blockSizes : Fin K → ℕ)
    (k : Fin K) (j : Fin (blockSizes k)) :
    adjacentBlockOf blockSizes (finSigmaFinEquiv ⟨k, j⟩) = k := by
  simp [adjacentBlockOf]

private lemma sum_finCastLE_eq_sum_filter_lt {K : ℕ} (blockSizes : Fin K → ℕ) (k : Fin K) :
    (∑ l : Fin k.1, blockSizes (Fin.castLE k.2.le l)) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin K ↦ l < k), blockSizes l := by
  have heq : Finset.univ.filter (fun l : Fin K ↦ l < k) =
      Finset.univ.image (fun l : Fin k.1 ↦ Fin.castLE k.2.le l) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.lt_def,
      Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun hlt ↦ ⟨⟨l.1, hlt⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.2⟩
  rw [heq, Finset.sum_image]
  intro a _ b _ hab
  ext
  simpa using congrArg Fin.val hab

private lemma sum_filter_le_eq_sum_filter_lt_add {K : ℕ} (blockSizes : Fin K → ℕ) (k : Fin K) :
    (∑ l ∈ Finset.univ.filter (fun l : Fin K ↦ l ≤ k), blockSizes l) =
      (∑ l ∈ Finset.univ.filter (fun l : Fin K ↦ l < k), blockSizes l) + blockSizes k := by
  have hset : Finset.univ.filter (fun l : Fin K ↦ l ≤ k) =
      insert k (Finset.univ.filter (fun l : Fin K ↦ l < k)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  rw [hset, Finset.sum_insert (by simp), add_comm]

/-- Exact adjacent-interval characterization of the $k$-th block $\mathcal{N}_k$: category `i`
lies in `blockSet (adjacentBlockOf blockSizes) k` if and only if
$\sum_{l < k} N_l \le i < \sum_{l \le k} N_l$. -/
theorem mem_blockSet_adjacentBlockOf_iff {K : ℕ} (blockSizes : Fin K → ℕ) (k : Fin K)
    (i : Fin (∑ l : Fin K, blockSizes l)) :
    i ∈ blockSet (adjacentBlockOf blockSizes) k ↔
      (∑ l ∈ Finset.univ.filter (fun l : Fin K ↦ l < k), blockSizes l) ≤ (i : ℕ) ∧
        (i : ℕ) < ∑ l ∈ Finset.univ.filter (fun l : Fin K ↦ l ≤ k), blockSizes l := by
  rw [mem_blockSet_iff, adjacentBlockOf_apply, sum_filter_le_eq_sum_filter_lt_add]
  constructor
  · intro hk
    have hidx : ∃ j : Fin (blockSizes k), finSigmaFinEquiv ⟨k, j⟩ = i := by
      refine ⟨cast (by rw [hk]) (finSigmaFinEquiv.symm i).2, ?_⟩
      have hpair : (⟨k, cast (by rw [hk]) (finSigmaFinEquiv.symm i).2⟩ :
          (l : Fin K) × Fin (blockSizes l)) = finSigmaFinEquiv.symm i :=
        Sigma.ext hk.symm (by simp)
      rw [hpair, Equiv.apply_symm_apply]
    rcases hidx with ⟨j, rfl⟩
    rw [finSigmaFinEquiv_apply, sum_finCastLE_eq_sum_filter_lt]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.2 _⟩
  · rintro ⟨hlo, hhi⟩
    set p := finSigmaFinEquiv.symm i with hp
    have hval : (i : ℕ) = (finSigmaFinEquiv p : ℕ) := by
      rw [hp, Equiv.apply_symm_apply]
    rw [finSigmaFinEquiv_apply, sum_finCastLE_eq_sum_filter_lt blockSizes p.1] at hval
    have hlt_false : ¬ p.1 < k := by
      intro hpk
      have hsub : insert p.1 (Finset.univ.filter (fun l : Fin K ↦ l < p.1)) ⊆
          Finset.univ.filter (fun l : Fin K ↦ l < k) := by
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        rcases hl with rfl | hl
        · exact hpk
        · exact hl.trans hpk
      have hle := Finset.sum_le_sum_of_subset (f := blockSizes) hsub
      rw [Finset.sum_insert (by simp)] at hle
      have hp2 := p.2.2
      omega
    have hgt_false : ¬ k < p.1 := by
      intro hkp
      have hsub : insert k (Finset.univ.filter (fun l : Fin K ↦ l < k)) ⊆
          Finset.univ.filter (fun l : Fin K ↦ l < p.1) := by
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        rcases hl with rfl | hl
        · exact hkp
        · exact hl.trans hkp
      have hle := Finset.sum_le_sum_of_subset (f := blockSizes) hsub
      rw [Finset.sum_insert (by simp)] at hle
      omega
    exact le_antisymm (not_lt.mp hgt_false) (not_lt.mp hlt_false)

lemma blockSet_adjacentBlockOf_eq_image {K : ℕ} (blockSizes : Fin K → ℕ) (k : Fin K) :
    blockSet (adjacentBlockOf blockSizes) k =
      Finset.univ.image (fun j : Fin (blockSizes k) ↦ finSigmaFinEquiv ⟨k, j⟩) := by
  ext i
  simp only [mem_blockSet_iff, adjacentBlockOf_apply, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hk
    refine ⟨cast (by rw [hk]) (finSigmaFinEquiv.symm i).2, ?_⟩
    have hpair : (⟨k, cast (by rw [hk]) (finSigmaFinEquiv.symm i).2⟩ :
        (l : Fin K) × Fin (blockSizes l)) = finSigmaFinEquiv.symm i :=
      Sigma.ext hk.symm (by simp)
    rw [hpair, Equiv.apply_symm_apply]
  · rintro ⟨j, rfl⟩
    simp

/-- The $k$-th adjacent block has cardinality `blockSizes k`. -/
lemma card_blockSet_adjacentBlockOf {K : ℕ} (blockSizes : Fin K → ℕ) (k : Fin K) :
    (blockSet (adjacentBlockOf blockSizes) k).card = blockSizes k := by
  rw [blockSet_adjacentBlockOf_eq_image, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    simpa using finSigmaFinEquiv.injective hab

lemma card_blockSlice_adjacentBlockOf_le {K : ℕ} (blockSizes : Fin K → ℕ)
    (I : Finset (Fin (∑ k : Fin K, blockSizes k))) (k : Fin K) :
    (blockSlice (adjacentBlockOf blockSizes) I k).card ≤ blockSizes k := by
  rw [← card_blockSet_adjacentBlockOf blockSizes k, blockSlice_eq_inter]
  exact Finset.card_le_card Finset.inter_subset_right

end BlockPartitions

/-! ### Block-invariant rewards and composite classifiers -/

section BlockInvariantAndComposite

/-- A reward function $R(\mathcal{I}, i)$ is block invariant with respect to block assignment
`blockOf : κ → Fin K` if $R(\tau(\mathcal{I}), \tau(i)) = R(\mathcal{I}, i)$ for every
permutation $\tau$ preserving every block ($\mathrm{blockOf}(\tau(i)) = \mathrm{blockOf}(i)$). -/
def IsBlockInvariantReward {K : ℕ} {κ : Type*} (blockOf : κ → Fin K)
    (R : Finset κ → κ → ℝ) : Prop :=
  ∀ (τ : Equiv.Perm κ), (∀ i, blockOf (τ i) = blockOf i) →
    ∀ I i, R (I.map τ.toEmbedding) (τ i) = R I i

lemma isBlockInvariantReward_def {K : ℕ} {κ : Type*} (blockOf : κ → Fin K)
    (R : Finset κ → κ → ℝ) :
    IsBlockInvariantReward blockOf R =
      (∀ (τ : Equiv.Perm κ), (∀ i, blockOf (τ i) = blockOf i) →
        ∀ I i, R (I.map τ.toEmbedding) (τ i) = R I i) := rfl

@[simp, grind =]
lemma isBlockInvariantReward_iff {K : ℕ} {κ : Type*} (blockOf : κ → Fin K)
    (R : Finset κ → κ → ℝ) :
    IsBlockInvariantReward blockOf R ↔
      ∀ (τ : Equiv.Perm κ), (∀ i, blockOf (τ i) = blockOf i) →
        ∀ I i, R (I.map τ.toEmbedding) (τ i) = R I i :=
  Iff.rfl

lemma isBlockInvariantReward_iff_image {K : ℕ} {κ : Type*} [DecidableEq κ]
    (blockOf : κ → Fin K) (R : Finset κ → κ → ℝ) :
    IsBlockInvariantReward blockOf R ↔
      ∀ (τ : Equiv.Perm κ), (∀ i, blockOf (τ i) = blockOf i) →
        ∀ I i, R (I.image τ) (τ i) = R I i := by
  simp only [isBlockInvariantReward_iff, Finset.map_eq_image]
  rfl

lemma forall_blockOf_perm_iff_image_blockSet {K : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (blockOf : κ → Fin K) (τ : Equiv.Perm κ) :
    (∀ i, blockOf (τ i) = blockOf i) ↔
      ∀ k : Fin K, (blockSet blockOf k).image τ = blockSet blockOf k := by
  constructor
  · intro h k
    ext j
    simp only [Finset.mem_image, mem_blockSet_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [h i, hi]
    · intro hj
      refine ⟨τ.symm j, ?_, τ.apply_symm_apply j⟩
      have hsym := h (τ.symm j)
      rw [τ.apply_symm_apply] at hsym
      exact hsym.symm.trans hj
  · intro h i
    have hi : i ∈ blockSet blockOf (blockOf i) := (mem_blockSet_iff _ _ _).mpr rfl
    have him : τ i ∈ (blockSet blockOf (blockOf i)).image τ := Finset.mem_image_of_mem τ hi
    rw [h (blockOf i), mem_blockSet_iff] at him
    exact him

/-- Block-penalized reward function
$R(\mathcal{I}, i) = 1(i \in \mathcal{I}) -
g_{k(i)}(|\mathcal{I}_{k(i)}|, |\mathcal{I}| - |\mathcal{I}_{k(i)}|)$. -/
def blockPenalizedReward {K : ℕ} {κ : Type*} [DecidableEq κ] (blockOf : κ → Fin K)
    (g : Fin K → ℕ → ℕ → ℝ) (I : Finset κ) (i : κ) : ℝ :=
  (if i ∈ I then 1 else 0) -
    g (blockOf i) (blockSlice blockOf I (blockOf i)).card
      (I.card - (blockSlice blockOf I (blockOf i)).card)

lemma blockPenalizedReward_def {K : ℕ} {κ : Type*} [DecidableEq κ] (blockOf : κ → Fin K)
    (g : Fin K → ℕ → ℕ → ℝ) (I : Finset κ) :
    blockPenalizedReward blockOf g I = fun i ↦ (if i ∈ I then 1 else 0) -
      g (blockOf i) (blockSlice blockOf I (blockOf i)).card
        (I.card - (blockSlice blockOf I (blockOf i)).card) := rfl

@[simp, grind =]
lemma blockPenalizedReward_apply {K : ℕ} {κ : Type*} [DecidableEq κ] (blockOf : κ → Fin K)
    (g : Fin K → ℕ → ℕ → ℝ) (I : Finset κ) (i : κ) :
    blockPenalizedReward blockOf g I i = (if i ∈ I then 1 else 0) -
      g (blockOf i) (blockSlice blockOf I (blockOf i)).card
        (I.card - (blockSlice blockOf I (blockOf i)).card) := rfl

private lemma blockSlice_map_perm {K : ℕ} {κ : Type*} (blockOf : κ → Fin K) (τ : Equiv.Perm κ)
    (hτ : ∀ i, blockOf (τ i) = blockOf i) (I : Finset κ) (k : Fin K) :
    blockSlice blockOf (I.map τ.toEmbedding) k = (blockSlice blockOf I k).map τ.toEmbedding := by
  ext j
  simp only [mem_blockSlice_iff, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hblk⟩
    refine ⟨i, ⟨hi, ?_⟩, rfl⟩
    rw [← hτ i]
    exact hblk
  · rintro ⟨i, ⟨hi, hblk⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, (hτ i).trans hblk⟩

/-- Every block-penalized reward function is block invariant. -/
theorem isBlockInvariantReward_blockPenalizedReward {K : ℕ} {κ : Type*} [DecidableEq κ]
    (blockOf : κ → Fin K) (g : Fin K → ℕ → ℕ → ℝ) :
    IsBlockInvariantReward blockOf (blockPenalizedReward blockOf g) := by
  intro τ hτ I i
  have hmem : τ i ∈ I.map τ.toEmbedding ↔ i ∈ I := by
    simp
  have hslice := blockSlice_map_perm blockOf τ hτ I (blockOf i)
  have hcard2 : (I.map τ.toEmbedding).card = I.card := Finset.card_map _
  simp only [blockPenalizedReward_apply, hτ i, hmem, hslice, Finset.card_map, hcard2]

/-- Restriction of a posterior vector `p` on `Fin (∑ k, blockSizes k)` to block `k`. -/
def withinBlockPosterior {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (k : Fin K) : Fin (blockSizes k) → ℝ :=
  fun j ↦ p (finSigmaFinEquiv ⟨k, j⟩)

lemma withinBlockPosterior_def {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (k : Fin K) :
    withinBlockPosterior blockSizes p k = fun j ↦ p (finSigmaFinEquiv ⟨k, j⟩) := rfl

@[simp, grind =]
lemma withinBlockPosterior_apply {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (k : Fin K) (j : Fin (blockSizes k)) :
    withinBlockPosterior blockSizes p k j = p (finSigmaFinEquiv ⟨k, j⟩) := rfl

lemma withinBlockPosterior_nonneg {K : ℕ} {blockSizes : Fin K → ℕ}
    {p : Fin (∑ k : Fin K, blockSizes k) → ℝ} (hp : ∀ i, 0 ≤ p i) (k : Fin K)
    (j : Fin (blockSizes k)) :
    0 ≤ withinBlockPosterior blockSizes p k j :=
  hp _

/-- Descending sorted posterior probabilities within block `k`:
$p_{(k, N_k)} \ge p_{(k, N_k - 1)} \ge \dots \ge p_{(k, 1)}$. -/
noncomputable def blockOrderedDesc {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (k : Fin K) : Fin (blockSizes k) → ℝ :=
  orderedDesc (withinBlockPosterior blockSizes p k)

lemma blockOrderedDesc_def {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (k : Fin K) :
    blockOrderedDesc blockSizes p k = orderedDesc (withinBlockPosterior blockSizes p k) := rfl

@[simp, grind =]
lemma blockOrderedDesc_apply {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (k : Fin K) (t : Fin (blockSizes k)) :
    blockOrderedDesc blockSizes p k t = orderedDesc (withinBlockPosterior blockSizes p k) t := rfl

lemma antitone_blockOrderedDesc {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (k : Fin K) :
    Antitone (blockOrderedDesc blockSizes p k) :=
  antitone_orderedDesc _

lemma blockOrderedDesc_nonneg {K : ℕ} {blockSizes : Fin K → ℕ}
    {p : Fin (∑ k : Fin K, blockSizes k) → ℝ} (hp : ∀ i, 0 ≤ p i) (k : Fin K)
    (t : Fin (blockSizes k)) :
    0 ≤ blockOrderedDesc blockSizes p k t :=
  orderedDesc_nonneg (withinBlockPosterior_nonneg hp k) t

/-- Total posterior probability $P_k = \sum_{i \in \mathcal{N}_k} p_i$ assigned to block `k`. -/
def blockProb {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (k : Fin K) : ℝ :=
  ∑ j : Fin (blockSizes k), withinBlockPosterior blockSizes p k j

lemma blockProb_def {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) :
    blockProb blockSizes p =
      fun k ↦ ∑ j : Fin (blockSizes k), withinBlockPosterior blockSizes p k j := rfl

@[simp, grind =]
lemma blockProb_apply {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (k : Fin K) :
    blockProb blockSizes p k =
      ∑ j : Fin (blockSizes k), withinBlockPosterior blockSizes p k j := rfl

lemma blockProb_eq_sum_blockSet {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (k : Fin K) :
    blockProb blockSizes p k = ∑ i ∈ blockSet (adjacentBlockOf blockSizes) k, p i := by
  rw [blockSet_adjacentBlockOf_eq_image, Finset.sum_image]
  · rfl
  · intro a _ b _ hab
    simpa using finSigmaFinEquiv.injective hab

lemma blockProb_nonneg {K : ℕ} {blockSizes : Fin K → ℕ}
    {p : Fin (∑ k : Fin K, blockSizes k) → ℝ} (hp : ∀ i, 0 ≤ p i) (k : Fin K) :
    0 ≤ blockProb blockSizes p k :=
  Finset.sum_nonneg fun j _ ↦ withinBlockPosterior_nonneg hp k j

lemma sum_blockProb_eq_sum {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) :
    ∑ k : Fin K, blockProb blockSizes p k = ∑ i : Fin (∑ k : Fin K, blockSizes k), p i := by
  simp only [blockProb_apply, withinBlockPosterior_apply]
  rw [← Fintype.sum_sigma']
  exact Equiv.sum_comp finSigmaFinEquiv p

/-- Sum $v_k(m_k; z) = \sum_{j = 1}^{m_k} p_{(k, N_k + 1 - j)}$ of the $m_k$ largest posterior
probabilities within block `k`. -/
noncomputable def blockTopKSum {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (k : Fin K) (m_k : ℕ) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin (blockSizes k) ↦ (t : ℕ) < m_k),
    blockOrderedDesc blockSizes p k t

lemma blockTopKSum_def {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (k : Fin K) :
    blockTopKSum blockSizes p k = fun m_k ↦
      ∑ t ∈ Finset.univ.filter (fun t : Fin (blockSizes k) ↦ (t : ℕ) < m_k),
        blockOrderedDesc blockSizes p k t := rfl

@[simp, grind =]
lemma blockTopKSum_apply {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (k : Fin K) (m_k : ℕ) :
    blockTopKSum blockSizes p k m_k =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (blockSizes k) ↦ (t : ℕ) < m_k),
        blockOrderedDesc blockSizes p k t := rfl

lemma blockTopKSum_zero {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (k : Fin K) :
    blockTopKSum blockSizes p k 0 = 0 := by
  simp [blockTopKSum]

lemma blockTopKSum_succ_sub {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (k : Fin K) {m_k : ℕ} (hm : m_k < blockSizes k) :
    blockTopKSum blockSizes p k (m_k + 1) - blockTopKSum blockSizes p k m_k =
      blockOrderedDesc blockSizes p k ⟨m_k, hm⟩ := by
  have hset : Finset.univ.filter (fun t : Fin (blockSizes k) ↦ (t : ℕ) < m_k + 1) =
      insert ⟨m_k, hm⟩ (Finset.univ.filter (fun t : Fin (blockSizes k) ↦ (t : ℕ) < m_k)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [blockTopKSum_apply, blockTopKSum_apply, hset, Finset.sum_insert (by simp),
    add_sub_cancel_right]

/-- Composite classifier $\hat{I}_{\mathbf{m}}$ selecting the `mvec k` categories with the largest
posterior probabilities from each block `k`. -/
noncomputable def compositeClassifier {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (mvec : Fin K → ℕ) :
    Finset (Fin (∑ k : Fin K, blockSizes k)) :=
  Finset.univ.biUnion fun k ↦
    (Finset.univ.filter (fun t : Fin (blockSizes k) ↦ (t : ℕ) < mvec k)).image
      (fun t ↦ finSigmaFinEquiv ⟨k, Tuple.sortDesc (withinBlockPosterior blockSizes p k) t⟩)

lemma compositeClassifier_def {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) :
    compositeClassifier blockSizes p = fun mvec ↦ Finset.univ.biUnion fun k ↦
      (Finset.univ.filter (fun t : Fin (blockSizes k) ↦ (t : ℕ) < mvec k)).image
        (fun t ↦
          finSigmaFinEquiv ⟨k, Tuple.sortDesc (withinBlockPosterior blockSizes p k) t⟩) :=
  rfl

@[simp, grind =]
lemma mem_compositeClassifier_iff {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (mvec : Fin K → ℕ)
    (i : Fin (∑ k : Fin K, blockSizes k)) :
    i ∈ compositeClassifier blockSizes p mvec ↔
      ((Tuple.sortDesc (withinBlockPosterior blockSizes p (finSigmaFinEquiv.symm i).1)).symm
        (finSigmaFinEquiv.symm i).2 : ℕ) < mvec (finSigmaFinEquiv.symm i).1 := by
  simp only [compositeClassifier, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨k, t, hlt, hi⟩
    have hsym : (⟨k, Tuple.sortDesc (withinBlockPosterior blockSizes p k) t⟩ :
        (l : Fin K) × Fin (blockSizes l)) = finSigmaFinEquiv.symm i := by
      rw [← hi, Equiv.symm_apply_apply]
    obtain ⟨hk, hj⟩ := Sigma.ext_iff.mp hsym
    subst hk
    have hjt : Tuple.sortDesc (withinBlockPosterior blockSizes p (finSigmaFinEquiv.symm i).1) t =
        (finSigmaFinEquiv.symm i).2 := eq_of_heq hj
    rwa [← hjt, Equiv.symm_apply_apply]
  · intro hlt
    refine ⟨(finSigmaFinEquiv.symm i).1,
      (Tuple.sortDesc (withinBlockPosterior blockSizes p (finSigmaFinEquiv.symm i).1)).symm
        (finSigmaFinEquiv.symm i).2, hlt, ?_⟩
    simp

lemma blockSlice_compositeClassifier {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (mvec : Fin K → ℕ) (k : Fin K) :
    blockSlice (adjacentBlockOf blockSizes) (compositeClassifier blockSizes p mvec) k =
      (Finset.univ.filter (fun t : Fin (blockSizes k) ↦ (t : ℕ) < mvec k)).image
        (fun t ↦ finSigmaFinEquiv ⟨k, Tuple.sortDesc (withinBlockPosterior blockSizes p k) t⟩) := by
  ext i
  rw [mem_blockSlice_iff]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hi, hk⟩
    rw [mem_compositeClassifier_iff] at hi
    rw [adjacentBlockOf_apply] at hk
    subst hk
    refine ⟨(Tuple.sortDesc (withinBlockPosterior blockSizes p (finSigmaFinEquiv.symm i).1)).symm
      (finSigmaFinEquiv.symm i).2, hi, ?_⟩
    simp
  · rintro ⟨t, hlt, rfl⟩
    refine ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)⟩, by simp⟩

private lemma card_filter_lt_fin (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < m)).card = m := by
  have heq : Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < m) =
      (Finset.range m).attach.map
        ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hm⟩,
          fun a b hab ↦ Subtype.ext (Fin.val_eq_of_eq hab)⟩ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_range, Fin.ext_iff]
    exact ⟨fun ht ↦ ⟨t.1, ht, rfl⟩, fun ⟨x, hx, hxt⟩ ↦ hxt ▸ hx⟩
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

lemma card_blockSlice_compositeClassifier {K : ℕ} {blockSizes : Fin K → ℕ}
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) {mvec : Fin K → ℕ} (k : Fin K)
    (hm : mvec k ≤ blockSizes k) :
    (blockSlice (adjacentBlockOf blockSizes) (compositeClassifier blockSizes p mvec) k).card =
      mvec k := by
  rw [blockSlice_compositeClassifier, Finset.card_image_of_injective]
  · exact card_filter_lt_fin (blockSizes k) (mvec k) hm
  · intro a b hab
    have h1 := finSigmaFinEquiv.injective hab
    have h2 : Tuple.sortDesc (withinBlockPosterior blockSizes p k) a =
        Tuple.sortDesc (withinBlockPosterior blockSizes p k) b := by
      simpa using h1
    exact (Tuple.sortDesc _).injective h2

/-- A composite classifier with `∀ k, mvec k ≤ blockSizes k` has total cardinality
$m = \sum_{k=1}^K m_k$. -/
theorem card_compositeClassifier {K : ℕ} {blockSizes : Fin K → ℕ}
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) {mvec : Fin K → ℕ}
    (hm : ∀ k, mvec k ≤ blockSizes k) :
    (compositeClassifier blockSizes p mvec).card = ∑ k : Fin K, mvec k := by
  rw [card_eq_sum_card_blockSlice (adjacentBlockOf blockSizes)]
  exact Finset.sum_congr rfl fun k _ ↦ card_blockSlice_compositeClassifier p k (hm k)

@[simp]
lemma compositeClassifier_zero {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) :
    compositeClassifier blockSizes p 0 = ∅ := by
  ext i
  simp [mem_compositeClassifier_iff]

@[simp]
lemma compositeClassifier_blockSizes {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) :
    compositeClassifier blockSizes p blockSizes = Finset.univ := by
  ext i
  simp [mem_compositeClassifier_iff]

lemma sum_blockSlice_compositeClassifier {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (mvec : Fin K → ℕ) (k : Fin K) :
    ∑ i ∈ blockSlice (adjacentBlockOf blockSizes) (compositeClassifier blockSizes p mvec) k, p i =
      blockTopKSum blockSizes p k (mvec k) := by
  rw [blockSlice_compositeClassifier, Finset.sum_image]
  · simp [blockTopKSum_apply, blockOrderedDesc_apply, orderedDesc_apply,
      withinBlockPosterior_apply]
  · intro a _ b _ hab
    have h1 := finSigmaFinEquiv.injective hab
    have h2 : Tuple.sortDesc (withinBlockPosterior blockSizes p k) a =
        Tuple.sortDesc (withinBlockPosterior blockSizes p k) b := by
      simpa using h1
    exact (Tuple.sortDesc _).injective h2

end BlockInvariantAndComposite

/-! ### Proposition 2: Bayes optimality for block-penalized reward functions -/

section BlockPenalizedOptimality

private lemma sum_le_sum_filter_lt_orderedDesc {n : ℕ} (q : Fin n → ℝ) (s : Finset (Fin n)) :
    ∑ j ∈ s, q j ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < s.card), orderedDesc q t := by
  set σ := Tuple.sortDesc q
  set s' := s.image σ.symm with hs'
  set A := Finset.univ.filter (fun t : Fin n ↦ (t : ℕ) < s.card) with hA
  have hs'_card : s'.card = s.card := Finset.card_image_of_injective s σ.symm.injective
  have hA_card : A.card = s.card :=
    card_filter_lt_fin n s.card (by simpa using Finset.card_le_univ s)
  have hsum_s : ∑ j ∈ s, q j = ∑ t ∈ s', orderedDesc q t := by
    rw [hs', Finset.sum_image (fun a _ b _ hab ↦ σ.symm.injective hab)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [orderedDesc_apply, σ]
  rw [hsum_s]
  have hs'_split : ∑ t ∈ s' ∩ A, orderedDesc q t + ∑ t ∈ s' \ A, orderedDesc q t =
      ∑ t ∈ s', orderedDesc q t := by
    have h1 := Finset.sum_filter_add_sum_filter_not s' (· ∈ A) (orderedDesc q)
    have hnot : s'.filter (· ∉ A) = s' \ A := by ext; simp [Finset.mem_sdiff]
    simpa [Finset.filter_mem_eq_inter, hnot] using h1
  have hA_split : ∑ t ∈ A ∩ s', orderedDesc q t + ∑ t ∈ A \ s', orderedDesc q t =
      ∑ t ∈ A, orderedDesc q t := by
    have h1 := Finset.sum_filter_add_sum_filter_not A (· ∈ s') (orderedDesc q)
    have hnot : A.filter (· ∉ s') = A \ s' := by ext; simp [Finset.mem_sdiff]
    simpa [Finset.filter_mem_eq_inter, hnot] using h1
  have hcard_diff : (A \ s').card = (s' \ A).card := by
    have h1 := Finset.card_inter_add_card_sdiff s' A
    have h2 := Finset.card_inter_add_card_sdiff A s'
    rw [Finset.inter_comm s' A] at h1
    omega
  have hdiff_le : ∑ v ∈ s' \ A, orderedDesc q v ≤ ∑ u ∈ A \ s', orderedDesc q u := by
    by_cases hzero : (A \ s').card = 0
    · have hA0 : A \ s' = ∅ := Finset.card_eq_zero.mp hzero
      have hs0 : s' \ A = ∅ := Finset.card_eq_zero.mp (hcard_diff.symm.trans hzero)
      simp [hA0, hs0]
    · have hpos : (0 : ℝ) < ((A \ s').card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
      refine le_of_mul_le_mul_left ?_ hpos
      calc ((A \ s').card : ℝ) * ∑ v ∈ s' \ A, orderedDesc q v
          = ∑ _u ∈ A \ s', ∑ v ∈ s' \ A, orderedDesc q v := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ A \ s', ∑ _v ∈ s' \ A, orderedDesc q u := by
              refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ ?_
              have huA : (u : ℕ) < s.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
              have hvA : ¬ ((v : ℕ) < s.card) := by
                intro hlt
                exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
              have huv : u ≤ v := Fin.le_iff_val_le_val.mpr (by omega)
              exact antitone_orderedDesc q huv
        _ = ((s' \ A).card : ℝ) * ∑ u ∈ A \ s', orderedDesc q u := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((A \ s').card : ℝ) * ∑ u ∈ A \ s', orderedDesc q u := by rw [hcard_diff]
  rw [Finset.inter_comm] at hA_split
  linarith

/-- Objective function maximized by the composite count vector $\mathbf{m}$ in block-penalized
classification:
$\sum_{k=1}^K \left[v_k(m_k; z) - P_k g_k\left(m_k, \sum_l m_l - m_k\right)\right]$. -/
noncomputable def blockObjective {K : ℕ} (blockSizes : Fin K → ℕ) (g : Fin K → ℕ → ℕ → ℝ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (mvec : Fin K → ℕ) : ℝ :=
  ∑ k : Fin K, (blockTopKSum blockSizes p k (mvec k) -
    blockProb blockSizes p k * g k (mvec k) ((∑ l : Fin K, mvec l) - mvec k))

lemma blockObjective_def {K : ℕ} (blockSizes : Fin K → ℕ) (g : Fin K → ℕ → ℕ → ℝ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) :
    blockObjective blockSizes g p = fun mvec ↦ ∑ k : Fin K, (blockTopKSum blockSizes p k (mvec k) -
      blockProb blockSizes p k * g k (mvec k) ((∑ l : Fin K, mvec l) - mvec k)) := rfl

@[simp, grind =]
lemma blockObjective_apply {K : ℕ} (blockSizes : Fin K → ℕ) (g : Fin K → ℕ → ℕ → ℝ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (mvec : Fin K → ℕ) :
    blockObjective blockSizes g p mvec = ∑ k : Fin K, (blockTopKSum blockSizes p k (mvec k) -
      blockProb blockSizes p k * g k (mvec k) ((∑ l : Fin K, mvec l) - mvec k)) := rfl

/-- Exact formula for the conditional value function of `blockPenalizedReward` on any subset `I`. -/
theorem condValue_blockPenalizedReward_eq {K : ℕ} (blockSizes : Fin K → ℕ)
    (g : Fin K → ℕ → ℕ → ℝ) (p : Fin (∑ k : Fin K, blockSizes k) → ℝ)
    (I : Finset (Fin (∑ k : Fin K, blockSizes k))) :
    condValue (blockPenalizedReward (adjacentBlockOf blockSizes) g) p I =
      (∑ k : Fin K, ∑ i ∈ blockSlice (adjacentBlockOf blockSizes) I k, p i) -
        ∑ k : Fin K, blockProb blockSizes p k *
          g k (blockSlice (adjacentBlockOf blockSizes) I k).card
            (I.card - (blockSlice (adjacentBlockOf blockSizes) I k).card) := by
  rw [condValue_apply]
  simp_rw [blockPenalizedReward_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · calc ∑ i : Fin (∑ k : Fin K, blockSizes k), (if i ∈ I then (1 : ℝ) else 0) * p i
        = ∑ i ∈ I, p i := by
            simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
            simp
      _ = ∑ k : Fin K, ∑ i ∈ blockSlice (adjacentBlockOf blockSizes) I k, p i :=
            (sum_blockSlice_eq (adjacentBlockOf blockSizes) I p).symm
  · rw [sum_comp_blockOf (adjacentBlockOf blockSizes)
      (fun k ↦ g k (blockSlice (adjacentBlockOf blockSizes) I k).card
        (I.card - (blockSlice (adjacentBlockOf blockSizes) I k).card)) p]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← blockProb_eq_sum_blockSet]

/-- For every subset $\mathcal{I}$, the conditional value function under `blockPenalizedReward` is
bounded above by `blockObjective` evaluated at the block-slice cardinalities
$(|\mathcal{I}_1|, \ldots, |\mathcal{I}_K|)$. -/
theorem condValue_blockPenalizedReward_le {K : ℕ} (blockSizes : Fin K → ℕ)
    (g : Fin K → ℕ → ℕ → ℝ) (p : Fin (∑ k : Fin K, blockSizes k) → ℝ)
    (I : Finset (Fin (∑ k : Fin K, blockSizes k))) :
    condValue (blockPenalizedReward (adjacentBlockOf blockSizes) g) p I ≤
      blockObjective blockSizes g p
        (fun k ↦ (blockSlice (adjacentBlockOf blockSizes) I k).card) := by
  rw [condValue_blockPenalizedReward_eq, blockObjective_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcard : (∑ l : Fin K, (blockSlice (adjacentBlockOf blockSizes) I l).card) = I.card :=
    (card_eq_sum_card_blockSlice (adjacentBlockOf blockSizes) I).symm
  rw [hcard]
  refine sub_le_sub_right ?_ _
  let s_k : Finset (Fin (blockSizes k)) :=
    Finset.univ.filter fun j ↦
      finSigmaFinEquiv ⟨k, j⟩ ∈ blockSlice (adjacentBlockOf blockSizes) I k
  have hs_map : s_k.image (fun j ↦ finSigmaFinEquiv ⟨k, j⟩) =
      blockSlice (adjacentBlockOf blockSizes) I k := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, s_k]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hi
      have hblk : (finSigmaFinEquiv.symm i).1 = k := (mem_blockSlice_iff _ _ _ _).mp hi |>.2
      have hpair : (⟨k, cast (by rw [hblk]) (finSigmaFinEquiv.symm i).2⟩ :
          (l : Fin K) × Fin (blockSizes l)) = finSigmaFinEquiv.symm i :=
        Sigma.ext hblk.symm (by simp)
      have heq : finSigmaFinEquiv ⟨k, cast (by rw [hblk]) (finSigmaFinEquiv.symm i).2⟩ = i := by
        rw [hpair, Equiv.apply_symm_apply]
      exact ⟨cast (by rw [hblk]) (finSigmaFinEquiv.symm i).2, by rwa [heq], heq⟩
  have hs_inj : Function.Injective (fun j : Fin (blockSizes k) ↦ finSigmaFinEquiv ⟨k, j⟩) := by
    intro a b hab
    simpa using finSigmaFinEquiv.injective hab
  have hs_card : s_k.card = (blockSlice (adjacentBlockOf blockSizes) I k).card := by
    rw [← hs_map, Finset.card_image_of_injective s_k hs_inj]
  have hs_sum : ∑ i ∈ blockSlice (adjacentBlockOf blockSizes) I k, p i =
      ∑ j ∈ s_k, withinBlockPosterior blockSizes p k j := by
    rw [← hs_map, Finset.sum_image (fun a _ b _ hab ↦ hs_inj hab)]
    rfl
  rw [hs_sum, ← hs_card]
  exact sum_le_sum_filter_lt_orderedDesc (withinBlockPosterior blockSizes p k) s_k

/-- On a composite classifier `compositeClassifier blockSizes p mvec` with
`∀ k, mvec k ≤ blockSizes k`, the conditional value function equals `blockObjective`. -/
theorem condValue_blockPenalizedReward_compositeClassifier {K : ℕ} {blockSizes : Fin K → ℕ}
    (g : Fin K → ℕ → ℕ → ℝ) (p : Fin (∑ k : Fin K, blockSizes k) → ℝ)
    {mvec : Fin K → ℕ} (hm : ∀ k, mvec k ≤ blockSizes k) :
    condValue (blockPenalizedReward (adjacentBlockOf blockSizes) g) p
        (compositeClassifier blockSizes p mvec) =
      blockObjective blockSizes g p mvec := by
  rw [condValue_blockPenalizedReward_eq, blockObjective_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_blockSlice_compositeClassifier, card_blockSlice_compositeClassifier p k (hm k),
    card_compositeClassifier p hm]

/-- Pointwise Bayes optimality of a maximizing composite classifier under a block-penalized reward
function. -/
theorem isBayesOptimalAt_blockPenalizedReward_compositeClassifier {K : ℕ}
    {blockSizes : Fin K → ℕ} (g : Fin K → ℕ → ℕ → ℝ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) {mStar : Fin K → ℕ}
    (hmStar_le : ∀ k, mStar k ≤ blockSizes k)
    (hmStar_max : ∀ mvec : Fin K → ℕ, (∀ k, mvec k ≤ blockSizes k) →
      blockObjective blockSizes g p mvec ≤ blockObjective blockSizes g p mStar) :
    IsBayesOptimalAt (blockPenalizedReward (adjacentBlockOf blockSizes) g) p
      (compositeClassifier blockSizes p mStar) := by
  intro I
  calc condValue (blockPenalizedReward (adjacentBlockOf blockSizes) g) p I
      ≤ blockObjective blockSizes g p
          (fun k ↦ (blockSlice (adjacentBlockOf blockSizes) I k).card) :=
        condValue_blockPenalizedReward_le blockSizes g p I
    _ ≤ blockObjective blockSizes g p mStar :=
        hmStar_max _ fun k ↦ card_blockSlice_adjacentBlockOf_le blockSizes I k
    _ = condValue (blockPenalizedReward (adjacentBlockOf blockSizes) g) p
          (compositeClassifier blockSizes p mStar) :=
        (condValue_blockPenalizedReward_compositeClassifier g p hmStar_le).symm

/-- Existence of a Bayes-optimal composite classifier for any block-penalized reward function. -/
theorem exists_isBayesOptimalAt_blockPenalizedReward_compositeClassifier {K : ℕ}
    (blockSizes : Fin K → ℕ) (g : Fin K → ℕ → ℕ → ℝ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) :
    ∃ mStar : Fin K → ℕ, (∀ k, mStar k ≤ blockSizes k) ∧
      IsBayesOptimalAt (blockPenalizedReward (adjacentBlockOf blockSizes) g) p
        (compositeClassifier blockSizes p mStar) := by
  let S : Finset (∀ k : Fin K, ℕ) :=
    Fintype.piFinset fun k ↦ Finset.range (blockSizes k + 1)
  have hS_nonempty : S.Nonempty := by
    refine ⟨0, Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨mStar, hmStar_mem, hmStar_max⟩ :=
    Finset.exists_max_image S (blockObjective blockSizes g p) hS_nonempty
  have hmStar_le : ∀ k, mStar k ≤ blockSizes k := fun k ↦
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hmStar_mem k))
  refine ⟨mStar, hmStar_le,
    isBayesOptimalAt_blockPenalizedReward_compositeClassifier g p hmStar_le fun mvec hmvec ↦ ?_⟩
  exact hmStar_max mvec (Fintype.mem_piFinset.mpr fun k ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hmvec k)))

/-- Global Bayes optimality of a composite classifier maximizing `blockObjective` pointwise at every
observation `z`. -/
theorem expectedReward_le_blockPenalizedReward_compositeClassifier {K : ℕ}
    {blockSizes : Fin K → ℕ} {Z : Type*} [MeasurableSpace Z] (g : Fin K → ℕ → ℕ → ℝ)
    {π : Fin (∑ k : Fin K, blockSizes k) → ℝ}
    {f : Fin (∑ k : Fin K, blockSizes k) → Z → ℝ}
    (Ihat : Z → Finset (Fin (∑ k : Fin K, blockSizes k)))
    (mStar : Z → Fin K → ℕ) (ν : Measure Z)
    (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i z, 0 ≤ f i z)
    (hmStar_le : ∀ z k, mStar z k ≤ blockSizes k)
    (hmStar_max : ∀ z (mvec : Fin K → ℕ), (∀ k, mvec k ≤ blockSizes k) →
      blockObjective blockSizes g (fun i ↦ ProbabilityTheory.bayesPosterior π f i z) mvec ≤
        blockObjective blockSizes g (fun i ↦ ProbabilityTheory.bayesPosterior π f i z) (mStar z))
    (hint_hat : ∀ i, Integrable
      (fun z ↦ blockPenalizedReward (adjacentBlockOf blockSizes) g (Ihat z) i * f i z) ν)
    (hint_star : ∀ i, Integrable
      (fun z ↦ blockPenalizedReward (adjacentBlockOf blockSizes) g
        (compositeClassifier blockSizes
          (fun j ↦ ProbabilityTheory.bayesPosterior π f j z) (mStar z)) i * f i z) ν) :
    expectedReward (blockPenalizedReward (adjacentBlockOf blockSizes) g) π f Ihat ν ≤
      expectedReward (blockPenalizedReward (adjacentBlockOf blockSizes) g) π f
        (fun z ↦ compositeClassifier blockSizes
          (fun j ↦ ProbabilityTheory.bayesPosterior π f j z) (mStar z)) ν :=
  expectedReward_le_of_isBayesOptimalAt (blockPenalizedReward (adjacentBlockOf blockSizes) g)
    Ihat _ ν hπ hf
    (fun z ↦ isBayesOptimalAt_blockPenalizedReward_compositeClassifier g
      (fun i ↦ ProbabilityTheory.bayesPosterior π f i z) (hmStar_le z) (hmStar_max z))
    hint_hat hint_star

end BlockPenalizedOptimality

/-! ### Example 4: Composite proportion-based reward functions -/

section CompositeProportion

/-- Composite proportion-based reward function
$R(\mathcal{I}, i) = 1(i \in \mathcal{I}) - a \max(|\mathcal{I}_{k(i)}| - 1, 0) -
b(|\mathcal{I}| - |\mathcal{I}_{k(i)}|)$. -/
def compositePropReward {K : ℕ} {κ : Type*} [DecidableEq κ] (blockOf : κ → Fin K) (a b : ℝ)
    (I : Finset κ) (i : κ) : ℝ :=
  (if i ∈ I then 1 else 0) -
    (a * max (((blockSlice blockOf I (blockOf i)).card : ℝ) - 1) 0 +
      b * ((I.card : ℝ) - ((blockSlice blockOf I (blockOf i)).card : ℝ)))

lemma compositePropReward_def {K : ℕ} {κ : Type*} [DecidableEq κ] (blockOf : κ → Fin K)
    (a b : ℝ) (I : Finset κ) :
    compositePropReward blockOf a b I = fun i ↦ (if i ∈ I then 1 else 0) -
      (a * max (((blockSlice blockOf I (blockOf i)).card : ℝ) - 1) 0 +
        b * ((I.card : ℝ) - ((blockSlice blockOf I (blockOf i)).card : ℝ))) := rfl

@[simp, grind =]
lemma compositePropReward_apply {K : ℕ} {κ : Type*} [DecidableEq κ] (blockOf : κ → Fin K)
    (a b : ℝ) (I : Finset κ) (i : κ) :
    compositePropReward blockOf a b I i = (if i ∈ I then 1 else 0) -
      (a * max (((blockSlice blockOf I (blockOf i)).card : ℝ) - 1) 0 +
        b * ((I.card : ℝ) - ((blockSlice blockOf I (blockOf i)).card : ℝ))) := rfl

lemma compositePropReward_eq_blockPenalizedReward {K : ℕ} {κ : Type*} [DecidableEq κ]
    (blockOf : κ → Fin K) (a b : ℝ) :
    compositePropReward blockOf a b =
      blockPenalizedReward blockOf (fun _ m₁ m₂ ↦ a * max ((m₁ : ℝ) - 1) 0 + b * (m₂ : ℝ)) := by
  ext I i
  simp only [compositePropReward_apply, blockPenalizedReward_apply]
  rw [Nat.cast_sub (card_blockSlice_le blockOf I (blockOf i))]

/-- Every composite proportion-based reward function is block invariant. -/
theorem isBlockInvariantReward_compositePropReward {K : ℕ} {κ : Type*} [DecidableEq κ]
    (blockOf : κ → Fin K) (a b : ℝ) :
    IsBlockInvariantReward blockOf (compositePropReward blockOf a b) := by
  rw [compositePropReward_eq_blockPenalizedReward]
  exact isBlockInvariantReward_blockPenalizedReward blockOf _

/-- Equal-cost specialization ($a = b = c$): all categories in $\mathcal{I}$ incur cost $c$
unless $\mathcal{I}$ contains at least one category from the true block $k(i)$. -/
theorem compositePropReward_eq_same_cost {K : ℕ} {κ : Type*} [DecidableEq κ]
    (blockOf : κ → Fin K) (c : ℝ) (I : Finset κ) (i : κ) :
    compositePropReward blockOf c c I i =
      (if i ∈ I then 1 else 0) -
        c * ((I.card : ℝ) - if 0 < (blockSlice blockOf I (blockOf i)).card then 1 else 0) := by
  rw [compositePropReward_apply]
  rcases Nat.eq_zero_or_pos (blockSlice blockOf I (blockOf i)).card with h0 | hpos
  · simp [h0]
  · have h1 : (1 : ℝ) ≤ ((blockSlice blockOf I (blockOf i)).card : ℝ) := by exact_mod_cast hpos
    rw [max_eq_left (sub_nonneg.mpr h1)]
    split_ifs <;> ring

/-- Separable $k$-th block objective term
$v_k(m_k; z) - \left(P_k a \max(m_k - 1, 0) + (1 - P_k) b m_k\right)$. -/
noncomputable def compositePropTerm {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (a b : ℝ) (k : Fin K) (m_k : ℕ) : ℝ :=
  blockTopKSum blockSizes p k m_k -
    (blockProb blockSizes p k * a * max ((m_k : ℝ) - 1) 0 +
      (1 - blockProb blockSizes p k) * b * (m_k : ℝ))

lemma compositePropTerm_def {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (a b : ℝ) (k : Fin K) :
    compositePropTerm blockSizes p a b k = fun m_k ↦ blockTopKSum blockSizes p k m_k -
      (blockProb blockSizes p k * a * max ((m_k : ℝ) - 1) 0 +
        (1 - blockProb blockSizes p k) * b * (m_k : ℝ)) := rfl

@[simp, grind =]
lemma compositePropTerm_apply {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (a b : ℝ) (k : Fin K) (m_k : ℕ) :
    compositePropTerm blockSizes p a b k m_k = blockTopKSum blockSizes p k m_k -
      (blockProb blockSizes p k * a * max ((m_k : ℝ) - 1) 0 +
        (1 - blockProb blockSizes p k) * b * (m_k : ℝ)) := rfl

lemma blockObjective_compositeProp_eq_sum_term {K : ℕ} {blockSizes : Fin K → ℕ}
    {p : Fin (∑ k : Fin K, blockSizes k) → ℝ}
    (hsum : ∑ i : Fin (∑ k : Fin K, blockSizes k), p i = 1) (a b : ℝ) (mvec : Fin K → ℕ) :
    blockObjective blockSizes (fun _ m₁ m₂ ↦ a * max ((m₁ : ℝ) - 1) 0 + b * (m₂ : ℝ)) p mvec =
      ∑ k : Fin K, compositePropTerm blockSizes p a b k (mvec k) := by
  have hPsum : ∑ k : Fin K, blockProb blockSizes p k = 1 := by rw [sum_blockProb_eq_sum, hsum]
  have hcast : ∀ k : Fin K, (((∑ l : Fin K, mvec l) - mvec k : ℕ) : ℝ) =
      (∑ l : Fin K, (mvec l : ℝ)) - (mvec k : ℝ) := fun k ↦ by
    rw [Nat.cast_sub (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)),
      Nat.cast_sum]
  have hcross : ∑ k : Fin K, blockProb blockSizes p k *
      (b * ((∑ l : Fin K, (mvec l : ℝ)) - (mvec k : ℝ))) =
      ∑ k : Fin K, (1 - blockProb blockSizes p k) * b * (mvec k : ℝ) := by
    have hsplit : ∀ k : Fin K, blockProb blockSizes p k *
        (b * ((∑ l : Fin K, (mvec l : ℝ)) - (mvec k : ℝ))) =
        blockProb blockSizes p k * (b * ∑ l : Fin K, (mvec l : ℝ)) -
          blockProb blockSizes p k * b * (mvec k : ℝ) := fun k ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, hPsum, one_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [blockObjective_apply]
  have hterm : ∀ k : Fin K, blockTopKSum blockSizes p k (mvec k) - blockProb blockSizes p k *
      (a * max ((mvec k : ℝ) - 1) 0 + b * (((∑ l : Fin K, mvec l) - mvec k : ℕ) : ℝ)) =
      (blockTopKSum blockSizes p k (mvec k) - blockProb blockSizes p k * a *
        max ((mvec k : ℝ) - 1) 0) -
        blockProb blockSizes p k * (b * ((∑ l : Fin K, (mvec l : ℝ)) - (mvec k : ℝ))) := fun k ↦ by
    rw [hcast k]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, hcross, ← Finset.sum_sub_distrib,
    compositePropTerm_apply]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem condValue_compositePropReward_compositeClassifier_eq_sum_term {K : ℕ}
    {blockSizes : Fin K → ℕ} {p : Fin (∑ k : Fin K, blockSizes k) → ℝ}
    (hsum : ∑ i : Fin (∑ k : Fin K, blockSizes k), p i = 1) (a b : ℝ) {mvec : Fin K → ℕ}
    (hm : ∀ k, mvec k ≤ blockSizes k) :
    condValue (compositePropReward (adjacentBlockOf blockSizes) a b) p
        (compositeClassifier blockSizes p mvec) =
      ∑ k : Fin K, compositePropTerm blockSizes p a b k (mvec k) := by
  rw [compositePropReward_eq_blockPenalizedReward,
    condValue_blockPenalizedReward_compositeClassifier _ p hm,
    blockObjective_compositeProp_eq_sum_term hsum]

/-- Optimal within-block category count $m_k(z) = \max(m_k^\prime(z), m_k^{\prime\prime}(z))$ for
the composite proportion-based reward function, combining the leading-category threshold
$1(p_{(k N_k)} \ge (1 - P_k) b)$ and higher-index threshold
$\max\{2 \le m_k \le N_k;\; p_{(k, N_k + 1 - m_k)} \ge P_k a + (1 - P_k) b\}$. -/
noncomputable def compositePropOptCount {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (a b : ℝ) (k : Fin K) : ℕ :=
  max
    (if hk : 0 < blockSizes k then
      if (1 - blockProb blockSizes p k) * b ≤ blockOrderedDesc blockSizes p k ⟨0, hk⟩ then
        1 else 0
    else 0)
    (((Finset.univ : Finset (Fin (blockSizes k))).filter fun t : Fin (blockSizes k) ↦
      1 ≤ (t : ℕ) ∧
        blockProb blockSizes p k * a + (1 - blockProb blockSizes p k) * b ≤
          blockOrderedDesc blockSizes p k t).sup fun t ↦ (t : ℕ) + 1)

lemma compositePropOptCount_def {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (a b : ℝ) :
    compositePropOptCount blockSizes p a b = fun k ↦ max
      (if hk : 0 < blockSizes k then
        if (1 - blockProb blockSizes p k) * b ≤ blockOrderedDesc blockSizes p k ⟨0, hk⟩ then
          1 else 0
      else 0)
      (((Finset.univ : Finset (Fin (blockSizes k))).filter fun t : Fin (blockSizes k) ↦
        1 ≤ (t : ℕ) ∧
          blockProb blockSizes p k * a + (1 - blockProb blockSizes p k) * b ≤
            blockOrderedDesc blockSizes p k t).sup fun t ↦ (t : ℕ) + 1) := rfl

@[simp, grind =]
lemma compositePropOptCount_apply {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (a b : ℝ) (k : Fin K) :
    compositePropOptCount blockSizes p a b k = max
      (if hk : 0 < blockSizes k then
        if (1 - blockProb blockSizes p k) * b ≤ blockOrderedDesc blockSizes p k ⟨0, hk⟩ then
          1 else 0
      else 0)
      (((Finset.univ : Finset (Fin (blockSizes k))).filter fun t : Fin (blockSizes k) ↦
        1 ≤ (t : ℕ) ∧
          blockProb blockSizes p k * a + (1 - blockProb blockSizes p k) * b ≤
            blockOrderedDesc blockSizes p k t).sup fun t ↦ (t : ℕ) + 1) := rfl

lemma compositePropOptCount_le {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (a b : ℝ) (k : Fin K) :
    compositePropOptCount blockSizes p a b k ≤ blockSizes k := by
  rw [compositePropOptCount_apply, max_le_iff]
  refine ⟨?_, Finset.sup_le fun t _ ↦ t.2⟩
  split_ifs with hk
  · exact hk
  · exact Nat.zero_le _
  · exact Nat.zero_le _

private lemma sub_le_of_step_nonneg {T : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → 0 ≤ T (j + 1) - T j) :
    T a ≤ T b := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; exact le_rfl
  | succ b ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have ha : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hTb : T a ≤ T b := ih ha fun j hj1 hj2 ↦ h j hj1 (Nat.lt_succ_of_lt hj2)
      have hstep : 0 ≤ T (b + 1) - T b := h b ha (Nat.lt_succ_self b)
      linarith

private lemma concave_diff_argmax {n : ℕ} {T : ℕ → ℝ} {d : Fin n → ℝ}
    (hdiff : ∀ t : Fin n, T (t.1 + 1) - T t.1 = d t)
    (hanti : ∀ t s : Fin n, t ≤ s → d s ≤ d t) :
    ∀ m ≤ n, T m ≤ T (((Finset.univ : Finset (Fin n)).filter fun t : Fin n ↦ 0 ≤ d t).sup
      fun t ↦ t.1 + 1) := by
  set S := (Finset.univ : Finset (Fin n)).filter fun t : Fin n ↦ 0 ≤ d t
  set mStar := S.sup fun t : Fin n ↦ t.1 + 1
  intro m hm
  rcases le_total m mStar with hle | hge
  · rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hmStar_pos : 0 < mStar := Nat.zero_lt_of_lt hlt
      have hS_ne : S.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        simp [mStar, h] at hmStar_pos
      obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := Finset.exists_mem_eq_sup S hS_ne fun t ↦ t.1 + 1
      have ht₀_nonneg : 0 ≤ d t₀ := (Finset.mem_filter.mp ht₀_mem).2
      refine sub_le_of_step_nonneg hle fun j _ hj_lt ↦ ?_
      have hj_le : j ≤ t₀.1 := by have : mStar = t₀.1 + 1 := ht₀_eq; omega
      have hj_lt_n : j < n := lt_of_le_of_lt hj_le t₀.2
      rw [hdiff ⟨j, hj_lt_n⟩]
      exact ht₀_nonneg.trans (hanti ⟨j, hj_lt_n⟩ t₀ (Fin.mk_le_mk.mpr hj_le))
  · have hneg : ∀ j, mStar ≤ j → j < m → 0 ≤ (-T) (j + 1) - (-T) j := by
      intro j hj1 hj2
      have hj_lt_n : j < n := lt_of_lt_of_le hj2 hm
      have hj_not : (⟨j, hj_lt_n⟩ : Fin n) ∉ S := fun hmem ↦ by
        have hsup : j + 1 ≤ mStar := Finset.le_sup (f := fun t : Fin n ↦ t.1 + 1) hmem
        omega
      have hj_neg : d ⟨j, hj_lt_n⟩ < 0 := by
        by_contra h0; push Not at h0
        exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      have hstep := hdiff ⟨j, hj_lt_n⟩
      simp only [Pi.neg_apply]
      linarith
    have hneg_le := sub_le_of_step_nonneg hge hneg
    simp only [Pi.neg_apply] at hneg_le
    linarith

private lemma compositePropTerm_succ_sub {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (a b : ℝ) (k : Fin K)
    (t : Fin (blockSizes k)) :
    compositePropTerm blockSizes p a b k (t.1 + 1) - compositePropTerm blockSizes p a b k t.1 =
      if t.1 = 0 then
        blockOrderedDesc blockSizes p k t - (1 - blockProb blockSizes p k) * b
      else
        blockOrderedDesc blockSizes p k t -
          (blockProb blockSizes p k * a + (1 - blockProb blockSizes p k) * b) := by
  simp only [compositePropTerm_apply]
  have htop : blockTopKSum blockSizes p k (t.1 + 1) - blockTopKSum blockSizes p k t.1 =
      blockOrderedDesc blockSizes p k t := by
    simpa using blockTopKSum_succ_sub blockSizes p k t.2
  rcases Nat.eq_zero_or_pos t.1 with ht0 | ht_pos
  · rw [ht0] at htop ⊢
    simp only [↓reduceIte, Nat.cast_zero, zero_sub, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
      Nat.cast_one, sub_self, max_self, mul_zero, add_zero, zero_add] at htop ⊢
    linarith
  · have ht_ne : t.1 ≠ 0 := ht_pos.ne'
    have ht1 : (1 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast ht_pos
    have ht2 : (0 : ℝ) ≤ ((t.1 + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    rw [ite_eq_right ht_ne, max_eq_left (sub_nonneg.mpr ht1), max_eq_left ht2]
    push_cast
    linarith

private lemma compositePropOptCount_eq_sup {K : ℕ} (blockSizes : Fin K → ℕ)
    (p : Fin (∑ k : Fin K, blockSizes k) → ℝ) (a b : ℝ) (k : Fin K) :
    compositePropOptCount blockSizes p a b k =
      ((Finset.univ : Finset (Fin (blockSizes k))).filter fun t : Fin (blockSizes k) ↦
        0 ≤ if t.1 = 0 then
          blockOrderedDesc blockSizes p k t - (1 - blockProb blockSizes p k) * b
        else
          blockOrderedDesc blockSizes p k t -
            (blockProb blockSizes p k * a + (1 - blockProb blockSizes p k) * b)).sup
        fun t ↦ t.1 + 1 := by
  let d : Fin (blockSizes k) → ℝ := fun t ↦ if t.1 = 0 then
    blockOrderedDesc blockSizes p k t - (1 - blockProb blockSizes p k) * b
    else blockOrderedDesc blockSizes p k t -
      (blockProb blockSizes p k * a + (1 - blockProb blockSizes p k) * b)
  let S := (Finset.univ : Finset (Fin (blockSizes k))).filter fun t : Fin (blockSizes k) ↦ 0 ≤ d t
  let S0 := S.filter fun t : Fin (blockSizes k) ↦ t.1 = 0
  let S1 := S.filter fun t : Fin (blockSizes k) ↦ 1 ≤ t.1
  have hS_union : S = S0 ∪ S1 := by
    ext t; simp only [Finset.mem_union, Finset.mem_filter, S0, S1]
    constructor
    · intro ht
      rcases Nat.eq_zero_or_pos t.1 with h | h <;> [exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, h⟩]
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hS0_sup : S0.sup (fun t : Fin (blockSizes k) ↦ t.1 + 1) =
      (if hk : 0 < blockSizes k then
        if (1 - blockProb blockSizes p k) * b ≤ blockOrderedDesc blockSizes p k ⟨0, hk⟩ then
          1 else 0 else 0) := by
    split_ifs with hk hcond
    · have hS0_eq : S0 = {⟨0, hk⟩} := by
        ext t
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
        obtain rfl : t = ⟨0, hk⟩ := Fin.ext h
        simpa [d] using sub_nonneg.mpr hcond
      rw [hS0_eq, Finset.sup_singleton]
    · have hS0_eq : S0 = ∅ := by
        ext t; simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro hd ht0; obtain rfl : t = ⟨0, hk⟩ := Fin.ext ht0
        simp only [d, ↓reduceIte, sub_nonneg] at hd; exact hcond hd
      rw [hS0_eq, Finset.sup_empty, Nat.bot_eq_zero]
    · have hS0_eq : S0 = ∅ := Finset.eq_empty_of_forall_notMem fun t _ ↦ by
        have := t.2; omega
      rw [hS0_eq, Finset.sup_empty, Nat.bot_eq_zero]
  have hS1_eq : S1 = (Finset.univ : Finset (Fin (blockSizes k))).filter fun t : Fin (blockSizes k) ↦
      1 ≤ t.1 ∧ blockProb blockSizes p k * a + (1 - blockProb blockSizes p k) * b ≤
        blockOrderedDesc blockSizes p k t := by
    ext t; simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, d]
    refine ⟨fun ⟨hd, ht1⟩ ↦ ⟨ht1, ?_⟩, fun ⟨ht1, hle⟩ ↦ ⟨?_, ht1⟩⟩
    · rw [ite_eq_right (by omega : t.1 ≠ 0), sub_nonneg] at hd; exact hd
    · rw [ite_eq_right (by omega : t.1 ≠ 0), sub_nonneg]; exact hle
  rw [compositePropOptCount_apply, ← hS0_sup, ← hS1_eq, ← Finset.sup_union, ← hS_union]

/-- Coordinatewise maximality: for nonnegative posterior weights `p` and cost `0 ≤ a`,
`compositePropOptCount` maximizes `compositePropTerm` at each block `k`. -/
theorem compositePropTerm_le_compositePropOptCount {K : ℕ} {blockSizes : Fin K → ℕ}
    {p : Fin (∑ k : Fin K, blockSizes k) → ℝ} (hp : ∀ i, 0 ≤ p i) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) (k : Fin K) {m_k : ℕ} (hm : m_k ≤ blockSizes k) :
    compositePropTerm blockSizes p a b k m_k ≤
      compositePropTerm blockSizes p a b k (compositePropOptCount blockSizes p a b k) := by
  let d : Fin (blockSizes k) → ℝ := fun t ↦ if t.1 = 0 then
    blockOrderedDesc blockSizes p k t - (1 - blockProb blockSizes p k) * b
    else blockOrderedDesc blockSizes p k t -
      (blockProb blockSizes p k * a + (1 - blockProb blockSizes p k) * b)
  have hanti : ∀ t s : Fin (blockSizes k), t ≤ s → d s ≤ d t := by
    intro t s hts
    have hdesc := antitone_blockOrderedDesc blockSizes p k hts
    dsimp only [d]
    split_ifs with hs0 ht0
    · linarith
    · have : t.1 = 0 := by have := Fin.le_iff_val_le_val.mp hts; omega
      exact absurd this ht0
    · have hPa : 0 ≤ blockProb blockSizes p k * a := mul_nonneg (blockProb_nonneg hp k) ha
      linarith
    · linarith
  rw [compositePropOptCount_eq_sup]
  exact concave_diff_argmax (compositePropTerm_succ_sub blockSizes p a b k) hanti m_k hm

/-- Pointwise Bayes optimality: for nonnegative posterior weights `p` summing to `1` and `0 ≤ a`,
the composite classifier with block counts `compositePropOptCount` is Bayes optimal under
`compositePropReward`. -/
theorem isBayesOptimalAt_compositePropReward_compositeClassifier {K : ℕ}
    {blockSizes : Fin K → ℕ} {p : Fin (∑ k : Fin K, blockSizes k) → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IsBayesOptimalAt (compositePropReward (adjacentBlockOf blockSizes) a b) p
      (compositeClassifier blockSizes p (compositePropOptCount blockSizes p a b)) := by
  rw [compositePropReward_eq_blockPenalizedReward]
  refine isBayesOptimalAt_blockPenalizedReward_compositeClassifier _ p
    (compositePropOptCount_le blockSizes p a b) fun mvec hmvec ↦ ?_
  rw [blockObjective_compositeProp_eq_sum_term hsum, blockObjective_compositeProp_eq_sum_term hsum]
  exact Finset.sum_le_sum fun k _ ↦ compositePropTerm_le_compositePropOptCount hp ha b k (hmvec k)

/-- Global Bayes optimality of the composite proportion-based thresholding classifier over all
integrable set-valued classifiers. -/
theorem expectedReward_le_compositePropReward_compositeClassifier {K : ℕ}
    {blockSizes : Fin K → ℕ} {Z : Type*} [MeasurableSpace Z]
    {π : Fin (∑ k : Fin K, blockSizes k) → ℝ}
    {f : Fin (∑ k : Fin K, blockSizes k) → Z → ℝ}
    (Ihat : Z → Finset (Fin (∑ k : Fin K, blockSizes k))) (ν : Measure Z)
    (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i z, 0 ≤ f i z) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (hint_hat : ∀ i,
      Integrable (fun z ↦ compositePropReward (adjacentBlockOf blockSizes) a b (Ihat z) i * f i z)
        ν)
    (hint_star : ∀ i, Integrable (fun z ↦ compositePropReward (adjacentBlockOf blockSizes) a b
      (compositeClassifier blockSizes (fun j ↦ ProbabilityTheory.bayesPosterior π f j z)
        (compositePropOptCount blockSizes (fun j ↦ ProbabilityTheory.bayesPosterior π f j z) a b))
      i * f i z) ν) :
    expectedReward (compositePropReward (adjacentBlockOf blockSizes) a b) π f Ihat ν ≤
      expectedReward (compositePropReward (adjacentBlockOf blockSizes) a b) π f
        (fun z ↦ compositeClassifier blockSizes
          (fun j ↦ ProbabilityTheory.bayesPosterior π f j z)
          (compositePropOptCount blockSizes
            (fun j ↦ ProbabilityTheory.bayesPosterior π f j z) a b)) ν := by
  refine expectedReward_le_of_isBayesOptimalAt
    (compositePropReward (adjacentBlockOf blockSizes) a b) Ihat _ ν hπ hf (fun z ↦ ?_)
    hint_hat hint_star
  by_cases hmarg : ProbabilityTheory.bayesMarginalDensity π f z = 0
  · have hzero : (fun j ↦ ProbabilityTheory.bayesPosterior π f j z) = fun _ ↦ 0 := by
      ext j; rw [ProbabilityTheory.bayesPosterior_apply, hmarg, div_zero]
    rw [hzero]
    intro I
    simp [condValue_apply]
  · exact isBayesOptimalAt_compositePropReward_compositeClassifier
      (fun _ ↦ bayesPosterior_nonneg hπ fun j ↦ hf j z)
      (ProbabilityTheory.sum_bayesPosterior_eq_one hmarg) ha b

private lemma exists_mem_of_sup_pos {α : Type*} (S : Finset α) (f : α → ℕ)
    (h : 0 < S.sup f) : ∃ t ∈ S, 0 < f t := by
  by_contra hne; push Not at hne
  have : S.sup f = 0 := Nat.le_zero.mp (Finset.sup_le fun t ht ↦ hne t ht)
  omega

/-- Nonemptiness criterion for the optimal composite proportion-based classifier: it is nonempty
if and only if at least one block's top posterior satisfies $(1 - P_k) b \le p_{(k N_k)}$. -/
theorem compositeClassifier_compositePropOptCount_nonempty_iff {K : ℕ}
    {blockSizes : Fin K → ℕ} (hN : ∀ k, 0 < blockSizes k)
    {p : Fin (∑ k : Fin K, blockSizes k) → ℝ} (hp : ∀ i, 0 ≤ p i) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (compositeClassifier blockSizes p (compositePropOptCount blockSizes p a b)).Nonempty ↔
      ∃ k : Fin K,
        (1 - blockProb blockSizes p k) * b ≤ blockOrderedDesc blockSizes p k ⟨0, hN k⟩ := by
  rw [← Finset.card_pos, card_compositeClassifier p (compositePropOptCount_le blockSizes p a b),
    Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff]
  push Not
  simp only [Finset.mem_univ, true_and, ← Nat.pos_iff_ne_zero]
  constructor
  · rintro ⟨k, hk_pos⟩
    refine ⟨k, ?_⟩
    rw [compositePropOptCount_apply, lt_max_iff, dite_eq_left (hN k)] at hk_pos
    rcases hk_pos with hfirst | hextra
    · split_ifs at hfirst with hle
      · exact hle
      · exact absurd hfirst (Nat.not_lt_zero _)
    · obtain ⟨t, ht, _⟩ := exists_mem_of_sup_pos _ _ hextra
      have ht_le : blockProb blockSizes p k * a + (1 - blockProb blockSizes p k) * b ≤
          blockOrderedDesc blockSizes p k t := (Finset.mem_filter.mp ht).2.2
      have hPa : 0 ≤ blockProb blockSizes p k * a := mul_nonneg (blockProb_nonneg hp k) ha
      have htop : blockOrderedDesc blockSizes p k t ≤
          blockOrderedDesc blockSizes p k ⟨0, hN k⟩ :=
        antitone_blockOrderedDesc blockSizes p k (Fin.mk_le_mk.mpr (Nat.zero_le t.1))
      linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [compositePropOptCount_apply, lt_max_iff]
    left
    rw [dite_eq_left (hN k)]
    split_ifs
    exact Nat.one_pos

/-- Division-guarded threshold bound for nonemptiness when every block has $P_k < 1$:
$\hat{I} \ne \emptyset \iff b \le \max_k p_{(k N_k)} / (1 - P_k)$. -/
theorem compositeClassifier_compositePropOptCount_nonempty_iff_le_sup' {K : ℕ} [NeZero K]
    {blockSizes : Fin K → ℕ} (hN : ∀ k, 0 < blockSizes k)
    {p : Fin (∑ k : Fin K, blockSizes k) → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hP_lt : ∀ k, blockProb blockSizes p k < 1) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (compositeClassifier blockSizes p (compositePropOptCount blockSizes p a b)).Nonempty ↔
      b ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun k ↦ blockOrderedDesc blockSizes p k ⟨0, hN k⟩ / (1 - blockProb blockSizes p k)) := by
  rw [compositeClassifier_compositePropOptCount_nonempty_iff hN hp ha b, Finset.le_sup'_iff]
  refine exists_congr fun k ↦ ?_
  have hk_pos : 0 < 1 - blockProb blockSizes p k := sub_pos.mpr (hP_lt k)
  simp only [Finset.mem_univ, true_and, le_div_iff₀ hk_pos, mul_comm]

lemma compositeClassifier_compositePropOptCount_nonempty_of_blockProb_eq_one {K : ℕ}
    {blockSizes : Fin K → ℕ} (hN : ∀ k, 0 < blockSizes k)
    {p : Fin (∑ k : Fin K, blockSizes k) → ℝ} (hp : ∀ i, 0 ≤ p i) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    {k : Fin K} (hPk : blockProb blockSizes p k = 1) :
    (compositeClassifier blockSizes p (compositePropOptCount blockSizes p a b)).Nonempty := by
  rw [compositeClassifier_compositePropOptCount_nonempty_iff hN hp ha b]
  refine ⟨k, ?_⟩
  rw [hPk, sub_self, zero_mul]
  exact blockOrderedDesc_nonneg hp k ⟨0, hN k⟩

private lemma blockOrderedDesc_eq_zero_of_blockProb_eq_zero {K : ℕ} {blockSizes : Fin K → ℕ}
    {p : Fin (∑ k : Fin K, blockSizes k) → ℝ} (hp : ∀ i, 0 ≤ p i) {l : Fin K}
    (hPl : blockProb blockSizes p l = 0) (t : Fin (blockSizes l)) :
    blockOrderedDesc blockSizes p l t = 0 := by
  rw [blockProb_apply] at hPl
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    withinBlockPosterior_nonneg hp l j).mp hPl
  rw [blockOrderedDesc_apply, orderedDesc_apply]
  exact hzero _ (Finset.mem_univ _)

private lemma blockProb_eq_zero_of_ne_of_eq_one {K : ℕ} {blockSizes : Fin K → ℕ}
    {p : Fin (∑ k : Fin K, blockSizes k) → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    {k l : Fin K} (hPk : blockProb blockSizes p k = 1) (hlk : l ≠ k) :
    blockProb blockSizes p l = 0 := by
  have hPsum : ∑ j : Fin K, blockProb blockSizes p j = 1 := by rw [sum_blockProb_eq_sum, hsum]
  rw [← Finset.add_sum_erase Finset.univ (blockProb blockSizes p) (Finset.mem_univ k), hPk] at hPsum
  have herase : ∑ j ∈ Finset.univ.erase k, blockProb blockSizes p j = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ blockProb_nonneg hp j).mp herase l
    (Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩)

/-- Known-block specialization ($P_k = 1$, $b > 0$): block `k` uses cost `a` per extra category
(with $m_k \ge 1$) and every other block $l \ne k$ has optimal count $m_l = 0$. -/
theorem compositePropOptCount_eq_of_blockProb_eq_one {K : ℕ} {blockSizes : Fin K → ℕ}
    (hN : ∀ j, 0 < blockSizes j) {p : Fin (∑ j : Fin K, blockSizes j) → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (a : ℝ) {b : ℝ} (hb : 0 < b) {k : Fin K}
    (hPk : blockProb blockSizes p k = 1) :
    compositePropOptCount blockSizes p a b k =
        max 1 (((Finset.univ : Finset (Fin (blockSizes k))).filter fun t : Fin (blockSizes k) ↦
          1 ≤ (t : ℕ) ∧ a ≤ blockOrderedDesc blockSizes p k t).sup fun t ↦ (t : ℕ) + 1) ∧
      ∀ l ≠ k, compositePropOptCount blockSizes p a b l = 0 := by
  constructor
  · rw [compositePropOptCount_apply, dite_eq_left (hN k), hPk, sub_self, zero_mul,
      one_mul, add_zero, ite_eq_left (blockOrderedDesc_nonneg hp k ⟨0, hN k⟩)]
  · intro l hlk
    have hPl : blockProb blockSizes p l = 0 := blockProb_eq_zero_of_ne_of_eq_one hp hsum hPk hlk
    rw [compositePropOptCount_apply, dite_eq_left (hN l), hPl, sub_zero, one_mul,
      zero_mul, zero_add, blockOrderedDesc_eq_zero_of_blockProb_eq_zero hp hPl,
      ite_eq_right (not_le_of_gt hb)]
    have hfilt : ((Finset.univ : Finset (Fin (blockSizes l))).filter fun t : Fin (blockSizes l) ↦
        1 ≤ (t : ℕ) ∧ b ≤ blockOrderedDesc blockSizes p l t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t _
      rw [blockOrderedDesc_eq_zero_of_blockProb_eq_zero hp hPl t]
      exact fun ⟨_, hle⟩ ↦ not_le_of_gt hb hle
    rw [hfilt, Finset.sup_empty, Nat.bot_eq_zero, max_self]

/-- Known-block Bayes optimality for all $0 \le a$ and $0 \le b$ (including the tie-breaking case
$b = 0$): setting $m_l = 0$ for all $l \ne k$ and $m_k$ as the one-block threshold count remains
Bayes optimal when $P_k = 1$. -/
theorem isBayesOptimalAt_compositePropReward_knownBlock {K : ℕ} {blockSizes : Fin K → ℕ}
    {p : Fin (∑ j : Fin K, blockSizes j) → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : Fin K} (hPk : blockProb blockSizes p k = 1) :
    let mStar : Fin K → ℕ := fun j ↦
      if j = k then
        max 1 (((Finset.univ : Finset (Fin (blockSizes k))).filter fun t : Fin (blockSizes k) ↦
          1 ≤ (t : ℕ) ∧ a ≤ blockOrderedDesc blockSizes p k t).sup fun t ↦ (t : ℕ) + 1)
      else 0
    IsBayesOptimalAt (compositePropReward (adjacentBlockOf blockSizes) a b) p
      (compositeClassifier blockSizes p mStar) := by
  intro mStar
  by_cases hk0 : blockSizes k = 0
  · exfalso
    have hsum_k : blockProb blockSizes p k = 0 := by
      rw [blockProb_apply]
      exact Finset.sum_eq_zero fun t _ ↦ by have : t.1 < blockSizes k := t.2; omega
    linarith
  have hk_pos : 0 < blockSizes k := Nat.pos_of_ne_zero hk0
  have hmStar_le : ∀ j, mStar j ≤ blockSizes j := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk
      simp only [mStar, ↓reduceIte, max_le_iff]
      exact ⟨hk_pos, Finset.sup_le fun t _ ↦ t.2⟩
    · simp [mStar, hjk]
  rw [compositePropReward_eq_blockPenalizedReward]
  refine isBayesOptimalAt_blockPenalizedReward_compositeClassifier _ p hmStar_le fun mvec hmvec ↦ ?_
  rw [blockObjective_compositeProp_eq_sum_term hsum, blockObjective_compositeProp_eq_sum_term hsum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    have heq : mStar j = compositePropOptCount blockSizes p a b j := by
      simp only [mStar, ↓reduceIte, compositePropOptCount_apply, dite_eq_left hk_pos,
        hPk, sub_self, zero_mul, one_mul, add_zero,
        ite_eq_left (blockOrderedDesc_nonneg hp j ⟨0, hk_pos⟩)]
    rw [heq]
    exact compositePropTerm_le_compositePropOptCount hp ha b j (hmvec j)
  · have hPj : blockProb blockSizes p j = 0 := blockProb_eq_zero_of_ne_of_eq_one hp hsum hPk hjk
    have hmStar_j : mStar j = 0 := by simp [mStar, hjk]
    simp only [hmStar_j, compositePropTerm_apply, blockTopKSum_zero, Nat.cast_zero, zero_sub,
      mul_zero, add_zero]
    have htop : blockTopKSum blockSizes p j (mvec j) = 0 := by
      rw [blockTopKSum_apply]
      exact Finset.sum_eq_zero fun t _ ↦ blockOrderedDesc_eq_zero_of_blockProb_eq_zero hp hPj t
    rw [htop, hPj]
    have hpen : 0 ≤ (1 - 0 : ℝ) * b * (mvec j : ℝ) := by
      rw [sub_zero, one_mul]
      exact mul_nonneg hb (Nat.cast_nonneg _)
    linarith

/-- Whenever every block is nonempty, `0 ≤ p`, `∑ p = 1`, and block `k` has total probability `1`,
evaluating `compositePropOptCount` at `b = 0` yields a strictly positive count (`≠ 0`) on every
other block `l ≠ k`. -/
theorem compositePropOptCount_ne_zero_of_blockProb_eq_one_of_b_eq_zero
    {K : ℕ} {blockSizes : Fin K → ℕ} (hN : ∀ j, 0 < blockSizes j)
    {p : Fin (∑ j : Fin K, blockSizes j) → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (a : ℝ) {k l : Fin K} (hPk : blockProb blockSizes p k = 1) (hlk : l ≠ k) :
    compositePropOptCount blockSizes p a 0 l ≠ 0 := by
  have hPl : blockProb blockSizes p l = 0 := blockProb_eq_zero_of_ne_of_eq_one hp hsum hPk hlk
  have hpos : 0 < compositePropOptCount blockSizes p a 0 l := by
    rw [compositePropOptCount_apply, dite_eq_left (hN l), hPl, sub_zero, mul_zero,
      blockOrderedDesc_eq_zero_of_blockProb_eq_zero hp hPl, ite_eq_left le_rfl]
    exact lt_max_of_lt_left Nat.one_pos
  exact hpos.ne'

/-- Explicit existential witness for the `b = 0` known-block tie-breaking behavior on two singleton
blocks (`![1, 1]`) with `p = ![1, 0]` and `a = b = 0`: block `0` has `P_0 = 1`, yet block `1` gets
`compositePropOptCount ... 1 ≠ 0`. -/
theorem exists_compositePropOptCount_ne_zero_of_b_eq_zero :
    ∃ (blockSizes : Fin 2 → ℕ) (p : Fin (∑ j : Fin 2, blockSizes j) → ℝ) (k l : Fin 2),
      (∀ j, 0 < blockSizes j) ∧ (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      blockProb blockSizes p k = 1 ∧ l ≠ k ∧ compositePropOptCount blockSizes p 0 0 l ≠ 0 := by
  let blockSizes : Fin 2 → ℕ := fun _ ↦ 1
  let e : Fin (∑ j : Fin 2, blockSizes j) ≃ Fin 2 := finCongr (by rw [Fin.sum_univ_two]; rfl)
  let p : Fin (∑ j : Fin 2, blockSizes j) → ℝ := fun i ↦ ![1, 0] (e i)
  have hN : ∀ j, 0 < blockSizes j := fun _ ↦ Nat.one_pos
  have hp : ∀ i, 0 ≤ p i := fun i ↦ by dsimp [p]; generalize e i = x; fin_cases x <;> norm_num
  have hsum : ∑ i, p i = 1 := by
    dsimp [p]; rw [Equiv.sum_comp e (![1, 0] : Fin 2 → ℝ), Fin.sum_univ_two]; norm_num
  have hP0 : blockProb blockSizes p 0 = 1 := by
    rw [blockProb_apply, Fin.sum_univ_one, withinBlockPosterior_apply]
    have he0 : e (finSigmaFinEquiv ⟨0, 0⟩) = 0 := by decide
    change (![1, 0] : Fin 2 → ℝ) (e (finSigmaFinEquiv ⟨0, 0⟩)) = 1; rw [he0]; rfl
  exact ⟨blockSizes, p, 0, 1, hN, hp, hsum, hP0, by decide,
    compositePropOptCount_ne_zero_of_blockProb_eq_one_of_b_eq_zero hN hp hsum 0 hP0 (by decide)⟩

end CompositeProportion

end Papers.arxiv_2202_14011
