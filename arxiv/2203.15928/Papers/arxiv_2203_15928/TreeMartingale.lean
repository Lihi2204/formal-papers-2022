module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, Ilse C. F. Ipsen,
   "Precision-aware deterministic and probabilistic error bounds for floating point summation",
   arXiv:2203.15928v1, https://arxiv.org/abs/2203.15928, DOI:
   https://doi.org/10.1007/s00211-023-01370-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15928.MartingaleBounds
public import Papers.arxiv_2203_15928.TreeSummation
public import Papers.arxiv_2203_15928.TreeSummationBounds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Martingales and Probabilistic Forward-Error Bounds on Computational Trees

This module formalizes under standard Lean axioms the tree-martingale constructions, simultaneous
child-error concentration, recurrence-based high-probability forward-error bounds, first-order
asymptotics, ancestor-chain recurrence unrolling, and closed-form height-dependent probabilistic
error bounds for general pairwise floating-point summation.

## Main declarations

* `Papers.arxiv_2203_15928.CompTree.childErrorBound`,
  `Papers.arxiv_2203_15928.CompTree.sqrt_sum_abs_add_childErrorBound_sq_le_binomialSum`,
  `Papers.arxiv_2203_15928.CompTree.sqrt_sum_abs_add_childErrorBound_sq_le_phiTree`
* `Papers.arxiv_2203_15928.CompTree.stronglyMeasurable_childError`,
  `Papers.arxiv_2203_15928.CompTree.isSeqMartingale_childErrorPartialSum`,
  `Papers.arxiv_2203_15928.CompTree.isSeqMartingale_forwardErrorPartialSum`
* `Papers.arxiv_2203_15928.CompTree.measureReal_forall_abs_childError_le`,
  `Papers.arxiv_2203_15928.CompTree.measureReal_abs_forwardError_le_childErrorBound`,
  `Papers.arxiv_2203_15928.CompTree.measureReal_abs_forwardError_le_childErrorBound_univ`,
  `Papers.arxiv_2203_15928.CompTree.isBigO_childErrorBound_rhs_sub_firstOrder`
* `Papers.arxiv_2203_15928.CompTree.measureReal_abs_forwardError_le_binomialSum`,
  `Papers.arxiv_2203_15928.CompTree.measureReal_abs_forwardError_le_phiTree_inputs`,
  `Papers.arxiv_2203_15928.CompTree.measureReal_abs_forwardError_le_phiTree_univ_inputs`,
  `Papers.arxiv_2203_15928.exists_pairwisePow2_two_tree_martingale_bounds`

## Source correspondence

*  (`main.tex:645-875`):
  - , :
    `CompTree.two_mul_numLeafPairNodes_le`, `CompTree.one_le_numNonLeafParentNodes`,
    `CompTree.childErrorBound`, `CompTree.childErrorBound_of_isLeafPairNode`,
    `CompTree.stronglyMeasurable_childError`, `CompTree.isSeqMartingale_childErrorPartialSum`,
    `CompTree.measureReal_forall_abs_childError_le`.
  - , :
    `CompTree.isSeqMartingale_forwardErrorPartialSum`,
    `CompTree.measureReal_abs_forwardError_le_childErrorBound`.
  - : `CompTree.childErrorBound_zero_index`,
    `CompTree.measureReal_abs_forwardError_le_childErrorBound_univ`,
    `CompTree.isBigO_childErrorBound_rhs_sub_firstOrder`.
  - , , :
    `CompTree.sqrt_sum_abs_add_childErrorBound_sq_le_binomialSum`,
    `CompTree.sqrt_sum_abs_add_childErrorBound_sq_le_phiTree`,
    `CompTree.measureReal_abs_forwardError_le_binomialSum`,
    `CompTree.measureReal_abs_forwardError_le_phiTree_chain`,
    `CompTree.measureReal_abs_forwardError_le_phiTree_partialSum`,
    `CompTree.measureReal_abs_forwardError_le_phiTree_inputs`.
  - , :
    `CompTree.measureReal_abs_forwardError_le_phiTree_univ_chain`,
    `CompTree.measureReal_abs_forwardError_le_phiTree_univ_partialSum`,
    `CompTree.measureReal_abs_forwardError_le_phiTree_univ_inputs`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory
open scoped Topology ProbabilityTheory

namespace Papers.arxiv_2203_15928

private lemma sqrt_sum_add_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  let A : ℝ := Real.sqrt (∑ i ∈ s, a i ^ 2); let B : ℝ := Real.sqrt (∑ i ∈ s, b i ^ 2)
  have hA_sq : A ^ 2 = ∑ i ∈ s, a i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB_sq : B ^ 2 = ∑ i ∈ s, b i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcs : (∑ i ∈ s, a i * b i) ^ 2 ≤ (A * B) ^ 2 := by
    rw [mul_pow, hA_sq, hB_sq]; exact sum_mul_sq_le_sq_mul_sq s a b
  have hcross : ∑ i ∈ s, a i * b i ≤ A * B := (le_abs_self _).trans (le_of_sq_le_sq
    (by rw [sq_abs]; exact hcs) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
  calc ∑ i ∈ s, (a i + b i) ^ 2
      = (∑ i ∈ s, a i ^ 2) + 2 * (∑ i ∈ s, a i * b i) + ∑ i ∈ s, b i ^ 2 := by
        rw [sum_congr rfl fun i _ ↦ (by ring : (a i + b i) ^ 2 =
          (a i ^ 2 + 2 * (a i * b i)) + b i ^ 2), sum_add_distrib, sum_add_distrib, ← mul_sum]
    _ = A ^ 2 + 2 * (∑ i ∈ s, a i * b i) + B ^ 2 := by rw [← hA_sq, ← hB_sq]
    _ ≤ (A + B) ^ 2 := by linarith [show A ^ 2 + 2 * (A * B) + B ^ 2 = (A + B) ^ 2 by ring]

private lemma probReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (B : ι → Set Ω) : P.real (⋃ i ∈ s, B i) ≤ ∑ i ∈ s, P.real (B i) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  rw [sum_insert ha, show (⋃ i ∈ insert a s, B i) = B a ∪ ⋃ i ∈ s, B i by simp]
  exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private lemma phiTree_mono_count {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (h : ℕ) {u η : ℝ} (hu : 0 ≤ u)
    (hη0 : 0 < η) : phiTree m₁ h u η ≤ phiTree m₂ h u η := by
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁_pos
  · rw [phiTree_def, lambdaParam_zero]; simp [phiTree_nonneg m₂ h hu η]
  · exact phiTree_mono_left hm₁_pos hm h hu hη0

namespace CompTree

variable {n : ℕ}

/-! ### 1. Leaf-pair counts, deterministic child-error envelope, and ancestor-chain unrolling -/

private lemma mem_leafSet_isLeafPairNode_child (T : CompTree n) {k : Fin (n - 1)}
    (hk : T.IsLeafPairNode k) {x : Fin n} (hx : x ∈ T.leafSet (Sum.inr k)) :
    ∃ b : Bool, (if b then T.leftChild k else T.rightChild k) = Sum.inl x := by
  rcases (T.isLeafPairNode_def k).mp hk with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  simp only [leafSet_inr, hi, hj, leafSet_inl, mem_union, mem_singleton] at hx
  rcases hx with rfl | rfl; exacts [⟨true, hi⟩, ⟨false, hj⟩]

/-- At most `n / 2` internal nodes can have two input-leaf children: `2 * L ≤ n`. -/
theorem two_mul_numLeafPairNodes_le (T : CompTree n) : 2 * T.numLeafPairNodes ≤ n := by
  let S := univ.filter T.IsLeafPairNode
  have hdisj : (S : Set (Fin (n - 1))).PairwiseDisjoint (fun k ↦ T.leafSet (Sum.inr k)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    change Disjoint (T.leafSet (Sum.inr k₁)) (T.leafSet (Sum.inr k₂))
    rw [disjoint_left]; intro x hx₁ hx₂
    obtain ⟨b₁, hb₁⟩ := T.mem_leafSet_isLeafPairNode_child (mem_filter.mp hk₁).2 hx₁
    obtain ⟨b₂, hb₂⟩ := T.mem_leafSet_isLeafPairNode_child (mem_filter.mp hk₂).2 hx₂
    exact hne (T.child_inj k₁ k₂ b₁ b₂ (hb₁.trans hb₂.symm)).1
  have hsum : ∑ k ∈ S, (T.leafSet (Sum.inr k)).card = ∑ _ ∈ S, 2 := sum_congr rfl fun k hk ↦ by
    rcases (T.isLeafPairNode_def k).mp (mem_filter.mp hk).2 with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rw [leafSet_inr, hi, hj, leafSet_inl, leafSet_inl]
    exact card_pair fun heq ↦ T.left_ne_right k (by rw [hi, hj, heq])
  have hcard : (S.biUnion (fun k ↦ T.leafSet (Sum.inr k))).card = 2 * T.numLeafPairNodes := by
    rw [card_biUnion hdisj, hsum, sum_const, smul_eq_mul, mul_comm, T.numLeafPairNodes_def]
  have hle : (S.biUnion (fun k ↦ T.leafSet (Sum.inr k))).card ≤ n := by
    simpa [Fintype.card_fin] using card_le_univ (S.biUnion (fun k ↦ T.leafSet (Sum.inr k)))
  omega

/-- Every computational tree on `n ≥ 3` inputs has `1 ≤ T.numNonLeafParentNodes`. -/
theorem one_le_numNonLeafParentNodes (T : CompTree n) (hn : 3 ≤ n) :
    1 ≤ T.numNonLeafParentNodes := by
  have := T.two_mul_numLeafPairNodes_le; have := T.numLeafPairNodes_add_numNonLeafParentNodes
  omega

/-- A leaf-pair node has no strict internal descendants. -/
theorem not_internalLt_of_isLeafPairNode (T : CompTree n) {j k : Fin (n - 1)}
    (hk : T.IsLeafPairNode k) : ¬ T.InternalLt j k := by
  rcases (T.isLeafPairNode_def k).mp hk with ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩
  simp [internalLt_def, T.strictDescendant_inr, hi₁, hi₂, T.descendantEq_inl]

/-- Deterministic recursive envelope $F_{k,m,\eta}$ bounding $|f_k|$ at internal node $k$. -/
def childErrorBound (T : CompTree n) (x : Fin n → ℝ) (m : ℕ) (u η : ℝ) (k : Fin (n - 1)) : ℝ :=
  lambdaParam m η * u * Real.sqrt
    (∑ j ∈ (univ.filter (fun j ↦ T.InternalLt j k)).attach,
      (|T.exactPartialSum x j.1| + T.childErrorBound x m u η j.1) ^ 2)
termination_by k.val
decreasing_by exact (mem_filter.mp j.2).2.lt

/-- Defining recurrence equation for `CompTree.childErrorBound` at every internal node `k`. -/
theorem childErrorBound_eq (T : CompTree n) (x : Fin n → ℝ) (m : ℕ) (u η : ℝ) (k : Fin (n - 1)) :
    T.childErrorBound x m u η k = lambdaParam m η * u * Real.sqrt
      (∑ j : Fin (n - 1) with T.InternalLt j k,
        (|T.exactPartialSum x j| + T.childErrorBound x m u η j) ^ 2) := by
  rw [childErrorBound, sum_attach (univ.filter (fun j ↦ T.InternalLt j k))
    (fun j ↦ (|T.exactPartialSum x j| + T.childErrorBound x m u η j) ^ 2)]

/-- Alias of `CompTree.childErrorBound_eq` as a `_def` unfolding equation. -/
theorem childErrorBound_def (T : CompTree n) (x : Fin n → ℝ) (m : ℕ) (u η : ℝ) (k : Fin (n - 1)) :
    T.childErrorBound x m u η k = lambdaParam m η * u * Real.sqrt
      (∑ j : Fin (n - 1) with T.InternalLt j k,
        (|T.exactPartialSum x j| + T.childErrorBound x m u η j) ^ 2) :=
  T.childErrorBound_eq x m u η k

/-- `CompTree.childErrorBound` vanishes on every internal node whose children are both leaves. -/
theorem childErrorBound_of_isLeafPairNode (T : CompTree n) (x : Fin n → ℝ) (m : ℕ) (u η : ℝ)
    {k : Fin (n - 1)} (hk : T.IsLeafPairNode k) : T.childErrorBound x m u η k = 0 := by
  rw [T.childErrorBound_eq, show univ.filter (fun j ↦ T.InternalLt j k) = ∅ by
    ext j; simp [T.not_internalLt_of_isLeafPairNode hk]]; simp

/-- At the first internal node `0` (`s_2`), `CompTree.childErrorBound` always vanishes. -/
theorem childErrorBound_zero_index (T : CompTree n) (hn : 2 ≤ n) (x : Fin n → ℝ) (m : ℕ)
    (u η : ℝ) : T.childErrorBound x m u η ⟨0, by omega⟩ = 0 :=
  T.childErrorBound_of_isLeafPairNode x m u η (T.isLeafPairNode_zero hn)

/-- When `m = 0`, `CompTree.childErrorBound` vanishes identically. -/
@[simp, grind =] theorem childErrorBound_zero_count (T : CompTree n) (x : Fin n → ℝ) (u η : ℝ)
    (k : Fin (n - 1)) : T.childErrorBound x 0 u η k = 0 := by
  rw [T.childErrorBound_eq, lambdaParam_zero]; simp

/-- When `u = 0`, `CompTree.childErrorBound` vanishes identically. -/
@[simp, grind =] theorem childErrorBound_zero_roundoff (T : CompTree n) (x : Fin n → ℝ) (m : ℕ)
    (η : ℝ) (k : Fin (n - 1)) : T.childErrorBound x m 0 η k = 0 := by
  rw [T.childErrorBound_eq]; simp

/-- `CompTree.childErrorBound` is nonnegative whenever `0 ≤ u`. -/
theorem childErrorBound_nonneg (T : CompTree n) (x : Fin n → ℝ) (m : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (η : ℝ) (k : Fin (n - 1)) : 0 ≤ T.childErrorBound x m u η k := by
  rw [T.childErrorBound_eq]
  exact mul_nonneg (mul_nonneg (lambdaParam_nonneg m η) hu) (Real.sqrt_nonneg _)

/-- Monotonicity of `CompTree.childErrorBound` in `m` for `m₁ ≤ m₂`, `0 ≤ u`, and `0 < η`. -/
theorem childErrorBound_mono_count (T : CompTree n) (x : Fin n → ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {u η : ℝ} (hu : 0 ≤ u) (hη0 : 0 < η) (k : Fin (n - 1)) :
    T.childErrorBound x m₁ u η k ≤ T.childErrorBound x m₂ u η k := by
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁_pos
  · rw [T.childErrorBound_zero_count]; exact T.childErrorBound_nonneg x m₂ hu η k
  · have hlam := mul_le_mul_of_nonneg_right (lambdaParam_mono_left hm₁_pos hm hη0) hu
    rw [T.childErrorBound_eq, T.childErrorBound_eq]
    refine mul_le_mul hlam (Real.sqrt_le_sqrt (sum_le_sum fun j hj ↦ ?_))
      (Real.sqrt_nonneg _) (mul_nonneg (lambdaParam_nonneg m₂ η) hu)
    have hlt : j.val < k.val := (mem_filter.mp hj).2.lt
    exact pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (T.childErrorBound_nonneg x m₁ hu η j))
      (add_le_add le_rfl (T.childErrorBound_mono_count x hm hu hη0 j)) 2
termination_by k.val

private lemma sum_card_strictAncestorChains_of_internalLt (T : CompTree n) (j₂ : Fin (n - 1))
    (r : ℕ) : ∑ j₁ : Fin (n - 1) with T.InternalLt j₂ j₁,
      (T.strictAncestorChains (Sum.inr j₁) r).card =
        (T.strictAncestorChains (Sum.inr j₂) (r + 1)).card := by
  rw [← card_sigma]; refine card_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_
  · rintro ⟨j₁, c⟩ hp
    simp only [mem_sigma, mem_filter, mem_univ, true_and, T.mem_strictAncestorChains,
      T.isStrictAncestorChain_iff_strictMono] at hp ⊢
    rcases hp with ⟨hj₂j₁, hc_mem, hc_mono⟩
    refine ⟨fun idx ↦ Fin.cases ?_ (fun i ↦ ?_) idx, fun a b ↦ Fin.cases ?_ (fun i ↦ ?_) a⟩
    · rw [Fin.cons_zero, T.mem_strictAncestors, ← T.internalLt_def]; exact hj₂j₁
    · rw [Fin.cons_succ, T.mem_strictAncestors, ← T.internalLt_def]
      exact hj₂j₁.trans (by rw [T.internalLt_def, ← T.mem_strictAncestors]; exact hc_mem i)
    · refine Fin.cases (fun hab ↦ absurd hab (lt_irrefl 0)) (fun j _ ↦ ?_) b
      rw [Fin.cons_zero, Fin.cons_succ]
      exact (show T.InternalLt j₁ (c j) by
        rw [T.internalLt_def, ← T.mem_strictAncestors]; exact hc_mem j).lt
    · refine Fin.cases (fun hab ↦ absurd hab (Nat.not_lt_zero _)) (fun j hab ↦ ?_) b
      rw [Fin.cons_succ, Fin.cons_succ]; exact hc_mono (Fin.succ_lt_succ_iff.mp hab)
  · rintro ⟨j₁, c₁⟩ _ ⟨j₁', c₂⟩ _ heq
    obtain rfl : j₁ = j₁' := by simpa [Fin.cons_zero] using congrFun heq 0
    obtain rfl : c₁ = c₂ := by simpa [Fin.tail_cons] using congrArg Fin.tail heq
    rfl
  · intro c hc
    rcases (T.isStrictAncestorChain_iff_strictMono _ _).mp
      ((T.mem_strictAncestorChains _ _).mp hc) with ⟨hc_mem, hc_mono⟩
    refine ⟨⟨c 0, Fin.tail c⟩, ?_, Fin.cons_self_tail c⟩
    simp only [mem_sigma, mem_filter, mem_univ, true_and, T.mem_strictAncestorChains,
      T.isStrictAncestorChain_iff_strictMono]
    refine ⟨by rw [T.internalLt_def, ← T.mem_strictAncestors]; exact hc_mem 0, fun i ↦ ?_,
      fun i j hij ↦ hc_mono (Fin.succ_lt_succ_iff.mpr hij)⟩
    rw [T.mem_strictAncestors, ← T.internalLt_def]
    exact (T.internalLt_iff_lt_of_mem_strictAncestors (hc_mem 0) (hc_mem i.succ)).mpr
      (hc_mono (Fin.succ_pos i))

/-- **Deterministic ancestor-chain unrolling of `CompTree.childErrorBound`**:
$\sqrt{\sum_j (|s_j| + F_{j,m,\eta})^2} \le
(\sum_{r=0}^h (\lambda_{m,\eta} u)^r \sqrt{\binom{h}{r}}) \sqrt{\sum_k s_k^2}$. -/
theorem sqrt_sum_abs_add_childErrorBound_sq_le_binomialSum (T : CompTree n) (x : Fin n → ℝ)
    (m : ℕ) {u : ℝ} (hu : 0 ≤ u) (η : ℝ) :
    Real.sqrt (∑ j : Fin (n - 1), (|T.exactPartialSum x j| + T.childErrorBound x m u η j) ^ 2) ≤
      (∑ r ∈ Finset.range (T.height + 1),
        (lambdaParam m η * u) ^ r * Real.sqrt (Nat.choose T.height r : ℝ)) *
        Real.sqrt (∑ k : Fin (n - 1), (T.exactPartialSum x k) ^ 2) := by
  let a : ℝ := lambdaParam m η * u; have ha : 0 ≤ a := mul_nonneg (lambdaParam_nonneg m η) hu
  let s : Fin (n - 1) → ℝ := T.exactPartialSum x
  let F : Fin (n - 1) → ℝ := T.childErrorBound x m u η
  let S : ℝ := Real.sqrt (∑ k : Fin (n - 1), s k ^ 2)
  let Q (r : ℕ) : ℝ :=
    Real.sqrt (∑ k : Fin (n - 1), ((T.strictAncestorChains (Sum.inr k) r).card : ℝ) * F k ^ 2)
  have hQ_step (r : ℕ) :
      Q r ≤ a * Real.sqrt (Nat.choose T.height (r + 1) : ℝ) * S + a * Q (r + 1) := by
    have hF_sq (j₁ : Fin (n - 1)) :
        F j₁ ^ 2 = a ^ 2 * ∑ j₂ : Fin (n - 1) with T.InternalLt j₂ j₁, (|s j₂| + F j₂) ^ 2 := by
      dsimp only [F, s, a]
      rw [T.childErrorBound_eq, mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hswap : ∑ j₁ : Fin (n - 1), ((T.strictAncestorChains (Sum.inr j₁) r).card : ℝ) *
          (∑ j₂ : Fin (n - 1) with T.InternalLt j₂ j₁, (|s j₂| + F j₂) ^ 2) =
        ∑ j₂ : Fin (n - 1),
          ((T.strictAncestorChains (Sum.inr j₂) (r + 1)).card : ℝ) * (|s j₂| + F j₂) ^ 2 := by
      rw [show (∑ j₁ : Fin (n - 1), ((T.strictAncestorChains (Sum.inr j₁) r).card : ℝ) *
            ∑ j₂ : Fin (n - 1) with T.InternalLt j₂ j₁, (|s j₂| + F j₂) ^ 2) =
          ∑ j₁ : Fin (n - 1), ∑ j₂ : Fin (n - 1), if T.InternalLt j₂ j₁ then
            ((T.strictAncestorChains (Sum.inr j₁) r).card : ℝ) * (|s j₂| + F j₂) ^ 2 else 0 from
        sum_congr rfl fun _ _ ↦ by
          rw [sum_filter, mul_sum]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring, sum_comm]
      exact sum_congr rfl fun j₂ _ ↦ by
        rw [← sum_filter, ← sum_mul, ← Nat.cast_sum,
          T.sum_card_strictAncestorChains_of_internalLt j₂ r]
    have hsum_eq : ∑ j₁ : Fin (n - 1),
          ((T.strictAncestorChains (Sum.inr j₁) r).card : ℝ) * F j₁ ^ 2 =
        a ^ 2 * ∑ j₂ : Fin (n - 1),
          ((T.strictAncestorChains (Sum.inr j₂) (r + 1)).card : ℝ) * (|s j₂| + F j₂) ^ 2 := by
      rw [← hswap, mul_sum]; exact sum_congr rfl fun j₁ _ ↦ by rw [hF_sq j₁]; ring
    let w (j₂ : Fin (n - 1)) : ℝ :=
      Real.sqrt ((T.strictAncestorChains (Sum.inr j₂) (r + 1)).card : ℝ)
    have hQr_eq : Q r =
        a * Real.sqrt (∑ j₂ : Fin (n - 1), (w j₂ * |s j₂| + w j₂ * F j₂) ^ 2) := by
      dsimp only [Q]; rw [hsum_eq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]; congr 2
      exact sum_congr rfl fun _ _ ↦ by rw [← mul_add, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have htri := sqrt_sum_add_sq_le univ (fun j₂ ↦ w j₂ * |s j₂|) (fun j₂ ↦ w j₂ * F j₂)
    have hterm1 : Real.sqrt (∑ j₂ : Fin (n - 1), (w j₂ * |s j₂|) ^ 2) ≤
        Real.sqrt (Nat.choose T.height (r + 1) : ℝ) * S := by
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_mul (Nat.cast_nonneg _) _)
      rw [mul_sum]; refine sum_le_sum fun j₂ _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_abs]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (T.card_strictAncestorChains_inr_le j₂ (r + 1))) (sq_nonneg _)
    have hterm2 : Real.sqrt (∑ j₂ : Fin (n - 1), (w j₂ * F j₂) ^ 2) = Q (r + 1) := by
      dsimp only [Q, w]; congr 1
      exact sum_congr rfl fun _ _ ↦ by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hQr_eq]; exact (mul_le_mul_of_nonneg_left
      (htri.trans (add_le_add hterm1 hterm2.le)) ha).trans_eq (by ring)
  have hQ_iter (d : ℕ) : Q 0 ≤
      (∑ r ∈ Icc 1 d, a ^ r * Real.sqrt (Nat.choose T.height r : ℝ)) * S + a ^ d * Q d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_Icc_succ_top (Nat.le_add_left 1 d), add_mul]
      linarith [mul_le_mul_of_nonneg_left (hQ_step d) (pow_nonneg ha d),
        show a ^ d * (a * Real.sqrt (Nat.choose T.height (d + 1) : ℝ) * S + a * Q (d + 1)) =
          a ^ (d + 1) * Real.sqrt (Nat.choose T.height (d + 1) : ℝ) * S +
            a ^ (d + 1) * Q (d + 1) by ring]
  have hQ_top : Q T.height = 0 := by
    dsimp only [Q]; rw [sum_eq_zero fun k _ ↦ by
      rw [T.card_strictAncestorChains_inr_eq_zero_of_height_le k le_rfl]; simp, Real.sqrt_zero]
  have hQ0_eq : Q 0 = Real.sqrt (∑ j : Fin (n - 1), F j ^ 2) := by
    dsimp only [Q]; congr 1; exact sum_congr rfl fun k _ ↦ by
      rw [T.card_strictAncestorChains (Sum.inr k) 0, Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hbase : Real.sqrt (∑ j : Fin (n - 1), (|s j| + F j) ^ 2) ≤ S + Q 0 := by
    simpa [S, hQ0_eq, sq_abs] using sqrt_sum_add_sq_le univ (fun j : Fin (n - 1) ↦ |s j|) F
  have hrange : ∑ r ∈ range (T.height + 1), a ^ r * Real.sqrt (Nat.choose T.height r : ℝ) =
      1 + ∑ r ∈ Icc 1 T.height, a ^ r * Real.sqrt (Nat.choose T.height r : ℝ) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos T.height)]
    change _ = 1 + ∑ r ∈ Ico 1 (T.height + 1), _; simp
  have htop := hQ_iter T.height; rw [hQ_top, mul_zero, add_zero] at htop
  change Real.sqrt (∑ j : Fin (n - 1), (|s j| + F j) ^ 2) ≤
    (∑ r ∈ range (T.height + 1), a ^ r * Real.sqrt (Nat.choose T.height r : ℝ)) * S
  rw [hrange, add_mul, one_mul]; linarith

/-- **Closed-form deterministic bound on `CompTree.childErrorBound`**. -/
theorem sqrt_sum_abs_add_childErrorBound_sq_le_phiTree (T : CompTree n) (x : Fin n → ℝ)
    (m : ℕ) {u : ℝ} (hu : 0 ≤ u) (η : ℝ) :
    Real.sqrt (∑ j : Fin (n - 1), (|T.exactPartialSum x j| + T.childErrorBound x m u η j) ^ 2) ≤
      (1 + phiTree m T.height u η) *
        Real.sqrt (∑ k : Fin (n - 1), (T.exactPartialSum x k) ^ 2) :=
  (T.sqrt_sum_abs_add_childErrorBound_sq_le_binomialSum x m hu η).trans
    (mul_le_mul_of_nonneg_right
      (sum_range_lambdaParam_mul_pow_sqrt_choose_le_one_add_phiTree m T.height hu η)
      (Real.sqrt_nonneg _))

/-! ### 2. Predictability and sequence-martingale structure of child and forward errors -/

section ProbTree

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For every vertex `v`, the forward error at `v` is strongly measurable at level `vertexRank v`
of `roundoffFiltration`. -/
theorem stronglyMeasurable_vertexForwardError (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} (hd : ∀ j, StronglyMeasurable (d j)) :
    ∀ v : TreeVertex n, StronglyMeasurable[roundoffFiltration d hd (vertexRank v)]
      (fun ω ↦ T.vertexForwardError x (fun j ↦ d j ω) v)
  | Sum.inl _ => by simp only [T.vertexForwardError_inl]; exact stronglyMeasurable_const
  | Sum.inr k => by
    have hL_le : vertexRank (T.leftChild k) ≤ k.val + 1 := by
      have hlt := T.vertexRank_leftChild_lt k; rw [vertexRank_inr] at hlt; omega
    have hR_le : vertexRank (T.rightChild k) ≤ k.val + 1 := by
      have hlt := T.vertexRank_rightChild_lt k; rw [vertexRank_inr] at hlt; omega
    have hL_sm := (T.stronglyMeasurable_vertexForwardError x hd (T.leftChild k)).mono
      ((roundoffFiltration d hd).mono hL_le)
    have hR_sm := (T.stronglyMeasurable_vertexForwardError x hd (T.rightChild k)).mono
      ((roundoffFiltration d hd).mono hR_le)
    have hd_sm := stronglyMeasurable_roundoffFiltration_succ hd k
    rw [vertexRank_inr, show (fun ω ↦ T.vertexForwardError x (fun j ↦ d j ω) (Sum.inr k)) =
      fun ω ↦ (T.vertexForwardError x (fun j ↦ d j ω) (T.leftChild k) +
        T.vertexForwardError x (fun j ↦ d j ω) (T.rightChild k)) * (1 + d k ω) +
        T.exactPartialSum x k * d k ω from funext fun ω ↦ T.vertexForwardError_inr x _ k]
    exact ((hL_sm.add hR_sm).mul (stronglyMeasurable_const.add hd_sm)).add
      (stronglyMeasurable_const.mul hd_sm)
termination_by v => vertexRank v
decreasing_by exacts [T.vertexRank_leftChild_lt k, T.vertexRank_rightChild_lt k]

/-- Predictability of child-errors: `f_k` is strongly measurable at level `k.val` of
`roundoffFiltration`. -/
theorem stronglyMeasurable_childError (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} (hd : ∀ j, StronglyMeasurable (d j)) (k : Fin (n - 1)) :
    StronglyMeasurable[roundoffFiltration d hd k.val]
      (fun ω ↦ T.childError x (fun j ↦ d j ω) k) := by
  have hL_le : vertexRank (T.leftChild k) ≤ k.val := by
    have hlt := T.vertexRank_leftChild_lt k; rw [vertexRank_inr] at hlt; omega
  have hR_le : vertexRank (T.rightChild k) ≤ k.val := by
    have hlt := T.vertexRank_rightChild_lt k; rw [vertexRank_inr] at hlt; omega
  rw [show (fun ω ↦ T.childError x (fun j ↦ d j ω) k) =
    fun ω ↦ T.vertexForwardError x (fun j ↦ d j ω) (T.leftChild k) +
      T.vertexForwardError x (fun j ↦ d j ω) (T.rightChild k) from
    funext fun ω ↦ T.childError_def x _ k]
  exact ((T.stronglyMeasurable_vertexForwardError x hd (T.leftChild k)).mono
    ((roundoffFiltration d hd).mono hL_le)).add
    ((T.stronglyMeasurable_vertexForwardError x hd (T.rightChild k)).mono
      ((roundoffFiltration d hd).mono hR_le))

private def childErrorDetBound (T : CompTree n) (x : Fin n → ℝ) (u : ℝ) (k : Fin (n - 1)) : ℝ :=
  ∑ j ∈ (Finset.univ.filter (fun j ↦ T.InternalLt j k)).attach,
    (|T.exactPartialSum x j.1| + T.childErrorDetBound x u j.1) * u
termination_by k.val
decreasing_by exact (Finset.mem_filter.mp j.2).2.lt

private lemma abs_childError_le_detBound (T : CompTree n) (x : Fin n → ℝ) {u : ℝ}
    {δ : Fin (n - 1) → ℝ} (hδ : ∀ j, |δ j| ≤ u) (k : Fin (n - 1)) :
    |T.childError x δ k| ≤ T.childErrorDetBound x u k := by
  rw [T.childError_eq_sum_descendants, childErrorDetBound,
    Finset.sum_attach (Finset.univ.filter (fun j ↦ T.InternalLt j k))
      (fun j ↦ (|T.exactPartialSum x j| + T.childErrorDetBound x u j) * u)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hlt : j.val < k.val := (Finset.mem_filter.mp hj).2.lt
  have ih := T.abs_childError_le_detBound x hδ j
  rw [abs_mul]; exact mul_le_mul ((abs_add_le _ _).trans (add_le_add le_rfl ih)) (hδ j)
    (abs_nonneg _) (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans ih))
termination_by k.val

private lemma ae_abs_step_le {P : Measure Ω} (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u : ℝ} (hd : IsMeanIndepRoundoffSeq P d u) (j : Fin (n - 1)) :
    ∀ᵐ ω ∂P, |T.exactPartialSum x j + T.childError x (fun i ↦ d i ω) j| ≤
      |T.exactPartialSum x j| + T.childErrorDetBound x (max u 0) j := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin (n - 1), |d i ω| ≤ max u 0 :=
    Filter.eventually_all.mpr fun i ↦ by
      filter_upwards [hd.abs_le i] with ω hω using hω.trans (le_max_left u 0)
  filter_upwards [hall] with ω hω using (abs_add_le _ _).trans
    (add_le_add le_rfl (T.abs_childError_le_detBound x hω j))

/-- For each internal node `k`, the partial sums of `(s_j + f_j) d_j 1_{j ≺ k}` form a 1-indexed
sequence martingale of length `k.val + 1` with respect to `roundoffSeqInput d`. -/
theorem isSeqMartingale_childErrorPartialSum {P : Measure Ω} [IsFiniteMeasure P] (T : CompTree n)
    (x : Fin n → ℝ) {d : Fin (n - 1) → Ω → ℝ} {u : ℝ} (hd : IsMeanIndepRoundoffSeq P d u)
    (k : Fin (n - 1)) : IsSeqMartingale P (roundoffSeqInput d)
      (roundoffWeightedPartialSum d (fun j ω ↦ if T.InternalLt j k then
        T.exactPartialSum x j + T.childError x (fun i ↦ d i ω) j else 0)) (k.val + 1) := by
  have hA_meas (j : Fin (n - 1)) : StronglyMeasurable[roundoffFiltration d hd.stronglyMeasurable
      j.val] (fun ω ↦ if T.InternalLt j k then
        T.exactPartialSum x j + T.childError x (fun i ↦ d i ω) j else 0) := by
    split_ifs
    exacts [stronglyMeasurable_const.add
      (T.stronglyMeasurable_childError x hd.stronglyMeasurable j), stronglyMeasurable_const]
  have hA_bdd (j : Fin (n - 1)) : ∀ᵐ ω ∂P, |(if T.InternalLt j k then
      T.exactPartialSum x j + T.childError x (fun i ↦ d i ω) j else 0)| ≤
      |T.exactPartialSum x j| + T.childErrorDetBound x (max u 0) j := by
    filter_upwards [T.ae_abs_step_le x hd j] with ω hω
    split_ifs; exacts [hω, by rw [abs_zero]; exact (abs_nonneg _).trans hω]
  obtain ⟨hX, hadp, hint, hce⟩ := (isSeqMartingale_iff _ _ _ _).mp
    (hd.toMixed.isSeqMartingale_weightedPartialSum hA_meas hA_bdd)
  have hle : k.val + 1 ≤ (n - 1) + 1 := Nat.add_le_add_right k.isLt.le 1
  exact (isSeqMartingale_iff _ _ _ _).mpr
    ⟨hX, fun r hr1 hrk ↦ hadp r hr1 (hrk.trans hle), fun r hr1 hrk ↦ hint r hr1 (hrk.trans hle),
      fun r hr1 hrk ↦ hce r hr1 (hrk.trans hle)⟩

/-- The root partial sums $Z_i = \sum_{j + 1 < i} (s_j + f_j) d_j$ form a 1-indexed sequence
martingale of length $n$ with respect to `roundoffSeqInput d`. -/
theorem isSeqMartingale_forwardErrorPartialSum {P : Measure Ω} [IsFiniteMeasure P]
    (T : CompTree n) (x : Fin n → ℝ) {d : Fin (n - 1) → Ω → ℝ} {u : ℝ}
    (hd : IsMeanIndepRoundoffSeq P d u) :
    IsSeqMartingale P (roundoffSeqInput d) (roundoffWeightedPartialSum d
      (fun j ω ↦ T.exactPartialSum x j + T.childError x (fun i ↦ d i ω) j)) n := by
  have hA_meas (j : Fin (n - 1)) : StronglyMeasurable[roundoffFiltration d hd.stronglyMeasurable
      j.val] (fun ω ↦ T.exactPartialSum x j + T.childError x (fun i ↦ d i ω) j) :=
    stronglyMeasurable_const.add (T.stronglyMeasurable_childError x hd.stronglyMeasurable j)
  have hn_eq : (n - 1) + 1 = n := by have := T.one_le; omega
  exact (congrArg (IsSeqMartingale P (roundoffSeqInput d) _) hn_eq).mp
    (hd.toMixed.isSeqMartingale_weightedPartialSum hA_meas (T.ae_abs_step_le x hd))

/-! ### 3. Simultaneous child-error concentration -/

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Simultaneous probabilistic child-error bound**: under `IsMeanIndepRoundoffSeq P d u` with
`0 ≤ u` and `0 < η < 1`, `|f_k| ≤ F_{k,\tilde{n},η}` holds for all `k` with probability
`≥ 1 - η`. -/
theorem measureReal_forall_abs_childError_le (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u η : ℝ} (hu : 0 ≤ u) (hη0 : 0 < η) (hη1 : η < 1)
    (hd : IsMeanIndepRoundoffSeq P d u) :
    1 - η ≤ P.real {ω | ∀ k : Fin (n - 1), |T.childError x (fun j ↦ d j ω) k| ≤
      T.childErrorBound x T.numNonLeafParentNodes u η k} := by
  let m : ℕ := T.numNonLeafParentNodes
  let f (k : Fin (n - 1)) (ω : Ω) : ℝ := T.childError x (fun j ↦ d j ω) k
  let F (k : Fin (n - 1)) : ℝ := T.childErrorBound x m u η k
  let G : Set Ω := {ω | ∀ k : Fin (n - 1), |f k ω| ≤ F k}
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hall_leaf (k : Fin (n - 1)) : T.IsLeafPairNode k := by
      have hemp := card_eq_zero.mp (T.numNonLeafParentNodes_def.symm.trans hm0)
      by_contra hnk; exact notMem_empty k (hemp ▸ mem_filter.mpr ⟨mem_univ k, hnk⟩)
    have hG_univ : G = Set.univ := Set.eq_univ_of_forall fun ω k ↦ by
      simp [f, F, T.childError_of_isLeafPairNode x _ (hall_leaf k),
        T.childErrorBound_of_isLeafPairNode x m u η (hall_leaf k)]
    change 1 - η ≤ P.real G; rw [hG_univ, probReal_univ]; linarith
  · have hG_meas : MeasurableSet G := by
      rw [show G = ⋂ k : Fin (n - 1), {ω | |f k ω| ≤ F k} by ext ω; simp [G]]
      exact MeasurableSet.iInter fun k ↦ measurableSet_le
        (((T.stronglyMeasurable_childError x hd.stronglyMeasurable k).mono
          ((roundoffFiltration d hd.stronglyMeasurable).le k.val)).norm.measurable)
        measurable_const
    let S_nl : Finset (Fin (n - 1)) := univ.filter (fun k ↦ ¬ T.IsLeafPairNode k)
    let B (k : Fin (n - 1)) : Set Ω :=
      {ω | (∀ j : Fin (n - 1), j.val < k.val → |f j ω| ≤ F j) ∧ F k < |f k ω|}
    have hGc_sub : Gᶜ ⊆ ⋃ k ∈ S_nl, B k := by
      intro ω hω; simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω; push Not at hω
      let bad : Finset (Fin (n - 1)) := univ.filter (fun k ↦ F k < |f k ω|)
      have hbad_ne : bad.Nonempty := let ⟨k, hk⟩ := hω; ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩⟩
      let k₀ : Fin (n - 1) := bad.min' hbad_ne
      have hk₀_gt : F k₀ < |f k₀ ω| := (mem_filter.mp (min'_mem bad hbad_ne)).2
      have hk₀_nl : k₀ ∈ S_nl := mem_filter.mpr ⟨mem_univ k₀, fun hleaf ↦ by
        simp [f, F, T.childError_of_isLeafPairNode x _ hleaf,
          T.childErrorBound_of_isLeafPairNode x m u η hleaf] at hk₀_gt⟩
      refine Set.mem_biUnion hk₀_nl ⟨fun j hj ↦ ?_, hk₀_gt⟩
      by_contra hnot; exact not_le_of_gt hj
        (min'_le bad j (mem_filter.mpr ⟨mem_univ j, not_le.mp hnot⟩))
    have hm_pos_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    let δ' : ℝ := η / (m : ℝ); have hδ'0 : 0 < δ' := div_pos hη0 hm_pos_real
    have hδ'1 : δ' < 1 := (div_le_self hη0.le (Nat.one_le_cast.mpr hm_pos)).trans_lt hη1
    have hazuma_eq : azumaFactor δ' = lambdaParam m η := by
      rw [azumaFactor_def, lambdaParam_def]; congr 2; dsimp only [δ']
      field_simp [hm_pos_real.ne']
    have hB_le : ∀ k ∈ S_nl, P.real (B k) ≤ δ' := fun k _ ↦ by
      let A (j : Fin (n - 1)) (ω : Ω) : ℝ :=
        if T.InternalLt j k then T.exactPartialSum x j + f j ω else 0
      let C (j : Fin (n - 1)) : ℝ := if T.InternalLt j k then |T.exactPartialSum x j| + F j else 0
      have hA_meas (j : Fin (n - 1)) :
          StronglyMeasurable[roundoffFiltration d hd.stronglyMeasurable j.val] (A j) := by
        dsimp only [A, f]; split_ifs
        exacts [stronglyMeasurable_const.add
          (T.stronglyMeasurable_childError x hd.stronglyMeasurable j), stronglyMeasurable_const]
      have hC_nn (j : Fin (n - 1)) : 0 ≤ C j := by
        dsimp only [C]; split_ifs
        exacts [add_nonneg (abs_nonneg _) (T.childErrorBound_nonneg x m hu η j), le_rfl]
      refine (measureReal_mono ?_).trans
        (hd.measureReal_good_inter_abs_sum_gt_le hu hA_meas hC_nn hδ'0 hδ'1)
      rintro ω ⟨hprev, hgt⟩; refine ⟨fun j ↦ ?_, ?_⟩
      · dsimp only [A, C]; split_ifs with hjk
        exacts [(abs_add_le _ _).trans (add_le_add le_rfl (hprev j hjk.lt)), by simp]
      · have hsum_A : ∑ j : Fin (n - 1), A j ω * d j ω = f k ω := by
          dsimp only [A, f]; rw [T.childError_eq_sum_descendants, sum_filter]
          exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        have hsum_C : ∑ j : Fin (n - 1), C j ^ 2 =
            ∑ j : Fin (n - 1) with T.InternalLt j k, (|T.exactPartialSum x j| + F j) ^ 2 := by
          rw [sum_filter]; exact sum_congr rfl fun _ _ ↦ by dsimp [C]; split_ifs <;> simp
        rwa [hsum_A, show u * Real.sqrt (∑ j : Fin (n - 1), C j ^ 2) * azumaFactor δ' = F k by
          rw [hsum_C, hazuma_eq]; dsimp only [F]; rw [T.childErrorBound_eq]; ring]
    have hGc_le : P.real Gᶜ ≤ η := calc
      P.real Gᶜ ≤ P.real (⋃ k ∈ S_nl, B k) := measureReal_mono hGc_sub (measure_ne_top P _)
      _ ≤ ∑ k ∈ S_nl, P.real (B k) := probReal_biUnion_finset_le P S_nl B
      _ ≤ ∑ _ ∈ S_nl, δ' := sum_le_sum hB_le
      _ = η := by
        rw [sum_const, T.numNonLeafParentNodes_def.symm, nsmul_eq_mul,
          mul_div_cancel₀ η hm_pos_real.ne']
    change 1 - η ≤ P.real G; linarith [probReal_compl_eq_one_sub (μ := P) hG_meas]

/-! ### 4. Recurrence-based probabilistic forward-error bounds and first-order asymptotics -/

/-- **Recurrence-based probabilistic forward-error bound** holding with probability
`≥ 1 - (δ + η)`. -/
theorem measureReal_abs_forwardError_le_childErrorBound (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u η δ : ℝ} (hu : 0 ≤ u) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - η) (hd : IsMeanIndepRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      u * azumaFactor δ * Real.sqrt (∑ j : Fin (n - 1),
        (|T.exactPartialSum x j| +
          T.childErrorBound x T.numNonLeafParentNodes u η j) ^ 2)} := by
  let A (j : Fin (n - 1)) (ω : Ω) : ℝ :=
    T.exactPartialSum x j + T.childError x (fun i ↦ d i ω) j
  let C (j : Fin (n - 1)) : ℝ :=
    |T.exactPartialSum x j| + T.childErrorBound x T.numNonLeafParentNodes u η j
  have hA_meas (j : Fin (n - 1)) :
      StronglyMeasurable[roundoffFiltration d hd.stronglyMeasurable j.val] (A j) :=
    stronglyMeasurable_const.add (T.stronglyMeasurable_childError x hd.stronglyMeasurable j)
  have hC_nn (j : Fin (n - 1)) : 0 ≤ C j :=
    add_nonneg (abs_nonneg _) (T.childErrorBound_nonneg x _ hu η j)
  have hgood : 1 - η ≤ P.real {ω | ∀ j : Fin (n - 1), |A j ω| ≤ C j} :=
    (T.measureReal_forall_abs_childError_le x hu hη0 hη1 hd).trans
      (measureReal_mono fun ω hω j ↦ (abs_add_le _ _).trans (add_le_add le_rfl (hω j)))
  refine (hd.measureReal_abs_sum_le_of_good hu hA_meas hC_nn hδ0 (by linarith) hgood).trans
    (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [T.forwardError_eq_sum_childError]; exact hω.trans_eq (by ring)

/-- **Algorithm-independent recurrence-based probabilistic forward-error bound** with `n` in place
of `T.numNonLeafParentNodes`. -/
theorem measureReal_abs_forwardError_le_childErrorBound_univ (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u η δ : ℝ} (hu : 0 ≤ u) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - η) (hd : IsMeanIndepRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      u * azumaFactor δ * Real.sqrt (∑ j : Fin (n - 1),
        (|T.exactPartialSum x j| + T.childErrorBound x n u η j) ^ 2)} := by
  refine (T.measureReal_abs_forwardError_le_childErrorBound x hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine hω.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sum_le_sum fun j _ ↦ ?_))
    (mul_nonneg hu (azumaFactor_nonneg δ)))
  exact pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (T.childErrorBound_nonneg x _ hu η j))
    (add_le_add le_rfl (T.childErrorBound_mono_count x T.numNonLeafParentNodes_lt.le hu hη0 j)) 2

/-- **First-order $\mathcal{O}(u^2)$ asymptotic expansion of the recurrence bound** as
$u \to 0^+$. -/
theorem isBigO_childErrorBound_rhs_sub_firstOrder (T : CompTree n) (x : Fin n → ℝ) (η δ : ℝ) :
    (fun u : ℝ ↦ u * azumaFactor δ * Real.sqrt (∑ j : Fin (n - 1),
        (|T.exactPartialSum x j| + T.childErrorBound x n u η j) ^ 2) -
      u * azumaFactor δ * Real.sqrt (∑ k : Fin (n - 1), (T.exactPartialSum x k) ^ 2))
      =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  let S : ℝ := Real.sqrt (∑ k : Fin (n - 1), (T.exactPartialSum x k) ^ 2)
  let M : ℝ := lambdaParam n η * Real.sqrt (2 * (T.height : ℝ)) *
    Real.exp (lambdaParam n η ^ 2 * (T.height : ℝ)) * S
  refine FloatingPoint.isBigO_mul_sq_of_nonneg_of_le_one (C := azumaFactor δ * M)
    fun u hu0 hu1 ↦ ?_
  let R : ℝ := Real.sqrt
    (∑ j : Fin (n - 1), (|T.exactPartialSum x j| + T.childErrorBound x n u η j) ^ 2)
  have hS_le_R : S ≤ R := Real.sqrt_le_sqrt (sum_le_sum fun j _ ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
      (le_add_of_nonneg_right (T.childErrorBound_nonneg x n hu0 η j)) 2)
  have hphi_le : phiTree n T.height u η * S ≤ M * u := by
    have hexp : Real.exp (lambdaParam n η ^ 2 * (T.height : ℝ) * u ^ 2) ≤
        Real.exp (lambdaParam n η ^ 2 * (T.height : ℝ)) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (by nlinarith : u ^ 2 ≤ 1)
        (by positivity)).trans_eq (mul_one _))
    rw [phiTree_def]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp
      (mul_nonneg (mul_nonneg (lambdaParam_nonneg n η) (Real.sqrt_nonneg _)) hu0))
      (Real.sqrt_nonneg _)).trans_eq (by dsimp only [M]; ring)
  have hR_le : R - S ≤ M * u := by
    linarith [T.sqrt_sum_abs_add_childErrorBound_sq_le_phiTree x n hu0 η,
      show (1 + phiTree n T.height u η) * S = S + phiTree n T.height u η * S by ring]
  have hfac : 0 ≤ u * azumaFactor δ := mul_nonneg hu0 (azumaFactor_nonneg δ)
  have hdiff_nn : 0 ≤ u * azumaFactor δ * R - u * azumaFactor δ * S := by
    linarith [mul_le_mul_of_nonneg_left (show 0 ≤ R - S by linarith) hfac,
      show u * azumaFactor δ * (R - S) = u * azumaFactor δ * R - u * azumaFactor δ * S by ring]
  change |u * azumaFactor δ * R - u * azumaFactor δ * S| ≤ azumaFactor δ * M * u ^ 2
  rw [abs_of_nonneg hdiff_nn]
  linarith [mul_le_mul_of_nonneg_left hR_le hfac,
    show u * azumaFactor δ * (R - S) = u * azumaFactor δ * R - u * azumaFactor δ * S by ring,
    show u * azumaFactor δ * (M * u) = azumaFactor δ * M * u ^ 2 by ring]

/-! ### 5. Closed-form height-dependent probabilistic forward-error bounds -/

/-- **Binomial-sum probabilistic forward-error bound** holding with probability
`≥ 1 - (δ + η)`. -/
theorem measureReal_abs_forwardError_le_binomialSum (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u η δ : ℝ} (hu : 0 ≤ u) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - η) (hd : IsMeanIndepRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      u * azumaFactor δ * (∑ r ∈ Finset.range (T.height + 1),
        (lambdaParam T.numNonLeafParentNodes η * u) ^ r *
          Real.sqrt (Nat.choose T.height r : ℝ)) *
        Real.sqrt (∑ k : Fin (n - 1), (T.exactPartialSum x k) ^ 2)} := by
  refine (T.measureReal_abs_forwardError_le_childErrorBound x hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans ((mul_le_mul_of_nonneg_left
    (T.sqrt_sum_abs_add_childErrorBound_sq_le_binomialSum x T.numNonLeafParentNodes hu η)
    (mul_nonneg hu (azumaFactor_nonneg δ))).trans_eq (by ring))

/-- **Closed-form probabilistic forward-error bound (two-stage chain)** in terms of
`phiTree T.numNonLeafParentNodes T.height u η`. -/
theorem measureReal_abs_forwardError_le_phiTree_chain (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u η δ : ℝ} (hu : 0 ≤ u) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - η) (hd : IsMeanIndepRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
        u * azumaFactor δ * (1 + phiTree T.numNonLeafParentNodes T.height u η) *
          Real.sqrt (∑ k : Fin (n - 1), (T.exactPartialSum x k) ^ 2) ∧
      u * azumaFactor δ * (1 + phiTree T.numNonLeafParentNodes T.height u η) *
          Real.sqrt (∑ k : Fin (n - 1), (T.exactPartialSum x k) ^ 2) ≤
        u * Real.sqrt (T.height : ℝ) * azumaFactor δ *
          (1 + phiTree T.numNonLeafParentNodes T.height u η) * ∑ k : Fin n, |x k|} := by
  have hfac : 0 ≤ u * azumaFactor δ * (1 + phiTree T.numNonLeafParentNodes T.height u η) :=
    mul_nonneg (mul_nonneg hu (azumaFactor_nonneg δ))
      (add_nonneg zero_le_one (phiTree_nonneg _ _ hu η))
  refine (T.measureReal_abs_forwardError_le_childErrorBound x hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact ⟨hω.trans ((mul_le_mul_of_nonneg_left
    (T.sqrt_sum_abs_add_childErrorBound_sq_le_phiTree x T.numNonLeafParentNodes hu η)
    (mul_nonneg hu (azumaFactor_nonneg δ))).trans_eq (by ring)),
    (mul_le_mul_of_nonneg_left (T.sqrt_sum_sq_exactPartialSum_le x) hfac).trans_eq (by ring)⟩

/-- **Closed-form probabilistic forward-error bound in terms of exact partial sums**. -/
theorem measureReal_abs_forwardError_le_phiTree_partialSum (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u η δ : ℝ} (hu : 0 ≤ u) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - η) (hd : IsMeanIndepRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      u * azumaFactor δ * (1 + phiTree T.numNonLeafParentNodes T.height u η) *
        Real.sqrt (∑ k : Fin (n - 1), (T.exactPartialSum x k) ^ 2)} :=
  (T.measureReal_abs_forwardError_le_phiTree_chain x hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun _ hω ↦ hω.1)

/-- **Closed-form probabilistic forward-error bound in terms of tree height and inputs**. -/
theorem measureReal_abs_forwardError_le_phiTree_inputs (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u η δ : ℝ} (hu : 0 ≤ u) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - η) (hd : IsMeanIndepRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      u * Real.sqrt (T.height : ℝ) * azumaFactor δ *
        (1 + phiTree T.numNonLeafParentNodes T.height u η) * ∑ k : Fin n, |x k|} :=
  (T.measureReal_abs_forwardError_le_phiTree_chain x hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun _ hω ↦ hω.1.trans hω.2)

/-- **Algorithm-independent closed-form probabilistic forward-error bound (two-stage chain)** in
terms of `phiTree n T.height u η`. -/
theorem measureReal_abs_forwardError_le_phiTree_univ_chain (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u η δ : ℝ} (hu : 0 ≤ u) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - η) (hd : IsMeanIndepRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
        u * azumaFactor δ * (1 + phiTree n T.height u η) *
          Real.sqrt (∑ k : Fin (n - 1), (T.exactPartialSum x k) ^ 2) ∧
      u * azumaFactor δ * (1 + phiTree n T.height u η) *
          Real.sqrt (∑ k : Fin (n - 1), (T.exactPartialSum x k) ^ 2) ≤
        u * Real.sqrt (T.height : ℝ) * azumaFactor δ *
          (1 + phiTree n T.height u η) * ∑ k : Fin n, |x k|} := by
  have hfac : 0 ≤ u * azumaFactor δ * (1 + phiTree n T.height u η) :=
    mul_nonneg (mul_nonneg hu (azumaFactor_nonneg δ))
      (add_nonneg zero_le_one (phiTree_nonneg _ _ hu η))
  have hphi := phiTree_mono_count T.numNonLeafParentNodes_lt.le T.height hu hη0
  refine (T.measureReal_abs_forwardError_le_phiTree_partialSum x hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact ⟨hω.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hphi)
      (mul_nonneg hu (azumaFactor_nonneg δ))) (Real.sqrt_nonneg _)),
    (mul_le_mul_of_nonneg_left (T.sqrt_sum_sq_exactPartialSum_le x) hfac).trans_eq (by ring)⟩

/-- **Algorithm-independent closed-form probabilistic bound in terms of exact partial sums**. -/
theorem measureReal_abs_forwardError_le_phiTree_univ_partialSum (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u η δ : ℝ} (hu : 0 ≤ u) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - η) (hd : IsMeanIndepRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      u * azumaFactor δ * (1 + phiTree n T.height u η) *
        Real.sqrt (∑ k : Fin (n - 1), (T.exactPartialSum x k) ^ 2)} :=
  (T.measureReal_abs_forwardError_le_phiTree_univ_chain x hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun _ hω ↦ hω.1)

/-- **Algorithm-independent closed-form probabilistic bound in terms of tree height and
inputs**. -/
theorem measureReal_abs_forwardError_le_phiTree_univ_inputs (T : CompTree n) (x : Fin n → ℝ)
    {d : Fin (n - 1) → Ω → ℝ} {u η δ : ℝ} (hu : 0 ≤ u) (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - η) (hd : IsMeanIndepRoundoffSeq P d u) :
    1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
      u * Real.sqrt (T.height : ℝ) * azumaFactor δ *
        (1 + phiTree n T.height u η) * ∑ k : Fin n, |x k|} :=
  (T.measureReal_abs_forwardError_le_phiTree_univ_chain x hu hη0 hη1 hδ0 hδ1 hd).trans
    (measureReal_mono fun _ hω ↦ hω.1.trans hω.2)

end ProbTree

end CompTree

/-! ### 6. Intended-domain non-vacuity on `CompTree.pairwisePow2 2` -/

/-- **Intended-domain non-vacuity check on `CompTree.pairwisePow2 2` (`n = 4` inputs)**: positive
inputs `x i = i + 1`, `u = 1 / 16`, `η = 1 / 8`, and `δ = 1 / 4` on the Rademacher product space
jointly satisfy all hypotheses and both `\tilde{n}`-refined and universal `n` bounds. -/
theorem exists_pairwisePow2_two_tree_martingale_bounds :
    let T := CompTree.pairwisePow2 2
    let x : Fin (2 ^ 2) → ℝ := fun i ↦ (i.val : ℝ) + 1
    let u : ℝ := 1 / 16; let η : ℝ := 1 / 8; let δ : ℝ := 1 / 4
    T.height = 2 ∧ T.numNonLeafParentNodes = 1 ∧
      0 < ∑ k : Fin (2 ^ 2), |x k| ∧ 0 < 1 - (δ + η) ∧
      ∃ (P : Measure (Fin (2 ^ 2 - 1) → Bool)) (_ : IsProbabilityMeasure P)
        (d : Fin (2 ^ 2 - 1) → (Fin (2 ^ 2 - 1) → Bool) → ℝ),
        IsMeanIndepRoundoffSeq P d u ∧
        (∃ ω₁ ω₂ : Fin (2 ^ 2 - 1) → Bool, d ⟨0, by decide⟩ ω₁ ≠ d ⟨0, by decide⟩ ω₂) ∧
        1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
          u * Real.sqrt (T.height : ℝ) * azumaFactor δ *
            (1 + phiTree T.numNonLeafParentNodes T.height u η) * ∑ k : Fin (2 ^ 2), |x k|} ∧
        1 - (δ + η) ≤ P.real {ω | |T.forwardError x (fun j ↦ d j ω)| ≤
          u * Real.sqrt (T.height : ℝ) * azumaFactor δ *
            (1 + phiTree (2 ^ 2) T.height u η) * ∑ k : Fin (2 ^ 2), |x k|} := by
  intro T x u η δ
  have hnl : T.numNonLeafParentNodes = 1 := by
    rw [T.numNonLeafParentNodes_eq_sub, CompTree.numLeafPairNodes_pairwisePow2 (by decide)]
    decide
  have hx_pos : 0 < ∑ k : Fin (2 ^ 2), |x k| :=
    sum_pos (fun k _ ↦ abs_pos.mpr (by dsimp only [x]; positivity)) ⟨⟨0, by decide⟩, mem_univ _⟩
  obtain ⟨P, hP, d, hd, hne⟩ :=
    exists_nontrivial_meanIndepRoundoffSeq (m := 2 ^ 2 - 1) (by decide) (by norm_num [u] : 0 < u)
  exact ⟨CompTree.height_pairwisePow2 2, hnl, hx_pos, by norm_num [δ, η], P, hP, d, hd, hne,
    T.measureReal_abs_forwardError_le_phiTree_inputs x (by norm_num [u]) (by norm_num [η])
      (by norm_num [η]) (by norm_num [δ]) (by norm_num [δ, η]) hd,
    T.measureReal_abs_forwardError_le_phiTree_univ_inputs x (by norm_num [u]) (by norm_num [η])
      (by norm_num [η]) (by norm_num [δ]) (by norm_num [δ, η]) hd⟩

end Papers.arxiv_2203_15928

end
