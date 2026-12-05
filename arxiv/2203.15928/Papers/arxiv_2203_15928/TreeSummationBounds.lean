module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, Ilse C. F. Ipsen,
   "Precision-aware deterministic and probabilistic error bounds for floating point summation",
   arXiv:2203.15928v3, https://arxiv.org/abs/2203.15928, DOI:
   https://doi.org/10.1007/s00211-023-01370-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15928.TreeSummation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Error Bounds and Child-Error Recurrences for Tree Summation

This module proves the partial-sum norm inequalities, weighted height inequality, exact product and
child-error forward-error decompositions, first-order `O(u^2)` asymptotic expansion, deterministic
`(1 + u)^h h u ∑ |x_j|` rounding-error bounds, and the 8-input pairwise tree example under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_15928.CompTree.sum_abs_exactPartialSum_le`,
  `Papers.arxiv_2203_15928.CompTree.sqrt_sum_sq_exactPartialSum_le`:
  $\ell_1$ and $\ell_2$ bounds on exact partial sums in terms of tree height $h$.
- `Papers.arxiv_2203_15928.CompTree.weightedDepth`,
  `Papers.arxiv_2203_15928.CompTree.weightedHeight`,
  `Papers.arxiv_2203_15928.CompTree.weightedHeight_const`,
  `Papers.arxiv_2203_15928.CompTree.sqrt_sum_sq_mul_exactPartialSum_le`:
  mixed-precision weighted height $\tilde{h}$ and weighted Euclidean partial-sum bound.
- `Papers.arxiv_2203_15928.CompTree.forwardError_eq_sum_prod`,
  `Papers.arxiv_2203_15928.CompTree.isBigO_forwardError_sub_firstOrder`,
  `Papers.arxiv_2203_15928.CompTree.abs_forwardError_le_sum_prod`,
  `Papers.arxiv_2203_15928.CompTree.sum_prod_le_pow_height_mul_sum_abs`,
  `Papers.arxiv_2203_15928.CompTree.pow_height_mul_sum_abs_le_sum_inputs`,
  `Papers.arxiv_2203_15928.CompTree.abs_forwardError_le_pow_height`:
  first exact forward-error formula, first-order expansion, and deterministic height-based bounds.
- `Papers.arxiv_2203_15928.CompTree.childError`,
  `Papers.arxiv_2203_15928.CompTree.vertexForwardError_inr_eq_childError`,
  `Papers.arxiv_2203_15928.CompTree.childError_of_isLeafPairNode`,
  `Papers.arxiv_2203_15928.CompTree.childError_eq_sum_descendants`,
  `Papers.arxiv_2203_15928.CompTree.forwardError_eq_sum_childError`,
  `Papers.arxiv_2203_15928.pairwisePow2_three_childError_leaf`,
  `Papers.arxiv_2203_15928.pairwisePow2_three_forwardError`:
  child-error recurrence, second exact forward-error representation, and `n = 8` pairwise example.

## Source correspondence

- `main.tex`:
  - : `CompTree.sum_abs_exactPartialSum_le`,
    `CompTree.sqrt_sum_sq_exactPartialSum_le`.
  - , , :
    `CompTree.forwardError_eq_sum_prod`, `CompTree.isBigO_forwardError_sub_firstOrder`.
  - : `CompTree.abs_forwardError_le_sum_prod`,
    `CompTree.sum_prod_le_pow_height_mul_sum_abs`,
    `CompTree.pow_height_mul_sum_abs_le_sum_inputs`,
    `CompTree.abs_forwardError_le_pow_height`.
  - , , ,
    Example on `n = 8`: `CompTree.childError`, `CompTree.childError_of_isLeafPairNode`,
    `CompTree.childError_eq_sum_descendants`, `CompTree.forwardError_eq_sum_childError`,
    `pairwisePow2_three_childError_leaf`, `pairwisePow2_three_forwardError`.
- `mixedPrec.tex`:
  - : `CompTree.weightedDepth`, `CompTree.weightedHeight`,
    `CompTree.sqrt_sum_sq_mul_exactPartialSum_le`.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2203_15928

namespace CompTree

variable {n : ℕ}

/-! ### Partial-sum relations, weighted height, and deterministic error bounds -/

/-- Sum of `|s_k|` is bounded by `T.height * ∑ j, |x j|`. -/
theorem sum_abs_exactPartialSum_le (T : CompTree n) (x : Fin n → ℝ) :
    ∑ k : Fin (n - 1), |T.exactPartialSum x k| ≤ (T.height : ℝ) * ∑ j : Fin n, |x j| := by
  have hstep1 : ∑ k : Fin (n - 1), |T.exactPartialSum x k| ≤
      ∑ k : Fin (n - 1), ∑ j ∈ T.leafSet (Sum.inr k), |x j| :=
    Finset.sum_le_sum fun k _ ↦ by
      rw [exactPartialSum_eq_sum_leafSet]; exact Finset.abs_sum_le_sum_abs _ _
  have hswap : ∑ k : Fin (n - 1), ∑ j ∈ T.leafSet (Sum.inr k), |x j| =
      ∑ j : Fin n, ∑ k ∈ T.ancestorsFrom (Sum.inl j), |x j| := by
    simp only [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨k, j⟩ hkj
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_leafSet_iff,
        ancestorsFrom_inl_eq_strictAncestors, mem_strictAncestors, strictDescendant_iff] at hkj ⊢
      exact ⟨hkj, by simp⟩
    · rintro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ h
      cases h; rfl
    · rintro ⟨j, k⟩ hjk
      refine ⟨⟨k, j⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_leafSet_iff,
        ancestorsFrom_inl_eq_strictAncestors, mem_strictAncestors, strictDescendant_iff] at hjk ⊢
      exact hjk.1
  have hstep2 : ∑ j : Fin n, ∑ k ∈ T.ancestorsFrom (Sum.inl j), |x j| ≤
      (T.height : ℝ) * ∑ j : Fin n, |x j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (T.card_ancestorsFrom_inl_le_height j)) (abs_nonneg (x j))
  linarith

private theorem abs_exactPartialSum_le_sum_abs (T : CompTree n) (x : Fin n → ℝ)
    (k : Fin (n - 1)) : |T.exactPartialSum x k| ≤ ∑ j : Fin n, |x j| := by
  calc |T.exactPartialSum x k|
      ≤ ∑ j ∈ T.leafSet (Sum.inr k), |x j| := by
        rw [exactPartialSum_eq_sum_leafSet]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, |x j| := Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg (x j)

/-- Euclidean partial-sum norm bound: `√(∑ s_k²) ≤ √h * ∑ |x_j|`. -/
theorem sqrt_sum_sq_exactPartialSum_le (T : CompTree n) (x : Fin n → ℝ) :
    Real.sqrt (∑ k : Fin (n - 1), (T.exactPartialSum x k) ^ 2) ≤
      Real.sqrt (T.height : ℝ) * ∑ j : Fin n, |x j| := by
  set S : ℝ := ∑ j : Fin n, |x j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq : ∑ k : Fin (n - 1), (T.exactPartialSum x k) ^ 2 ≤ (T.height : ℝ) * S ^ 2 := by
    calc ∑ k : Fin (n - 1), (T.exactPartialSum x k) ^ 2
        = ∑ k : Fin (n - 1), |T.exactPartialSum x k| * |T.exactPartialSum x k| :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← sq_abs, sq]
      _ ≤ ∑ k : Fin (n - 1), S * |T.exactPartialSum x k| :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (T.abs_exactPartialSum_le_sum_abs x k) (abs_nonneg _)
      _ = S * ∑ k : Fin (n - 1), |T.exactPartialSum x k| := by rw [← Finset.mul_sum]
      _ ≤ S * ((T.height : ℝ) * S) := mul_le_mul_of_nonneg_left (T.sum_abs_exactPartialSum_le x) hS
      _ = (T.height : ℝ) * S ^ 2 := by ring
  calc Real.sqrt (∑ k : Fin (n - 1), (T.exactPartialSum x k) ^ 2)
      ≤ Real.sqrt ((T.height : ℝ) * S ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (T.height : ℝ) * Real.sqrt (S ^ 2) := Real.sqrt_mul (Nat.cast_nonneg _) _
    _ = Real.sqrt (T.height : ℝ) * S := by rw [Real.sqrt_sq hS]

/-- Weighted ancestor depth `\tilde{h}_v = ∑_{v ≺ ℓ} u_ℓ²` of vertex `v` for precisions `u`. -/
def weightedDepth (T : CompTree n) (u : Fin (n - 1) → ℝ) (v : TreeVertex n) : ℝ :=
  ∑ l ∈ T.strictAncestors v, u l ^ 2

theorem weightedDepth_def (T : CompTree n) (u : Fin (n - 1) → ℝ) (v : TreeVertex n) :
    T.weightedDepth u v = ∑ l ∈ T.strictAncestors v, u l ^ 2 := by rfl

/-- Weighted tree height `\tilde{h} = max_v ∑_{v ≺ ℓ} u_ℓ²` over all vertices `v`. -/
def weightedHeight (T : CompTree n) (u : Fin (n - 1) → ℝ) : ℝ :=
  Finset.univ.sup' ⟨T.root, Finset.mem_univ _⟩ (T.weightedDepth u)

theorem weightedHeight_def (T : CompTree n) (u : Fin (n - 1) → ℝ) :
    T.weightedHeight u = Finset.univ.sup' ⟨T.root, Finset.mem_univ _⟩ (T.weightedDepth u) := by rfl

theorem weightedDepth_le_weightedHeight (T : CompTree n) (u : Fin (n - 1) → ℝ)
    (v : TreeVertex n) : T.weightedDepth u v ≤ T.weightedHeight u :=
  Finset.le_sup' (T.weightedDepth u) (Finset.mem_univ v)

theorem weightedHeight_nonneg (T : CompTree n) (u : Fin (n - 1) → ℝ) :
    0 ≤ T.weightedHeight u :=
  le_trans (by simp [weightedDepth]) (T.weightedDepth_le_weightedHeight u T.root)

/-- In uniform precision `u ≡ u₀`, `weightedHeight` reduces to `T.height * u₀ ^ 2`. -/
@[simp]
theorem weightedHeight_const (T : CompTree n) (u₀ : ℝ) :
    T.weightedHeight (fun _ ↦ u₀) = (T.height : ℝ) * u₀ ^ 2 := by
  apply le_antisymm
  · rw [weightedHeight_def]
    refine Finset.sup'_le _ _ fun v _ ↦ ?_
    rw [weightedDepth_def, Finset.sum_const, nsmul_eq_mul]
    have hcard : (T.strictAncestors v).card ≤ T.height := by
      have := T.card_strictAncestors_add_nodeHeight_le_height v; omega
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg u₀)
  · obtain ⟨i, hi⟩ := T.exists_leaf_card_strictAncestors_eq_height
    calc (T.height : ℝ) * u₀ ^ 2
        = T.weightedDepth (fun _ ↦ u₀) (Sum.inl i) := by
          rw [weightedDepth_def, Finset.sum_const, nsmul_eq_mul, hi]
      _ ≤ T.weightedHeight (fun _ ↦ u₀) := T.weightedDepth_le_weightedHeight _ (Sum.inl i)

/-- Weighted partial-sum bound: `√(∑ (u_k * s_k)²) ≤ √(\tilde{h}) * ∑ |x_j|`. -/
theorem sqrt_sum_sq_mul_exactPartialSum_le (T : CompTree n) (u : Fin (n - 1) → ℝ)
    (x : Fin n → ℝ) :
    Real.sqrt (∑ k : Fin (n - 1), (u k * T.exactPartialSum x k) ^ 2) ≤
      Real.sqrt (T.weightedHeight u) * ∑ j : Fin n, |x j| := by
  set S : ℝ := ∑ j : Fin n, |x j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsum_w : ∑ k : Fin (n - 1), u k ^ 2 * |T.exactPartialSum x k| ≤ T.weightedHeight u * S := by
    have h1 : ∑ k : Fin (n - 1), u k ^ 2 * |T.exactPartialSum x k| ≤
        ∑ k : Fin (n - 1), ∑ j ∈ T.leafSet (Sum.inr k), u k ^ 2 * |x j| :=
      Finset.sum_le_sum fun k _ ↦ by
        rw [exactPartialSum_eq_sum_leafSet, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg (u k))
    have hswap : ∑ k : Fin (n - 1), ∑ j ∈ T.leafSet (Sum.inr k), u k ^ 2 * |x j| =
        ∑ j : Fin n, ∑ k ∈ T.strictAncestors (Sum.inl j), u k ^ 2 * |x j| := by
      simp only [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · rintro ⟨k, j⟩ hkj
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_leafSet_iff,
          mem_strictAncestors, strictDescendant_iff] at hkj ⊢
        exact ⟨hkj, by simp⟩
      · rintro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ h
        cases h; rfl
      · rintro ⟨j, k⟩ hjk
        refine ⟨⟨k, j⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_leafSet_iff,
          mem_strictAncestors, strictDescendant_iff] at hjk ⊢
        exact hjk.1
    have h2 : ∑ j : Fin n, ∑ k ∈ T.strictAncestors (Sum.inl j), u k ^ 2 * |x j| ≤
        T.weightedHeight u * S := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Finset.sum_mul, ← weightedDepth_def]
      exact mul_le_mul_of_nonneg_right (T.weightedDepth_le_weightedHeight u (Sum.inl j))
        (abs_nonneg (x j))
    linarith
  have hsq : ∑ k : Fin (n - 1), (u k * T.exactPartialSum x k) ^ 2 ≤ T.weightedHeight u * S ^ 2 := by
    calc ∑ k : Fin (n - 1), (u k * T.exactPartialSum x k) ^ 2
        = ∑ k : Fin (n - 1), |T.exactPartialSum x k| * (u k ^ 2 * |T.exactPartialSum x k|) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, ← sq_abs (T.exactPartialSum x k)]; ring
      _ ≤ ∑ k : Fin (n - 1), S * (u k ^ 2 * |T.exactPartialSum x k|) :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (T.abs_exactPartialSum_le_sum_abs x k)
              (mul_nonneg (sq_nonneg _) (abs_nonneg _))
      _ = S * ∑ k : Fin (n - 1), u k ^ 2 * |T.exactPartialSum x k| := by rw [← Finset.mul_sum]
      _ ≤ S * (T.weightedHeight u * S) := mul_le_mul_of_nonneg_left hsum_w hS
      _ = T.weightedHeight u * S ^ 2 := by ring
  calc Real.sqrt (∑ k : Fin (n - 1), (u k * T.exactPartialSum x k) ^ 2)
      ≤ Real.sqrt (T.weightedHeight u * S ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (T.weightedHeight u) * Real.sqrt (S ^ 2) :=
        Real.sqrt_mul (T.weightedHeight_nonneg u) _
    _ = Real.sqrt (T.weightedHeight u) * S := by rw [Real.sqrt_sq hS]

private theorem vertexForwardError_eq_sum_prod (T : CompTree n) (x : Fin n → ℝ)
    (δ : Fin (n - 1) → ℝ) :
    ∀ v : TreeVertex n,
      T.vertexForwardError x δ v =
        ∑ k : Fin (n - 1) with T.DescendantEq (Sum.inr k) v,
          T.exactPartialSum x k * δ k *
            ∏ j ∈ (T.strictAncestors (Sum.inr k)).filter (fun j ↦ T.DescendantEq (Sum.inr j) v),
              (1 + δ j)
  | Sum.inl i => by
    rw [vertexForwardError_inl]; symm; apply Finset.sum_eq_zero; intro k hk; simp at hk
  | Sum.inr m => by
    have step_err : T.vertexForwardError x δ (Sum.inr m) =
        (T.vertexForwardError x δ (T.leftChild m) + T.vertexForwardError x δ (T.rightChild m)) *
          (1 + δ m) + T.exactPartialSum x m * δ m :=
      T.vertexForwardError_inr x δ m
    rw [step_err, T.vertexForwardError_eq_sum_prod x δ (T.leftChild m),
      T.vertexForwardError_eq_sum_prod x δ (T.rightChild m)]
    set SL := Finset.univ.filter (fun k ↦ T.DescendantEq (Sum.inr k) (T.leftChild m))
    set SR := Finset.univ.filter (fun k ↦ T.DescendantEq (Sum.inr k) (T.rightChild m))
    set SM := Finset.univ.filter (fun k ↦ T.DescendantEq (Sum.inr k) (Sum.inr m))
    have hdisjLR : Disjoint SL SR := by
      rw [Finset.disjoint_left]; intro k hkL hkR
      exact T.not_descendantEq_left_and_right m (Sum.inr k)
        (Finset.mem_filter.mp hkL).2 (Finset.mem_filter.mp hkR).2
    have hm_notL : m ∉ SL := fun hmL ↦
      not_lt_of_ge (vertexRank_le_of_descendantEq (Finset.mem_filter.mp hmL).2)
        (T.vertexRank_leftChild_lt m)
    have hm_notR : m ∉ SR := fun hmR ↦
      not_lt_of_ge (vertexRank_le_of_descendantEq (Finset.mem_filter.mp hmR).2)
        (T.vertexRank_rightChild_lt m)
    have hSM : SM = insert m (SL ∪ SR) := by
      ext k; simp only [SM, SL, SR, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_union, T.descendantEq_inr (Sum.inr k) m, Sum.inr.injEq]
    have hm_prod : (T.strictAncestors (Sum.inr m)).filter
        (fun j ↦ T.DescendantEq (Sum.inr j) (Sum.inr m)) = ∅ := by
      ext j
      simp only [Finset.mem_filter, mem_strictAncestors, Finset.notMem_empty, iff_false, not_and]
      intro hmj hjm
      rw [strictDescendant_iff] at hmj
      exact hmj.2 (T.descendantEq_antisymm hmj.1 hjm)
    have child_filter : ∀ (b : Bool) (k : Fin (n - 1)),
        T.DescendantEq (Sum.inr k) (T.childSlot m b) →
        (T.strictAncestors (Sum.inr k)).filter
          (fun j ↦ T.DescendantEq (Sum.inr j) (Sum.inr m)) =
        insert m ((T.strictAncestors (Sum.inr k)).filter
          (fun j ↦ T.DescendantEq (Sum.inr j) (T.childSlot m b))) := by
      intro b k hk_child
      have hkm : T.StrictDescendant (Sum.inr k) (Sum.inr m) := by
        rw [strictDescendant_iff]
        refine ⟨T.descendantEq_trans hk_child ?_, fun h ↦ ?_⟩
        · have hs := T.strictDescendant_childSlot m b
          rw [strictDescendant_iff] at hs; exact hs.1
        · have hr1 := vertexRank_le_of_descendantEq hk_child; rw [h] at hr1
          exact not_lt_of_ge hr1 (T.vertexRank_childSlot_lt m b)
      ext j
      simp only [Finset.mem_filter, mem_strictAncestors, Finset.mem_insert]
      refine ⟨fun ⟨hkj, hjm⟩ ↦ ?_, ?_⟩
      · rcases (T.descendantEq_inr (Sum.inr j) m).mp hjm with hjm_eq | hjL | hjR
        · exact Or.inl (Sum.inr.inj hjm_eq)
        · cases b
          · rw [strictDescendant_iff] at hkj
            rw [childSlot_false] at hk_child
            exact False.elim (T.not_descendantEq_left_and_right m (Sum.inr k)
              (T.descendantEq_trans hkj.1 hjL) hk_child)
          · rw [childSlot_true]; exact Or.inr ⟨hkj, hjL⟩
        · cases b
          · rw [childSlot_false]; exact Or.inr ⟨hkj, hjR⟩
          · rw [strictDescendant_iff] at hkj
            rw [childSlot_true] at hk_child
            exact False.elim (T.not_descendantEq_left_and_right m (Sum.inr k)
              hk_child (T.descendantEq_trans hkj.1 hjR))
      · rintro (rfl | ⟨hkj, hj_child⟩)
        · exact ⟨hkm, T.descendantEq_refl _⟩
        · have hs := T.strictDescendant_childSlot m b
          rw [strictDescendant_iff] at hs
          exact ⟨hkj, T.descendantEq_trans hj_child hs.1⟩
    have hm_not_child : ∀ (b : Bool) (k : Fin (n - 1)),
        m ∉ (T.strictAncestors (Sum.inr k)).filter
          (fun j ↦ T.DescendantEq (Sum.inr j) (T.childSlot m b)) := fun b _ hmem ↦
      not_lt_of_ge (vertexRank_le_of_descendantEq (Finset.mem_filter.mp hmem).2)
        (T.vertexRank_childSlot_lt m b)
    rw [hSM, Finset.sum_insert (Finset.notMem_union.mpr ⟨hm_notL, hm_notR⟩),
      Finset.sum_union hdisjLR, hm_prod, Finset.prod_empty, mul_one, add_mul, Finset.sum_mul,
      Finset.sum_mul]
    have hL_eq : ∑ k ∈ SL, T.exactPartialSum x k * δ k *
          (∏ j ∈ (T.strictAncestors (Sum.inr k)).filter
            (fun j ↦ T.DescendantEq (Sum.inr j) (T.leftChild m)), (1 + δ j)) * (1 + δ m) =
        ∑ k ∈ SL, T.exactPartialSum x k * δ k *
          ∏ j ∈ (T.strictAncestors (Sum.inr k)).filter
            (fun j ↦ T.DescendantEq (Sum.inr j) (Sum.inr m)), (1 + δ j) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : T.DescendantEq (Sum.inr k) (T.childSlot m true) := by
        rw [childSlot_true]; exact (Finset.mem_filter.mp hk).2
      rw [child_filter true k hk', Finset.prod_insert (hm_not_child true k), childSlot_true]
      ring
    have hR_eq : ∑ k ∈ SR, T.exactPartialSum x k * δ k *
          (∏ j ∈ (T.strictAncestors (Sum.inr k)).filter
            (fun j ↦ T.DescendantEq (Sum.inr j) (T.rightChild m)), (1 + δ j)) * (1 + δ m) =
        ∑ k ∈ SR, T.exactPartialSum x k * δ k *
          ∏ j ∈ (T.strictAncestors (Sum.inr k)).filter
            (fun j ↦ T.DescendantEq (Sum.inr j) (Sum.inr m)), (1 + δ j) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : T.DescendantEq (Sum.inr k) (T.childSlot m false) := by
        rw [childSlot_false]; exact (Finset.mem_filter.mp hk).2
      rw [child_filter false k hk', Finset.prod_insert (hm_not_child false k), childSlot_false]
      ring
    rw [hL_eq, hR_eq]; ring
termination_by v => vertexRank v
decreasing_by
  · exact T.vertexRank_leftChild_lt m
  · exact T.vertexRank_rightChild_lt m

/-- First explicit forward-error expression: `e_n = ∑ k, s_k δ_k ∏_{k ≺ j} (1 + δ_j)`. -/
theorem forwardError_eq_sum_prod (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) :
    T.forwardError x δ =
      ∑ k : Fin (n - 1), T.exactPartialSum x k * δ k *
        ∏ j ∈ T.strictAncestors (Sum.inr k), (1 + δ j) := by
  rw [T.forwardError_eq_vertexForwardError_root x δ, T.vertexForwardError_eq_sum_prod x δ T.root]
  have huniv : Finset.univ.filter (fun k : Fin (n - 1) ↦ T.DescendantEq (Sum.inr k) T.root) =
      Finset.univ := by ext k; simp [T.descendantEq_root (Sum.inr k)]
  rw [huniv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt : (T.strictAncestors (Sum.inr k)).filter
      (fun j ↦ T.DescendantEq (Sum.inr j) T.root) = T.strictAncestors (Sum.inr k) := by
    ext j; simp [T.descendantEq_root (Sum.inr j)]
  rw [hfilt]

/-- First-order asymptotic expansion `e_n - ∑ k, s_k δ_k = O(u^2)` as `u → 0⁺`. -/
theorem isBigO_forwardError_sub_firstOrder (T : CompTree n) (x : Fin n → ℝ)
    (δ : ℝ → Fin (n - 1) → ℝ) (hδ : ∀ u : ℝ, 0 ≤ u → ∀ k : Fin (n - 1), |δ u k| ≤ u) :
    (fun u ↦ T.forwardError x (δ u) - ∑ k : Fin (n - 1), T.exactPartialSum x k * δ u k)
      =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  set K : ℝ := (T.height : ℝ) + FloatingPoint.binomQuadCoeff T.height 1
  refine FloatingPoint.isBigO_mul_sq_of_nonneg_of_le_one
    (C := K * ∑ k : Fin (n - 1), |T.exactPartialSum x k|) fun u hu hu1 ↦ ?_
  have hdiff : T.forwardError x (δ u) - ∑ k : Fin (n - 1), T.exactPartialSum x k * δ u k =
      ∑ k : Fin (n - 1), T.exactPartialSum x k * δ u k *
        ((∏ j ∈ T.strictAncestors (Sum.inr k), (1 + δ u j)) - 1) := by
    rw [T.forwardError_eq_sum_prod, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiff]
  have hpow_le : ∀ k : Fin (n - 1),
      |(∏ j ∈ T.strictAncestors (Sum.inr k), (1 + δ u j)) - 1| ≤ K * u := by
    intro k
    have hprod := FloatingPoint.abs_prod_one_add_sub_one_le (T.strictAncestors (Sum.inr k)) (δ u)
      hu (fun j _ ↦ hδ u hu j)
    have hmono : (1 + u) ^ (T.strictAncestors (Sum.inr k)).card - 1 ≤ (1 + u) ^ T.height - 1 := by
      linarith [pow_le_pow_right₀ (by linarith : 1 ≤ 1 + u)
        (T.card_strictAncestors_inr_le_height k)]
    have hexp : (1 + u) ^ T.height - 1 =
        (T.height : ℝ) * u + FloatingPoint.binomQuadCoeff T.height u * u ^ 2 := by
      rw [FloatingPoint.one_add_pow_sub_one_eq_add_binomQuadRem,
        FloatingPoint.binomQuadRem_eq_binomQuadCoeff_mul_sq]
    have hc_mono := FloatingPoint.binomQuadCoeff_mono_right T.height hu hu1
    have hc_nn := FloatingPoint.binomQuadCoeff_nonneg T.height (by norm_num : (0 : ℝ) ≤ 1)
    have hcu : FloatingPoint.binomQuadCoeff T.height u * u ^ 2 ≤
        FloatingPoint.binomQuadCoeff T.height 1 * u :=
      le_trans (mul_le_mul_of_nonneg_right hc_mono (sq_nonneg u))
        (mul_le_mul_of_nonneg_left (by nlinarith : u ^ 2 ≤ u) hc_nn)
    have hKu : (T.height : ℝ) * u + FloatingPoint.binomQuadCoeff T.height 1 * u = K * u := by
      simp only [K]; ring
    linarith
  calc |∑ k : Fin (n - 1), T.exactPartialSum x k * δ u k *
        ((∏ j ∈ T.strictAncestors (Sum.inr k), (1 + δ u j)) - 1)|
      ≤ ∑ k : Fin (n - 1), |T.exactPartialSum x k * δ u k *
          ((∏ j ∈ T.strictAncestors (Sum.inr k), (1 + δ u j)) - 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin (n - 1), |T.exactPartialSum x k| * |δ u k| *
          |(∏ j ∈ T.strictAncestors (Sum.inr k), (1 + δ u j)) - 1| :=
        Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_mul]
    _ ≤ ∑ k : Fin (n - 1), |T.exactPartialSum x k| * u * (K * u) :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul (mul_le_mul_of_nonneg_left (hδ u hu k) (abs_nonneg _)) (hpow_le k)
            (abs_nonneg _) (mul_nonneg (abs_nonneg _) hu)
    _ = K * (∑ k : Fin (n - 1), |T.exactPartialSum x k|) * u ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- First deterministic inequality: `|e_n| ≤ ∑ k, |s_k| |δ_k| ∏_{k ≺ j} |1 + δ_j|`. -/
theorem abs_forwardError_le_sum_prod (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) :
    |T.forwardError x δ| ≤
      ∑ k : Fin (n - 1), |T.exactPartialSum x k| * |δ k| *
        ∏ j ∈ T.strictAncestors (Sum.inr k), |1 + δ j| := by
  rw [T.forwardError_eq_sum_prod]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
  exact Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_mul, Finset.abs_prod]

/-- Second deterministic inequality:
`∑ k, |s_k| |δ_k| ∏_{k ≺ j} |1 + δ_j| ≤ (1 + u)^h * u * ∑ k, |s_k|`. -/
theorem sum_prod_le_pow_height_mul_sum_abs (T : CompTree n) (x : Fin n → ℝ)
    (δ : Fin (n - 1) → ℝ) {u : ℝ} (hu : 0 ≤ u) (hδ : ∀ k : Fin (n - 1), |δ k| ≤ u) :
    ∑ k : Fin (n - 1), |T.exactPartialSum x k| * |δ k| *
        (∏ j ∈ T.strictAncestors (Sum.inr k), |1 + δ j|) ≤
      (1 + u) ^ T.height * u * ∑ k : Fin (n - 1), |T.exactPartialSum x k| := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hprod : ∏ j ∈ T.strictAncestors (Sum.inr k), |1 + δ j| ≤ (1 + u) ^ T.height := by
    rw [← Finset.abs_prod]
    exact le_trans (FloatingPoint.abs_prod_one_add_le _ δ hu (fun j _ ↦ hδ j))
      (pow_le_pow_right₀ (by linarith) (T.card_strictAncestors_inr_le_height k))
  have h1 : |T.exactPartialSum x k| * |δ k| ≤ |T.exactPartialSum x k| * u :=
    mul_le_mul_of_nonneg_left (hδ k) (abs_nonneg (T.exactPartialSum x k))
  have h2 : |T.exactPartialSum x k| * |δ k| *
        (∏ j ∈ T.strictAncestors (Sum.inr k), |1 + δ j|) ≤
      |T.exactPartialSum x k| * u * (1 + u) ^ T.height :=
    mul_le_mul h1 hprod (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_nonneg (abs_nonneg (T.exactPartialSum x k)) hu)
  linarith

/-- Third deterministic inequality:
`(1 + u)^h * u * ∑ k, |s_k| ≤ (1 + u)^h * h * u * ∑ j, |x_j|`. -/
theorem pow_height_mul_sum_abs_le_sum_inputs (T : CompTree n) (x : Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) :
    (1 + u) ^ T.height * u * ∑ k : Fin (n - 1), |T.exactPartialSum x k| ≤
      (1 + u) ^ T.height * (T.height : ℝ) * u * ∑ j : Fin n, |x j| := by
  have hfac : 0 ≤ (1 + u) ^ T.height * u := mul_nonneg (pow_nonneg (by linarith) _) hu
  linarith [mul_le_mul_of_nonneg_left (T.sum_abs_exactPartialSum_le x) hfac]

/-- Combined deterministic forward-error bound `|e_n| ≤ (1 + u)^h * h * u * ∑ j, |x_j|`. -/
theorem abs_forwardError_le_pow_height (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hδ : ∀ k : Fin (n - 1), |δ k| ≤ u) :
    |T.forwardError x δ| ≤ (1 + u) ^ T.height * (T.height : ℝ) * u * ∑ j : Fin n, |x j| :=
  le_trans (T.abs_forwardError_le_sum_prod x δ)
    (le_trans (T.sum_prod_le_pow_height_mul_sum_abs x δ hu hδ)
      (T.pow_height_mul_sum_abs_le_sum_inputs x hu))

/-! ### Child-error recurrence and Example on `n = 8` -/

/-- Child-error `f_k = e_{\mathrm{left}(k)} + e_{\mathrm{right}(k)}` at internal node `k`. -/
def childError (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) (k : Fin (n - 1)) : ℝ :=
  T.vertexForwardError x δ (T.leftChild k) + T.vertexForwardError x δ (T.rightChild k)

theorem childError_def (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (k : Fin (n - 1)) :
    T.childError x δ k =
      T.vertexForwardError x δ (T.leftChild k) + T.vertexForwardError x δ (T.rightChild k) := by
  rfl

/-- Local parent-error identity `e_k = f_k + (s_k + f_k) * δ_k`. -/
theorem vertexForwardError_inr_eq_childError (T : CompTree n) (x : Fin n → ℝ)
    (δ : Fin (n - 1) → ℝ) (k : Fin (n - 1)) :
    T.vertexForwardError x δ (Sum.inr k) =
      T.childError x δ k + (T.exactPartialSum x k + T.childError x δ k) * δ k := by
  rw [T.vertexForwardError_inr x δ k, childError_def]
  ring

/-- For any leaf-pair node `k`, the child-error `f_k` vanishes. -/
theorem childError_of_isLeafPairNode (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    {k : Fin (n - 1)} (hk : T.IsLeafPairNode k) : T.childError x δ k = 0 := by
  rw [isLeafPairNode_def] at hk
  rcases hk with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  rw [childError_def, hi, hj, vertexForwardError_inl, vertexForwardError_inl, add_zero]

private theorem vertexForwardError_eq_sum_descendantEq (T : CompTree n) (x : Fin n → ℝ)
    (δ : Fin (n - 1) → ℝ) :
    ∀ v : TreeVertex n,
      T.vertexForwardError x δ v =
        ∑ j : Fin (n - 1) with T.DescendantEq (Sum.inr j) v,
          (T.exactPartialSum x j + T.childError x δ j) * δ j
  | Sum.inl i => by
    rw [vertexForwardError_inl]; symm; apply Finset.sum_eq_zero; intro j hj; simp at hj
  | Sum.inr k => by
    rw [T.vertexForwardError_inr_eq_childError x δ k]
    set SL := Finset.univ.filter (fun j ↦ T.DescendantEq (Sum.inr j) (T.leftChild k))
    set SR := Finset.univ.filter (fun j ↦ T.DescendantEq (Sum.inr j) (T.rightChild k))
    set SK := Finset.univ.filter (fun j ↦ T.DescendantEq (Sum.inr j) (Sum.inr k))
    have hdisj : Disjoint SL SR := by
      rw [Finset.disjoint_left]; intro j hjL hjR
      exact T.not_descendantEq_left_and_right k (Sum.inr j)
        (Finset.mem_filter.mp hjL).2 (Finset.mem_filter.mp hjR).2
    have hk_notL : k ∉ SL := fun hkL ↦
      not_lt_of_ge (vertexRank_le_of_descendantEq (Finset.mem_filter.mp hkL).2)
        (T.vertexRank_leftChild_lt k)
    have hk_notR : k ∉ SR := fun hkR ↦
      not_lt_of_ge (vertexRank_le_of_descendantEq (Finset.mem_filter.mp hkR).2)
        (T.vertexRank_rightChild_lt k)
    have hSK : SK = insert k (SL ∪ SR) := by
      ext j; simp only [SK, SL, SR, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_union, T.descendantEq_inr (Sum.inr j) k, Sum.inr.injEq]
    have hchild_sum : T.childError x δ k =
        (∑ j ∈ SL, (T.exactPartialSum x j + T.childError x δ j) * δ j) +
          ∑ j ∈ SR, (T.exactPartialSum x j + T.childError x δ j) * δ j := by
      rw [childError_def, T.vertexForwardError_eq_sum_descendantEq x δ (T.leftChild k),
        T.vertexForwardError_eq_sum_descendantEq x δ (T.rightChild k)]
    rw [hSK, Finset.sum_insert (Finset.notMem_union.mpr ⟨hk_notL, hk_notR⟩),
      Finset.sum_union hdisj, ← hchild_sum]; ring
termination_by v => vertexRank v
decreasing_by
  · exact T.vertexRank_leftChild_lt k
  · exact T.vertexRank_rightChild_lt k

/-- Child-error recurrence: `f_k = ∑_{j ≺ k} (s_j + f_j) * δ_j`. -/
theorem childError_eq_sum_descendants (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (k : Fin (n - 1)) :
    T.childError x δ k =
      ∑ j : Fin (n - 1) with T.InternalLt j k,
        (T.exactPartialSum x j + T.childError x δ j) * δ j := by
  rw [childError_def, T.vertexForwardError_eq_sum_descendantEq x δ (T.leftChild k),
    T.vertexForwardError_eq_sum_descendantEq x δ (T.rightChild k)]
  set SL := Finset.univ.filter (fun j ↦ T.DescendantEq (Sum.inr j) (T.leftChild k))
  set SR := Finset.univ.filter (fun j ↦ T.DescendantEq (Sum.inr j) (T.rightChild k))
  have hdisj : Disjoint SL SR := by
    rw [Finset.disjoint_left]; intro j hjL hjR
    exact T.not_descendantEq_left_and_right k (Sum.inr j)
      (Finset.mem_filter.mp hjL).2 (Finset.mem_filter.mp hjR).2
  have hunion : SL ∪ SR = Finset.univ.filter (fun j ↦ T.InternalLt j k) := by
    ext j; simp only [SL, SR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      internalLt_def, T.strictDescendant_inr (Sum.inr j) k]
  rw [← Finset.sum_union hdisj, hunion]

/-- Second explicit forward-error expression: `e_n = ∑ j, (s_j + f_j) * δ_j`. -/
theorem forwardError_eq_sum_childError (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) :
    T.forwardError x δ =
      ∑ j : Fin (n - 1), (T.exactPartialSum x j + T.childError x δ j) * δ j := by
  rw [T.forwardError_eq_vertexForwardError_root x δ,
    T.vertexForwardError_eq_sum_descendantEq x δ T.root]
  have huniv : Finset.univ.filter (fun j : Fin (n - 1) ↦ T.DescendantEq (Sum.inr j) T.root) =
      Finset.univ := by ext j; simp [T.descendantEq_root (Sum.inr j)]
  rw [huniv]

end CompTree

/-! ### Pairwise tree example on `n = 8` inputs (`m = 3`) -/

/-- On `pairwisePow2 3` (`n = 8` inputs), the four bottom internal nodes `0, 1, 2, 3` (`s_2..s_5`)
have zero child-errors `f_k = 0`. -/
theorem pairwisePow2_three_childError_leaf (x : Fin 8 → ℝ) (δ : Fin 7 → ℝ)
    {k : Fin 7} (hk : k.val < 4) :
    (CompTree.pairwisePow2 3).childError x δ k = 0 :=
  (CompTree.pairwisePow2 3).childError_of_isLeafPairNode x δ
    ((CompTree.isLeafPairNode_pairwisePow2_iff (m := 3) k).mpr hk)

/-- Three-level expansion of `childError` and `forwardError` on `pairwisePow2 3` (`n = 8` inputs):
`f_4 = s_0 δ_0 + s_1 δ_1`, `f_5 = s_2 δ_2 + s_3 δ_3`,
`f_6 = f_4 + f_5 + (s_4 + f_4) δ_4 + (s_5 + f_5) δ_5`, and `e_8 = f_6 + (s_6 + f_6) δ_6`. -/
theorem pairwisePow2_three_forwardError (x : Fin 8 → ℝ) (δ : Fin 7 → ℝ) :
    let T := CompTree.pairwisePow2 3
    let s : Fin 7 → ℝ := T.exactPartialSum x
    let f : Fin 7 → ℝ := T.childError x δ
    f 4 = s 0 * δ 0 + s 1 * δ 1 ∧
      f 5 = s 2 * δ 2 + s 3 * δ 3 ∧
      f 6 = f 4 + f 5 + (s 4 + f 4) * δ 4 + (s 5 + f 5) * δ 5 ∧
      T.forwardError x δ = f 6 + (s 6 + f 6) * δ 6 := by
  intro T s f
  have hf0 : f 0 = 0 := pairwisePow2_three_childError_leaf x δ (k := 0) (by decide)
  have hf1 : f 1 = 0 := pairwisePow2_three_childError_leaf x δ (k := 1) (by decide)
  have hf2 : f 2 = 0 := pairwisePow2_three_childError_leaf x δ (k := 2) (by decide)
  have hf3 : f 3 = 0 := pairwisePow2_three_childError_leaf x δ (k := 3) (by decide)
  have hL4 : T.leftChild (4 : Fin 7) = Sum.inr (0 : Fin 7) := by
    simpa [Fin.ext_iff] using CompTree.pairwisePow2_leftChild_of_ge (m := 3) (4 : Fin 7) (by decide)
  have hR4 : T.rightChild (4 : Fin 7) = Sum.inr (1 : Fin 7) := by
    simpa [Fin.ext_iff] using
      CompTree.pairwisePow2_rightChild_of_ge (m := 3) (4 : Fin 7) (by decide)
  have hL5 : T.leftChild (5 : Fin 7) = Sum.inr (2 : Fin 7) := by
    simpa [Fin.ext_iff] using CompTree.pairwisePow2_leftChild_of_ge (m := 3) (5 : Fin 7) (by decide)
  have hR5 : T.rightChild (5 : Fin 7) = Sum.inr (3 : Fin 7) := by
    simpa [Fin.ext_iff] using
      CompTree.pairwisePow2_rightChild_of_ge (m := 3) (5 : Fin 7) (by decide)
  have hL6 : T.leftChild (6 : Fin 7) = Sum.inr (4 : Fin 7) := by
    simpa [Fin.ext_iff] using CompTree.pairwisePow2_leftChild_of_ge (m := 3) (6 : Fin 7) (by decide)
  have hR6 : T.rightChild (6 : Fin 7) = Sum.inr (5 : Fin 7) := by
    simpa [Fin.ext_iff] using
      CompTree.pairwisePow2_rightChild_of_ge (m := 3) (6 : Fin 7) (by decide)
  have hf4 : f 4 = s 0 * δ 0 + s 1 * δ 1 := by
    change T.childError x δ (4 : Fin 7) = _
    rw [T.childError_def, hL4, hR4, T.vertexForwardError_inr_eq_childError x δ (0 : Fin 7),
      T.vertexForwardError_inr_eq_childError x δ (1 : Fin 7)]
    change (f 0 + (s 0 + f 0) * δ 0) + (f 1 + (s 1 + f 1) * δ 1) = _
    rw [hf0, hf1]; ring
  have hf5 : f 5 = s 2 * δ 2 + s 3 * δ 3 := by
    change T.childError x δ (5 : Fin 7) = _
    rw [T.childError_def, hL5, hR5, T.vertexForwardError_inr_eq_childError x δ (2 : Fin 7),
      T.vertexForwardError_inr_eq_childError x δ (3 : Fin 7)]
    change (f 2 + (s 2 + f 2) * δ 2) + (f 3 + (s 3 + f 3) * δ 3) = _
    rw [hf2, hf3]; ring
  have hf6 : f 6 = f 4 + f 5 + (s 4 + f 4) * δ 4 + (s 5 + f 5) * δ 5 := by
    change T.childError x δ (6 : Fin 7) = _
    rw [T.childError_def, hL6, hR6, T.vertexForwardError_inr_eq_childError x δ (4 : Fin 7),
      T.vertexForwardError_inr_eq_childError x δ (5 : Fin 7)]
    change (f 4 + (s 4 + f 4) * δ 4) + (f 5 + (s 5 + f 5) * δ 5) = _
    ring
  have herr : T.forwardError x δ = f 6 + (s 6 + f 6) * δ 6 := by
    have hroot : T.root = Sum.inr (6 : Fin 7) := T.root_of_two_le (by decide)
    rw [T.forwardError_eq_vertexForwardError_root x δ, hroot,
      T.vertexForwardError_inr_eq_childError x δ (6 : Fin 7)]
  exact ⟨hf4, hf5, hf6, herr⟩

end Papers.arxiv_2203_15928
