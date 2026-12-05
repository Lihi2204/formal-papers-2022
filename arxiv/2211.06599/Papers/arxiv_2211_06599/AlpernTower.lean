module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergences of
   ergodic averages", arXiv:2211.06599, https://arxiv.org/abs/2211.06599. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.CountableAlpern

/-!
# Theorem 2: Alpern's Countable Multitower Partition Theorem

This module formalizes Theorem 2 of `arXiv:2211.06599` (Alpern's generalization of the
Rokhlin–Halmos lemma; S. Alpern, *Return times and conjugates of an antiperiodic transformation*,
Ergodic Theory Dynam. Systems **1** (1981), 135–143; A. A. Prikhod'ko and V. V. Ryzhikov,
*The Rokhlin–Halmos–Alpern maximal lemma*, Moscow Univ. Math. Bull. **51**:3 (1996), 37–41) by
instantiating `MeasureTheory.exists_countable_alpern_tower`.

## Main declarations

- `Papers.«arxiv-2211.06599».theorem2_alpern_countable_tower`: Theorem 2 of `arXiv:2211.06599`
  (partition of a probability space `(X, μ)` under an aperiodic automorphism `T` into countably many
  towers `X_j = ⋃_{k=0}^{h(j)-1} T^[k] '' B_j` of setwise-coprime positive heights `h(j)` and
  prescribed positive measure shares `a_j` summing to `1`).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2211_06599

/-- **Theorem 2 (Alpern)** (`arXiv:2211.06599`, line 75): let natural numbers `h(j)` (`j = 0, 1, …`)
be positive and setwise coprime (`∀ d, (∀ j, d ∣ h j) → d = 1`), and let `a_j > 0` satisfy
`∑' j, a j = 1`. For any aperiodic measure-preserving measurable automorphism `T : X ≃ᵐ X` of a
countably separated probability space `(X, μ)`, there exists a measurable mod-`0` partition
`X = ⋃ j, X_j` into pairwise disjoint `T`-towers `X_j = towerSet T (B j) (h j)` of height `h j`
such that `μ (X_j) = ENNReal.ofReal (a j)`. -/
theorem theorem2_alpern_countable_tower {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) [IsAperiodic T μ]
    (h : ℕ → ℕ) (hh : ∀ j : ℕ, 1 ≤ h j) (hgcd : ∀ d : ℕ, (∀ j : ℕ, d ∣ h j) → d = 1)
    (a : ℕ → ℝ) (ha_pos : ∀ j : ℕ, 0 < a j) (ha_sum : ∑' j : ℕ, a j = 1) :
    ∃ B : ℕ → Set X,
      (∀ j : ℕ, IsTower T (B j) (h j)) ∧
      Pairwise (Disjoint on fun j : ℕ ↦ towerSet T (B j) (h j)) ∧
      μ (Set.univ \ ⋃ j : ℕ, towerSet T (B j) (h j)) = 0 ∧
      (∀ j : ℕ, μ (towerSet T (B j) (h j)) = ENNReal.ofReal (a j)) := by
  obtain ⟨B, hB_tower, hB_disj, hB_cov, hB_meas⟩ :=
    PaperLib.MeasureTheory.exists_countable_alpern_tower hT h hh hgcd a ha_pos ha_sum
  refine ⟨B, hB_tower, hB_disj, hB_cov, fun j ↦ ?_⟩
  rw [(hB_tower j).measure_towerSet hT, hB_meas j, measure_univ, mul_one]

end Papers.arxiv_2211_06599
