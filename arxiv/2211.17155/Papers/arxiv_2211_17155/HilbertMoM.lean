module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun, Byeong U. Park, "Exponential
   concentration for geometric-median-of-means in non-positive curvature spaces",
   arXiv:2211.17155, https://arxiv.org/abs/2211.17155, DOI: https://doi.org/10.3150/22-bej1569.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17155.Defs

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Block Sample-Mean Equivalence and One-Dimensional Median-of-Means Characterization

This module formalizes the Hilbert-space block objective decomposition and
its one-dimensional median-of-means equivalence from Section 5.1 of Ho Yun and Byeong U. Park,
*Exponential concentration for geometric-median-of-means in non-positive curvature spaces*
(`arXiv:2211.17155`), under standard Lean axioms.

## Main declarations

- `blockSampleMean`: sample mean of each block `B.blocks j`.
- `hilb_blockObjective_eq`, `hilb_blockObjective_lt_iff`, `hilb_blockObjective_le_iff`,
  `hilb_defeats_iff_dist`: Hilbert-space reduction of block objectives to distances to block
  sample means.
- `IsSampleMedian`, `real_exists_isSampleMedian`, `real_defeats_median_of_odd`,
  `real_defeatingRegion_of_isSampleMedian`, `real_defeatingRadius_eq_zero_of_isSampleMedian`,
  `real_isGeometricMoM_iff_isSampleMedian`, `real_eq_of_isSampleMedian_of_odd`,
  `real_isGeometricMoM_iff_isSampleMedian_of_odd`.

## Source correspondence

In `Med-Mean-arXiv.tex`:
- Section 5.1 (`\label{equiv-dist}` and preceding MoM discussion): `blockSampleMean` through
  `real_isGeometricMoM_iff_isSampleMedian_of_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_17155

open scoped InnerProductSpace

/-! ### Block Sample-Mean Equivalence and 1D Median-of-Means Characterization -/

section BlockHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The sample mean $Z_j = |\mathcal{B}_j|^{-1} \sum_{i \in \mathcal{B}_j} X_i$ of block $j$. -/
noncomputable def blockSampleMean {n k : ℕ} (B : BlockPartition n k) (X : Fin n → H)
    (j : Fin k) : H :=
  ((B.blocks j).card : ℝ)⁻¹ • ∑ i ∈ B.blocks j, X i

/-- Unapplied definitional expansion of `blockSampleMean`. -/
theorem blockSampleMean_def {n k : ℕ} (B : BlockPartition n k) (X : Fin n → H) :
    blockSampleMean B X = fun j ↦ ((B.blocks j).card : ℝ)⁻¹ • ∑ i ∈ B.blocks j, X i := by rfl

/-- Pointwise evaluation of `blockSampleMean`. -/
@[simp] theorem blockSampleMean_apply {n k : ℕ} (B : BlockPartition n k) (X : Fin n → H)
    (j : Fin k) :
    blockSampleMean B X j = ((B.blocks j).card : ℝ)⁻¹ • ∑ i ∈ B.blocks j, X i := by rfl

/-- Exact decomposition of the squared-distance block objective around `blockSampleMean B X j`. -/
theorem hilb_blockObjective_eq {n k : ℕ} (B : BlockPartition n k) (X : Fin n → H)
    (j : Fin k) (x : H) :
    blockObjective B X (fun u v ↦ dist u v ^ 2) j x =
      blockObjective B X (fun u v ↦ dist u v ^ 2) j (blockSampleMean B X j) +
        dist x (blockSampleMean B X j) ^ 2 := by
  set z : H := blockSampleMean B X j
  have hm_pos : (0 : ℝ) < (B.blocks j).card := Nat.cast_pos.mpr (B.card_pos j)
  have hz_sum : ∑ i ∈ B.blocks j, (z - X i) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp only [z]
    rw [blockSampleMean_apply, smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul, sub_self]
  have hsum_inner : ∑ i ∈ B.blocks j, ⟪x - z, z - X i⟫_ℝ = 0 := by
    rw [← inner_sum, hz_sum, inner_zero_right]
  have hpt (i : Fin n) :
      dist x (X i) ^ 2 = dist z (X i) ^ 2 + dist x z ^ 2 + 2 * ⟪x - z, z - X i⟫_ℝ := by
    simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right,
      real_inner_self_eq_norm_sq]
    ring
  rw [blockObjective_apply, blockObjective_apply]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    hsum_inner, mul_zero, add_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]

/-- Strict ordering equivalence between squared-distance block objectives and distance to the
block sample mean. -/
theorem hilb_blockObjective_lt_iff {n k : ℕ} (B : BlockPartition n k) (X : Fin n → H)
    (j : Fin k) (a b : H) :
    blockObjective B X (fun u v ↦ dist u v ^ 2) j a <
        blockObjective B X (fun u v ↦ dist u v ^ 2) j b ↔
      dist a (blockSampleMean B X j) < dist b (blockSampleMean B X j) := by
  rw [hilb_blockObjective_eq B X j a, hilb_blockObjective_eq B X j b, add_lt_add_iff_left]
  exact sq_lt_sq₀ dist_nonneg dist_nonneg

/-- Weak ordering equivalence between squared-distance block objectives and distance to the
block sample mean. -/
theorem hilb_blockObjective_le_iff {n k : ℕ} (B : BlockPartition n k) (X : Fin n → H)
    (j : Fin k) (a b : H) :
    blockObjective B X (fun u v ↦ dist u v ^ 2) j a ≤
        blockObjective B X (fun u v ↦ dist u v ^ 2) j b ↔
      dist a (blockSampleMean B X j) ≤ dist b (blockSampleMean B X j) := by
  rw [hilb_blockObjective_eq B X j a, hilb_blockObjective_eq B X j b, add_le_add_iff_left]
  exact sq_le_sq₀ dist_nonneg dist_nonneg

/-- Characterization of `Defeats` for squared Hilbert distance via distances to block sample
means. -/
theorem hilb_defeats_iff_dist {n k : ℕ} (B : BlockPartition n k) (X : Fin n → H) (a b : H) :
    Defeats B X (fun u v ↦ dist u v ^ 2) a b ↔
      (k : ℝ) / 2 < ((Finset.univ.filter fun j : Fin k ↦
        dist a (blockSampleMean B X j) ≤ dist b (blockSampleMean B X j)).card : ℝ) := by
  rw [defeats_iff]
  simp_rw [hilb_blockObjective_le_iff]

/-- A real number `m` is a sample median of `Z : Fin k → ℝ` if at least half of the coordinates
satisfy `Z j ≤ m` and at least half satisfy `m ≤ Z j`. -/
def IsSampleMedian {k : ℕ} (Z : Fin k → ℝ) (m : ℝ) : Prop :=
  k ≤ 2 * (Finset.univ.filter fun j : Fin k ↦ Z j ≤ m).card ∧
    k ≤ 2 * (Finset.univ.filter fun j : Fin k ↦ m ≤ Z j).card

/-- Definitional expansion of `IsSampleMedian`. -/
theorem isSampleMedian_def {k : ℕ} (Z : Fin k → ℝ) (m : ℝ) :
    IsSampleMedian Z m =
      (k ≤ 2 * (Finset.univ.filter fun j : Fin k ↦ Z j ≤ m).card ∧
        k ≤ 2 * (Finset.univ.filter fun j : Fin k ↦ m ≤ Z j).card) := by rfl

/-- Characterization of `IsSampleMedian`. -/
@[simp] theorem isSampleMedian_iff {k : ℕ} {Z : Fin k → ℝ} {m : ℝ} :
    IsSampleMedian Z m ↔
      k ≤ 2 * (Finset.univ.filter fun j : Fin k ↦ Z j ≤ m).card ∧
        k ≤ 2 * (Finset.univ.filter fun j : Fin k ↦ m ≤ Z j).card := by rfl

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- Every finite tuple `Z : Fin k → ℝ` with `0 < k` admits a sample median. -/
theorem real_exists_isSampleMedian {k : ℕ} (hk : 0 < k) (Z : Fin k → ℝ) :
    ∃ m : ℝ, IsSampleMedian Z m := by
  let σ : Equiv.Perm (Fin k) := Tuple.sort Z
  let Z' : Fin k → ℝ := fun i ↦ Z (σ i)
  let r : Fin k := ⟨k / 2, Nat.div_lt_self hk one_lt_two⟩
  let m : ℝ := Z' r
  have hmono : Monotone Z' := Tuple.monotone_sort Z
  have hcard_bij (P : ℝ → Prop) [DecidablePred P] :
      (Finset.univ.filter fun i : Fin k ↦ P (Z' i)).card =
        (Finset.univ.filter fun j : Fin k ↦ P (Z j)).card :=
    Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ by simpa [Z'] using hi)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ.symm j, by simpa [Z'] using hj, σ.apply_symm_apply j⟩)
  refine ⟨m, ?_, ?_⟩
  · have hlt : k / 2 < (Finset.univ.filter fun i : Fin k ↦ Z' i ≤ m).card :=
      (Tuple.lt_card_le_iff_apply_le_of_monotone (a := m) hmono (j := r)).2 le_rfl
    rw [← hcard_bij (· ≤ m)]; omega
  · have hsub : Finset.Ici r ⊆ Finset.univ.filter fun i : Fin k ↦ m ≤ Z' i := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmono (Finset.mem_Ici.mp hi)
    have hcard_ici : (Finset.Ici r).card = k - k / 2 := by simp [r]
    have hle := (Finset.card_le_card hsub).trans_eq (hcard_bij (m ≤ ·))
    omega

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- When `k` is odd, any sample median of the block sample means defeats every real number. -/
theorem real_defeats_median_of_odd {n k : ℕ} (B : BlockPartition n k) (X : Fin n → ℝ)
    (hk : Odd k) {m : ℝ} (hm : IsSampleMedian (blockSampleMean B X) m) (a : ℝ) :
    Defeats B X (fun u v ↦ dist u v ^ 2) m a := by
  rw [defeats_iff_nat]
  simp_rw [hilb_blockObjective_le_iff]
  rcases hm with ⟨hle, hge⟩
  rcases hk with ⟨r, rfl⟩
  rcases lt_trichotomy a m with ham | rfl | hma
  · have hsub : (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ m ≤ blockSampleMean B X j) ⊆
        (Finset.univ.filter fun j : Fin (2 * r + 1) ↦
          dist m (blockSampleMean B X j) ≤ dist a (blockSampleMean B X j)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Real.dist_eq] at hj ⊢
      rw [abs_of_nonpos (sub_nonpos.mpr hj), abs_of_nonpos (sub_nonpos.mpr (ham.le.trans hj))]
      linarith
    have := Finset.card_le_card hsub
    omega
  · simp
  · have hsub : (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ blockSampleMean B X j ≤ m) ⊆
        (Finset.univ.filter fun j : Fin (2 * r + 1) ↦
          dist m (blockSampleMean B X j) ≤ dist a (blockSampleMean B X j)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Real.dist_eq] at hj ⊢
      rw [abs_of_nonneg (sub_nonneg.mpr hj), abs_of_nonneg (sub_nonneg.mpr (hj.trans hma.le))]
      linarith
    have := Finset.card_le_card hsub
    omega

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- For any sample median `m` of the block sample means in `ℝ`, the `m`-defeating region for
squared distance is the singleton `{m}`. -/
theorem real_defeatingRegion_of_isSampleMedian {n k : ℕ} (B : BlockPartition n k) (X : Fin n → ℝ)
    (hk : 0 < k) {m : ℝ} (hm : IsSampleMedian (blockSampleMean B X) m) :
    defeatingRegion B X (fun u v ↦ dist u v ^ 2) 1 m = {m} := by
  ext a
  rw [mem_defeatingRegion, Set.mem_singleton_iff]
  refine ⟨fun ha ↦ ?_, ?_⟩
  · rw [defeatsByFraction_iff_nat] at ha
    simp_rw [one_mul, hilb_blockObjective_le_iff] at ha
    rcases hm with ⟨hle, hge⟩
    rcases lt_trichotomy a m with ham | rfl | hma
    · have hdisj : Disjoint
          (Finset.univ.filter fun j : Fin k ↦
            dist a (blockSampleMean B X j) ≤ dist m (blockSampleMean B X j))
          (Finset.univ.filter fun j : Fin k ↦ m ≤ blockSampleMean B X j) := by
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Real.dist_eq] at hj₁ hj₂
        rw [abs_of_nonpos (sub_nonpos.mpr (ham.le.trans hj₂)),
          abs_of_nonpos (sub_nonpos.mpr hj₂)] at hj₁
        linarith
      have hle_k := (Finset.card_union_of_disjoint hdisj).symm.trans_le
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))
      omega
    · rfl
    · have hdisj : Disjoint
          (Finset.univ.filter fun j : Fin k ↦
            dist a (blockSampleMean B X j) ≤ dist m (blockSampleMean B X j))
          (Finset.univ.filter fun j : Fin k ↦ blockSampleMean B X j ≤ m) := by
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Real.dist_eq] at hj₁ hj₂
        rw [abs_of_nonneg (sub_nonneg.mpr (hj₂.trans hma.le)),
          abs_of_nonneg (sub_nonneg.mpr hj₂)] at hj₁
        linarith
      have hle_k := (Finset.card_union_of_disjoint hdisj).symm.trans_le
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))
      omega
  · rintro rfl
    simpa [defeats_def] using defeats_self B X (fun u v ↦ dist u v ^ 2) hk a

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- A sample median of the block sample means in `ℝ` has defeating radius `0`. -/
theorem real_defeatingRadius_eq_zero_of_isSampleMedian {n k : ℕ} (B : BlockPartition n k)
    (X : Fin n → ℝ) (hk : 0 < k) {m : ℝ} (hm : IsSampleMedian (blockSampleMean B X) m) :
    defeatingRadius B X (fun u v ↦ dist u v ^ 2) 1 m = 0 := by
  rw [defeatingRadius_def, real_defeatingRegion_of_isSampleMedian B X hk hm,
    Metric.circumradius_singleton, dist_self]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- In `ℝ` with `η(u, v) = |u - v|^2` and `0 < k`, a point is a geometric median-of-means
estimator if and only if it is a sample median of the block sample means. -/
theorem real_isGeometricMoM_iff_isSampleMedian {n k : ℕ} (B : BlockPartition n k) (X : Fin n → ℝ)
    (hk : 0 < k) (x : ℝ) :
    IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) x ↔
      IsSampleMedian (blockSampleMean B X) x := by
  rw [isGeometricMoM_iff_forall_le_of_isBounded
    (fun z ↦ isBounded_defeatingRegion_dist_sq B X hk 1 z)]
  refine ⟨fun hx ↦ ?_, fun hx z ↦ ?_⟩
  · obtain ⟨m, hm⟩ := real_exists_isSampleMedian hk (blockSampleMean B X)
    have hrad0 : defeatingRadius B X (fun u v ↦ dist u v ^ 2) 1 x = 0 :=
      le_antisymm ((hx m).trans_eq (real_defeatingRadius_eq_zero_of_isSampleMedian B X hk hm))
        (defeatingRadius_nonneg _ _ _ _ _)
    by_contra hx_not
    rw [isSampleMedian_iff, not_and_or, not_le, not_le] at hx_not
    rcases hx_not with hlt | hlt
    · let S := Finset.univ.filter fun j : Fin k ↦ x < blockSampleMean B X j
      have hcomp : S = Finset.univ.filter (fun j : Fin k ↦ ¬ blockSampleMean B X j ≤ x) := by
        ext j; simp [S]
      have hsum : (Finset.univ.filter fun j : Fin k ↦ blockSampleMean B X j ≤ x).card +
          S.card = k := by
        rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      have hSk : k < 2 * S.card := by omega
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let a₀ : ℝ := S.inf' hSne (blockSampleMean B X)
      have ha₀_gt : x < a₀ := (Finset.lt_inf'_iff hSne).mpr fun j hj ↦ (Finset.mem_filter.mp hj).2
      have ha₀_def : a₀ ∈ defeatingRegion B X (fun u v ↦ dist u v ^ 2) 1 x := by
        rw [mem_defeatingRegion, defeatsByFraction_iff_nat]
        simp_rw [one_mul, hilb_blockObjective_le_iff]
        refine lt_of_lt_of_le hSk (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj ↦ ?_))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Real.dist_eq]
        have hj_ge : a₀ ≤ blockSampleMean B X j := Finset.inf'_le (blockSampleMean B X) hj
        rw [abs_of_nonpos (sub_nonpos.mpr hj_ge),
          abs_of_nonpos (sub_nonpos.mpr (ha₀_gt.le.trans hj_ge))]
        linarith
      have hle := Metric.dist_le_circumradius
        (isBounded_defeatingRegion_dist_sq B X hk 1 x) ha₀_def x
      rw [← defeatingRadius_def, hrad0, Real.dist_eq, abs_of_neg (sub_neg.mpr ha₀_gt)] at hle
      linarith
    · let S := Finset.univ.filter fun j : Fin k ↦ blockSampleMean B X j < x
      have hcomp : S = Finset.univ.filter (fun j : Fin k ↦ ¬ x ≤ blockSampleMean B X j) := by
        ext j; simp [S]
      have hsum : (Finset.univ.filter fun j : Fin k ↦ x ≤ blockSampleMean B X j).card +
          S.card = k := by
        rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      have hSk : k < 2 * S.card := by omega
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let a₀ : ℝ := S.sup' hSne (blockSampleMean B X)
      have ha₀_lt : a₀ < x := (Finset.sup'_lt_iff hSne).mpr fun j hj ↦ (Finset.mem_filter.mp hj).2
      have ha₀_def : a₀ ∈ defeatingRegion B X (fun u v ↦ dist u v ^ 2) 1 x := by
        rw [mem_defeatingRegion, defeatsByFraction_iff_nat]
        simp_rw [one_mul, hilb_blockObjective_le_iff]
        refine lt_of_lt_of_le hSk (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj ↦ ?_))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Real.dist_eq]
        have hj_le : blockSampleMean B X j ≤ a₀ := Finset.le_sup' (blockSampleMean B X) hj
        rw [abs_of_nonneg (sub_nonneg.mpr hj_le),
          abs_of_nonneg (sub_nonneg.mpr (hj_le.trans ha₀_lt.le))]
        linarith
      have hle := Metric.dist_le_circumradius
        (isBounded_defeatingRegion_dist_sq B X hk 1 x) ha₀_def x
      rw [← defeatingRadius_def, hrad0, Real.dist_eq, abs_of_pos (sub_pos.mpr ha₀_lt)] at hle
      linarith
  · rw [real_defeatingRadius_eq_zero_of_isSampleMedian B X hk hx]
    exact defeatingRadius_nonneg _ _ _ _ _

private lemma real_not_lt_of_isSampleMedian_of_odd {r : ℕ} {Z : Fin (2 * r + 1) → ℝ}
    {m₁ m₂ : ℝ} (hm₁ : IsSampleMedian Z m₁) (hm₂ : IsSampleMedian Z m₂) : ¬ m₁ < m₂ := by
  intro hlt
  have hdisj : Disjoint
      (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ Z j ≤ m₁)
      (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ m₂ ≤ Z j) := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    linarith
  have hle := (Finset.card_union_of_disjoint hdisj).symm.trans_le
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * r + 1)))
  have h1 := hm₁.1
  have h2 := hm₂.2
  omega

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- When `k` is odd, the sample median of `Z : Fin k → ℝ` is unique. -/
theorem real_eq_of_isSampleMedian_of_odd {k : ℕ} (hk : Odd k) {Z : Fin k → ℝ} {m₁ m₂ : ℝ}
    (hm₁ : IsSampleMedian Z m₁) (hm₂ : IsSampleMedian Z m₂) : m₁ = m₂ := by
  rcases hk with ⟨r, rfl⟩
  rcases lt_trichotomy m₁ m₂ with h | rfl | h
  · exact False.elim (real_not_lt_of_isSampleMedian_of_odd hm₁ hm₂ h)
  · rfl
  · exact False.elim (real_not_lt_of_isSampleMedian_of_odd hm₂ hm₁ h)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- When `k` is odd, `xMM` is the unique geometric median-of-means estimator on `ℝ` for
`η(u, v) = |u - v|^2` if and only if `xMM` is the sample median of the block sample means. -/
theorem real_isGeometricMoM_iff_isSampleMedian_of_odd {n k : ℕ} (B : BlockPartition n k)
    (X : Fin n → ℝ) (hk : Odd k) (xMM : ℝ) :
    IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) xMM ↔
      IsSampleMedian (blockSampleMean B X) xMM :=
  real_isGeometricMoM_iff_isSampleMedian B X hk.pos xMM

end BlockHilbert

end Papers.arxiv_2211_17155

end
