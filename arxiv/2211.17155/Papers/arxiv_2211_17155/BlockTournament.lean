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
public import TauCeti.Topology.MetricSpace.CATZero

import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Semicontinuity.Defs
import Papers.arxiv_2211_17155.Considerations

/-!
# Block Projections, Hoeffding Majority Concentration, and Defeating-Region Existence

This module formalizes the block-projection probability machinery and topological defeating-region
properties for geometric-median-of-means estimators in Ho Yun and Byeong U. Park, *Exponential
concentration for geometric-median-of-means in non-positive curvature spaces* (`arXiv:2211.17155`),
under standard Lean axioms:

- `blockSampleEquiv`, `blockSample`, `measurable_blockSample`,
  `blockObjective_eq_empiricalFrechetObjective_blockSample`, `measurePreserving_blockSample`,
  `iIndepFun_blockSample`, `block_hoeffding`, `block_hoeffding_delta`: independent block projections
  and Hoeffding majority concentration over disjoint sample blocks.
- `mem_defeatingRegion_self`, `isClosed_defeatingRegion`,
  `defeatingRadius_le_iff_of_isBounded`, `dist_le_defeatingRadius_of_mem_defeatingRegion`,
  `lowerSemicontinuous_defeatingRadius_catZero_dist_sq`, `exists_isGeometricMoM_of_properSpace`:
  closedness, circumradius bounds, lower semicontinuity, and existence of quadratic
  geometric-median-of-means estimators on proper $\mathrm{CAT}(0)$ spaces.

## Source correspondence

In `Med-Mean-arXiv.tex`:
- Section 5 (Remark 3, `existence-of-xMM`): defeating-region topology and existence of $x_{MM}$.
- Appendix A.2 (Section 5, `Sec_MoM` proofs): independent block Hoeffding majority bound.
-/

public section

namespace Papers.arxiv_2211_17155

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Block Projections, Mutual Independence, and Hoeffding Majority Bound -/

section BlockProbability

/-- Canonical bijection between `Fin (B.blocks j).card` and the subtype `B.blocks j`. -/
noncomputable def blockSampleEquiv {n k : ℕ} (B : BlockPartition n k) (j : Fin k) :
    Fin (B.blocks j).card ≃ B.blocks j :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (B.blocks j))).symm

/-- Projection of a full sample `X : Fin n → M` onto the $j$-th block `Fin (B.blocks j).card → M`.
-/
noncomputable def blockSample {M : Type*} {n k : ℕ} (B : BlockPartition n k) (j : Fin k)
    (X : Fin n → M) : Fin (B.blocks j).card → M :=
  fun r ↦ X (blockSampleEquiv B j r).1

/-- Unapplied definitional expansion of `blockSample`. -/
theorem blockSample_def {M : Type*} {n k : ℕ} (B : BlockPartition n k) (j : Fin k) :
    blockSample (M := M) B j = fun X r ↦ X (blockSampleEquiv B j r).1 := by rfl

/-- Pointwise evaluation of `blockSample`. -/
@[simp] theorem blockSample_apply {M : Type*} {n k : ℕ} (B : BlockPartition n k) (j : Fin k)
    (X : Fin n → M) (r : Fin (B.blocks j).card) :
    blockSample B j X r = X (blockSampleEquiv B j r).1 := by rfl

/-- Measurability of the block projection `blockSample B j`. -/
theorem measurable_blockSample {M : Type*} [MeasurableSpace M] {n k : ℕ}
    (B : BlockPartition n k) (j : Fin k) : Measurable (blockSample (M := M) B j) :=
  measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (blockSampleEquiv B j r).1

/-- Identification of `blockObjective B X η j x` with the empirical Fréchet objective on
`blockSample B j X`. -/
theorem blockObjective_eq_empiricalFrechetObjective_blockSample {M : Type*} {n k : ℕ}
    (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (j : Fin k) (x : M) :
    blockObjective B X η j x = empiricalFrechetObjective (blockSample B j X) η x := by
  rw [blockObjective_eq_empiricalFrechetObjective, empiricalFrechetObjective_apply,
    empiricalFrechetObjective_apply]
  exact (empiricalExpectation_comp_equiv (blockSampleEquiv B j)
    (fun i : B.blocks j ↦ X i.1) (η x)).symm

/-- Each block projection `blockSample B j` preserves the product probability measure. -/
theorem measurePreserving_blockSample {M : Type*} [MeasurableSpace M] (P : Measure M)
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k) (j : Fin k) :
    MeasurePreserving (blockSample (M := M) B j) (Measure.pi fun _ : Fin n ↦ P)
      (Measure.pi fun _ : Fin (B.blocks j).card ↦ P) := by
  classical
  refine ⟨measurable_blockSample B j, Eq.symm (Measure.pi_eq fun T hT ↦ ?_)⟩
  rw [Measure.map_apply (measurable_blockSample B j) (MeasurableSet.univ_pi hT)]
  let S : Fin n → Set M := fun i ↦
    if h : i ∈ B.blocks j then T ((blockSampleEquiv B j).symm ⟨i, h⟩) else Set.univ
  have hpre : blockSample B j ⁻¹' (Set.univ.pi T) = Set.univ.pi S := by
    ext X
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, blockSample_apply]
    refine ⟨fun hX i ↦ ?_, fun hX r ↦ ?_⟩
    · by_cases hi : i ∈ B.blocks j
      · simpa only [S, dite_eq_left hi, Equiv.apply_symm_apply] using
          hX ((blockSampleEquiv B j).symm ⟨i, hi⟩)
      · simp [S, hi]
    · have hi : (blockSampleEquiv B j r).1 ∈ B.blocks j := (blockSampleEquiv B j r).2
      simpa only [S, dite_eq_left hi, Subtype.coe_eta, Equiv.symm_apply_apply] using
        hX (blockSampleEquiv B j r).1
  rw [hpre, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ (B.blocks j))
    fun i _ hi ↦ by simp [S, hi]]
  refine (Finset.prod_bij (fun (r : Fin (B.blocks j).card) _ ↦ (blockSampleEquiv B j r).1)
    (fun r _ ↦ (blockSampleEquiv B j r).2)
    (fun _ _ _ _ h ↦ (blockSampleEquiv B j).injective (Subtype.ext h))
    (fun i hi ↦ ⟨(blockSampleEquiv B j).symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
    fun r _ ↦ by simp [S, (blockSampleEquiv B j r).2]).symm

/-- The block projections `blockSample B j` (`j : Fin k`) are mutually independent under the i.i.d.
product measure. -/
theorem iIndepFun_blockSample {M : Type*} [MeasurableSpace M] (P : Measure M)
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k) :
    ProbabilityTheory.iIndepFun (blockSample (M := M) B) (Measure.pi fun _ : Fin n ↦ P) := by
  classical
  let μ : Measure (Fin n → M) := Measure.pi fun _ : Fin n ↦ P
  let m : Fin n → MeasurableSpace (Fin n → M) :=
    fun i ↦ MeasurableSpace.comap (fun X : Fin n → M ↦ X i) inferInstance
  have hm_coord : ∀ i, m i ≤ (inferInstance : MeasurableSpace (Fin n → M)) :=
    fun i ↦ (measurable_pi_apply i).comap_le
  have hind_coord : iIndep m μ :=
    (iIndepFun_iff_iIndep _ _ _).mp (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
  have hle : ∀ j : Fin k, MeasurableSpace.comap (blockSample B j) inferInstance ≤
      ⨆ i ∈ (B.blocks j : Set (Fin n)), m i := fun j ↦ by
    rw [blockSample_def]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup_le fun r ↦ ?_
    exact le_iSup₂_of_le (blockSampleEquiv B j r).1 (blockSampleEquiv B j r).2 le_rfl
  rw [iIndepFun_iff]
  intro s E hE
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    have hdisj : Disjoint (B.blocks j : Set (Fin n)) (⋃ l ∈ s, (B.blocks l : Set (Fin n))) :=
      Set.disjoint_iUnion₂_right.mpr fun l hl ↦
        Finset.disjoint_coe.mpr (B.pairwise_disjoint fun heq ↦ hjs (heq ▸ hl))
    have hm1 : MeasurableSet[⨆ i ∈ (B.blocks j : Set (Fin n)), m i] (E j) :=
      hle j _ (hE j (Finset.mem_insert_self j s))
    have hm2 : MeasurableSet[⨆ i ∈ (⋃ l ∈ s, (B.blocks l : Set (Fin n))), m i]
        (⋂ l ∈ s, E l) := Finset.measurableSet_biInter s fun l hl ↦
      let hmono : (⨆ i ∈ (B.blocks l : Set (Fin n)), m i) ≤
          ⨆ i ∈ (⋃ r ∈ s, (B.blocks r : Set (Fin n))), m i :=
        iSup₂_le fun i hi ↦ le_iSup₂_of_le i (Set.mem_biUnion hl hi) le_rfl
      hmono _ (hle l _ (hE l (Finset.mem_insert_of_mem hl)))
    rw [Finset.set_biInter_insert, Finset.prod_insert hjs,
      ((indep_iSup_of_disjoint hm_coord hind_coord hdisj).indepSet_of_measurableSet
        hm1 hm2).measure_inter_eq_mul,
      ih fun l hl ↦ hE l (Finset.mem_insert_of_mem hl)]

/-- Hoeffding majority inequality for independent block events `E j` of probability at least
`1 / 2 + q` (`q > 0`). -/
theorem block_hoeffding {M : Type*} [MeasurableSpace M] (P : Measure M) [IsProbabilityMeasure P]
    {n k : ℕ} (B : BlockPartition n k) (hk : 0 < k) {q : ℝ} (hq : 0 < q)
    (E : ∀ j : Fin k, Set (Fin (B.blocks j).card → M)) (hEm : ∀ j, MeasurableSet (E j))
    (hEp : ∀ j, 1 / 2 + q ≤ (Measure.pi fun _ : Fin (B.blocks j).card ↦ P).real (E j)) :
    MeasurableSet {X : Fin n → M | (k : ℝ) / 2 < ((@Finset.filter (Fin k)
        (fun j ↦ blockSample B j X ∈ E j) (Classical.decPred _) Finset.univ).card : ℝ)} ∧
      1 - Real.exp (-2 * q ^ 2 * k) ≤
        (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | (k : ℝ) / 2 <
          ((@Finset.filter (Fin k) (fun j ↦ blockSample B j X ∈ E j)
            (Classical.decPred _) Finset.univ).card : ℝ)} := by
  classical
  let μ : Measure (Fin n → M) := Measure.pi fun _ : Fin n ↦ P
  let G : Set (Fin n → M) := {X : Fin n → M | (k : ℝ) / 2 <
    ((@Finset.filter (Fin k) (fun j ↦ blockSample B j X ∈ E j)
      (Classical.decPred _) Finset.univ).card : ℝ)}
  let Y : Fin k → (Fin n → M) → ℝ := fun j X ↦ if blockSample B j X ∈ E j then (-1 : ℝ) else 0
  have hpre_meas : ∀ j, MeasurableSet (blockSample B j ⁻¹' E j) := fun j ↦
    measurable_blockSample B j (hEm j)
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦
    Measurable.ite (hpre_meas j) measurable_const measurable_const
  have hsumY_eq : ∀ X : Fin n → M, ∑ j : Fin k, Y j X = -((@Finset.filter (Fin k)
      (fun j ↦ blockSample B j X ∈ E j) (Classical.decPred _) Finset.univ).card : ℝ) := by
    intro X
    have hcard_eq : @Finset.filter (Fin k) (fun j ↦ blockSample B j X ∈ E j)
        (Classical.decPred _) Finset.univ =
        Finset.univ.filter (fun j : Fin k ↦ blockSample B j X ∈ E j) := by congr 1
    rw [hcard_eq]
    simp only [Y, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, mul_zero,
      add_zero]
  have hG_meas : MeasurableSet G := by
    refine measurableSet_lt measurable_const ?_
    rw [show (fun X : Fin n → M ↦ ((@Finset.filter (Fin k) (fun j ↦ blockSample B j X ∈ E j)
        (Classical.decPred _) Finset.univ).card : ℝ)) = fun X ↦ -∑ j : Fin k, Y j X from
      funext fun X ↦ by rw [hsumY_eq X, neg_neg]]
    exact (Finset.measurable_sum Finset.univ fun j _ ↦ hY_meas j).neg
  refine ⟨hG_meas, ?_⟩
  let Z : Fin k → (Fin n → M) → ℝ := fun j X ↦ Y j X - μ[Y j]
  have hY_mean_le : ∀ j, μ[Y j] ≤ -(1 / 2 + q) := fun j ↦ by
    have hY_eq : Y j = (blockSample B j ⁻¹' E j).indicator (fun _ ↦ (-1 : ℝ)) := by
      ext X; simp [Y, Set.indicator]
    rw [hY_eq, integral_indicator_const (-1 : ℝ) (hpre_meas j), smul_eq_mul,
      (measurePreserving_blockSample P B j).measureReal_preimage (hEm j).nullMeasurableSet]
    linarith [hEp j]
  have hZ_indep : iIndepFun Z μ := by
    simpa only [Function.comp_def, Z, Y] using (iIndepFun_blockSample P B).comp
      (fun j (u : Fin (B.blocks j).card → M) ↦ (if u ∈ E j then (-1 : ℝ) else 0) - μ[Y j])
      fun j ↦ (Measurable.ite (hEm j) measurable_const measurable_const).sub_const _
  have hZ_subG : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      HasSubgaussianMGF (Z j) ((1 / 2 : ℝ≥0) ^ 2) μ := fun j _ ↦ by
    have hb : ∀ᵐ X ∂μ, Y j X ∈ Set.Icc (-1 : ℝ) 0 := Filter.Eventually.of_forall fun X ↦ by
      dsimp only [Y]; split_ifs <;> norm_num
    have hnorm : (‖(0 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 = (1 / 2 : ℝ≥0) ^ 2 := by ext; simp [nnNorm]
    simpa [Z, hnorm] using
      ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hY_meas j).aemeasurable hb
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hhoeff := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep hZ_subG
    (ε := (k : ℝ) * q) (mul_nonneg hk_pos.le hq.le)
  have hexp_eq : -((k : ℝ) * q) ^ 2 /
      (2 * ↑(∑ _j ∈ (Finset.univ : Finset (Fin k)), (1 / 2 : ℝ≥0) ^ 2)) = -2 * q ^ 2 * k := by
    push_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp
  have hcompl_sub : Gᶜ ⊆ {X : Fin n → M | (k : ℝ) * q ≤ ∑ j : Fin k, Z j X} := fun X hX ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, G] at hX
    simp only [Set.mem_ofPred_eq, Z, Finset.sum_sub_distrib]
    have hsumμ : ∑ j : Fin k, μ[Y j] ≤ -(k : ℝ) / 2 - (k : ℝ) * q :=
      (Finset.sum_le_sum fun j _ ↦ hY_mean_le j).trans_eq (by simp; ring)
    linarith [hsumY_eq X]
  have hcompl_le : μ.real Gᶜ ≤ Real.exp (-2 * q ^ 2 * k) :=
    (measureReal_mono hcompl_sub).trans (hhoeff.trans_eq (by rw [hexp_eq]))
  rw [probReal_compl_eq_one_sub hG_meas] at hcompl_le
  linarith

/-- Delta-parametrized form of `block_hoeffding` when `⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k`.
-/
theorem block_hoeffding_delta {M : Type*} [MeasurableSpace M] (P : Measure M)
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k) {Δ q : ℝ}
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k)
    (E : ∀ j : Fin k, Set (Fin (B.blocks j).card → M)) (hEm : ∀ j, MeasurableSet (E j))
    (hEp : ∀ j, 1 / 2 + q ≤ (Measure.pi fun _ : Fin (B.blocks j).card ↦ P).real (E j)) :
    0 < k ∧ Real.exp (-2 * q ^ 2 * k) ≤ Δ ∧
      MeasurableSet {X : Fin n → M | (k : ℝ) / 2 < ((@Finset.filter (Fin k)
        (fun j ↦ blockSample B j X ∈ E j) (Classical.decPred _) Finset.univ).card : ℝ)} ∧
      1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real {X : Fin n → M | (k : ℝ) / 2 <
        ((@Finset.filter (Fin k) (fun j ↦ blockSample B j X ∈ E j)
          (Classical.decPred _) Finset.univ).card : ℝ)} := by
  have hq2_pos : 0 < 2 * q ^ 2 := mul_pos two_pos (sq_pos_of_pos hq.1)
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.ceil_pos.mpr
    (mul_pos (one_div_pos.mpr hq2_pos) (Real.log_pos ((one_lt_div hΔ.1).mpr hΔ.2)))) hk
  have hexp_arg : Real.log (1 / Δ) ≤ 2 * q ^ 2 * k := by
    have hmul := mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk)) hq2_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hq2_pos.ne', one_mul] at hmul
  have hexp_le : Real.exp (-2 * q ^ 2 * k) ≤ Δ := by
    rw [show (-2 * q ^ 2 * (k : ℝ)) = -(2 * q ^ 2 * k) by ring, Real.exp_neg]
    calc (Real.exp (2 * q ^ 2 * k))⁻¹ ≤ (Real.exp (Real.log (1 / Δ)))⁻¹ :=
          inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hexp_arg)
      _ = Δ := by rw [Real.exp_log (one_div_pos.mpr hΔ.1), one_div, inv_inv]
  obtain ⟨hGm, hGp⟩ := block_hoeffding P B hk_pos hq.1 E hEm hEp
  exact ⟨hk_pos, hexp_le, hGm, (by linarith : 1 - Δ ≤ 1 - Real.exp (-2 * q ^ 2 * k)).trans hGp⟩

end BlockProbability

/-! ### Defeating Region Topology and Existence of Quadratic Geometric-MoM -/

section ExistenceRemark

/-- Every point defeats itself when `0 < k`, so `x ∈ defeatingRegion B X η 1 x`. -/
theorem mem_defeatingRegion_self {M : Type*} {n k : ℕ} (B : BlockPartition n k) (X : Fin n → M)
    (η : M → M → ℝ) (hk : 0 < k) (x : M) : x ∈ defeatingRegion B X η 1 x := by
  rw [mem_defeatingRegion, ← defeats_def]
  exact defeats_self B X η hk x

/-- If `a ↦ η a y` is continuous for every `y`, then every defeating region
`defeatingRegion B X η ρ x` is closed. -/
theorem isClosed_defeatingRegion {M : Type*} [TopologicalSpace M] {n k : ℕ}
    (B : BlockPartition n k) (X : Fin n → M) {η : M → M → ℝ}
    (hη : ∀ y : M, Continuous fun x ↦ η x y) (ρ : ℝ) (x : M) :
    IsClosed (defeatingRegion B X η ρ x) := by
  classical
  have hcont : ∀ j : Fin k, Continuous fun a : M ↦ blockObjective B X η j a := fun j ↦ by
    simp_rw [blockObjective_def]
    exact continuous_const.mul (continuous_finsetSum (B.blocks j) fun i _ ↦ hη (X i))
  have heq : defeatingRegion B X η ρ x =
      ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ k < 2 * S.card),
        ⋂ j ∈ S, {a : M | blockObjective B X η j a ≤ ρ * blockObjective B X η j x} := by
    ext a
    simp only [mem_defeatingRegion, defeatsByFraction_iff_nat, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ha ↦ ⟨_, ha, fun j hj ↦ (Finset.mem_filter.mp hj).2⟩,
      fun ⟨S, hSk, haS⟩ ↦ lt_of_lt_of_le hSk (Nat.mul_le_mul_left 2
        (Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, haS j hj⟩))⟩
  exact heq ▸ isClosed_biUnion_finset fun S _ ↦ isClosed_biInter fun j _ ↦
    isClosed_le (hcont j) continuous_const

/-- `defeatingRadius B X η ρ x ≤ r` iff every `a` defeating `x` satisfies `dist x a ≤ r` (for
`0 ≤ r` and bounded `defeatingRegion`). -/
theorem defeatingRadius_le_iff_of_isBounded {M : Type*} [PseudoMetricSpace M] {n k : ℕ}
    (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (ρ : ℝ) (x : M) {r : ℝ}
    (hbdd : Bornology.IsBounded (defeatingRegion B X η ρ x)) (hr : 0 ≤ r) :
    defeatingRadius B X η ρ x ≤ r ↔ ∀ a ∈ defeatingRegion B X η ρ x, dist x a ≤ r := by
  rw [defeatingRadius_def]
  rcases (defeatingRegion B X η ρ x).eq_empty_or_nonempty with hemp | hne
  · simp [hemp, hr]
  · exact Metric.circumradius_le_iff hne hbdd

/-- If `a` lies in a bounded defeating region of `x`, then `dist x a ≤ defeatingRadius B X η ρ x`.
-/
theorem dist_le_defeatingRadius_of_mem_defeatingRegion {M : Type*} [PseudoMetricSpace M] {n k : ℕ}
    (B : BlockPartition n k) (X : Fin n → M) (η : M → M → ℝ) (ρ : ℝ) {x a : M}
    (hbdd : Bornology.IsBounded (defeatingRegion B X η ρ x))
    (ha : a ∈ defeatingRegion B X η ρ x) :
    dist x a ≤ defeatingRadius B X η ρ x := by
  rw [defeatingRadius_def]
  exact Metric.dist_le_circumradius hbdd ha x

/-- On any $\mathrm{CAT}(0)$ metric space with $k > 0$, the defeating radius $x \mapsto r_x$ for
$\eta = d^2$ is lower semicontinuous. -/
theorem lowerSemicontinuous_defeatingRadius_catZero_dist_sq {M : Type*} [MetricSpace M]
    [TauCeti.IsCATZeroSpace M] {n k : ℕ} (B : BlockPartition n k) (hk : 0 < k) (X : Fin n → M) :
    LowerSemicontinuous (defeatingRadius B X (fun u v ↦ dist u v ^ 2) 1) := by
  classical
  let η : M → M → ℝ := fun u v ↦ dist u v ^ 2
  rw [lowerSemicontinuous_iff]
  intro x
  rw [lowerSemicontinuousAt_iff]
  intro y hy
  by_cases hy0 : y < 0
  · exact Filter.Eventually.of_forall fun x' ↦ hy0.trans_le (defeatingRadius_nonneg B X η 1 x')
  push Not at hy0
  have hnot : ¬ ∀ a ∈ defeatingRegion B X η 1 x, dist x a ≤ y := by
    rw [← defeatingRadius_le_iff_of_isBounded B X η 1 x
      (isBounded_defeatingRegion_dist_sq B X hk 1 x) hy0]
    exact not_le.mpr hy
  push Not at hnot
  obtain ⟨a, ha_mem, ha_gt⟩ := hnot
  have hdist_pos : 0 < dist x a := hy0.trans_lt ha_gt
  let t : ℝ := (y / dist x a + 1) / 2
  have ht_pos : 0 < t := by have := div_nonneg hy0 hdist_pos.le; dsimp only [t]; linarith
  have ht_lt1 : t < 1 := by have := (div_lt_one hdist_pos).mpr ha_gt; dsimp only [t]; linarith
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_lt1.le⟩
  let a_t : M := TauCeti.catZeroGeodesic x a t
  have hdist_xt : dist x a_t = t * dist x a := by
    have hseg := (TauCeti.isGeodesicSegment_catZeroGeodesic x a).dist_eq 0
      (Set.left_mem_Icc.mpr zero_le_one) t ht_mem
    rwa [TauCeti.catZeroGeodesic_zero, zero_sub, abs_neg, abs_of_nonneg ht_pos.le] at hseg
  have hy_lt_xt : y < t * dist x a := by
    calc y < (y + dist x a) / 2 := by linarith
      _ = t * dist x a := by dsimp only [t]; field_simp [hdist_pos.ne']
  let S : Finset (Fin k) := Finset.univ.filter fun j ↦
    blockObjective B X η j a ≤ blockObjective B X η j x
  have hSk : k < 2 * S.card := by
    simpa only [S, mem_defeatingRegion, defeatsByFraction_iff_nat, one_mul] using ha_mem
  have hF_gap : ∀ j ∈ S, blockObjective B X η j a_t < blockObjective B X η j x := fun j hj ↦ by
    have hj_le : blockObjective B X η j a ≤ blockObjective B X η j x := (Finset.mem_filter.mp hj).2
    have hcard_pos : (0 : ℝ) < (B.blocks j).card := Nat.cast_pos.mpr (B.card_pos j)
    have hcn_sum : ∑ i ∈ B.blocks j, dist a_t (X i) ^ 2 ≤
        (1 - t) * (∑ i ∈ B.blocks j, dist x (X i) ^ 2) +
          t * (∑ i ∈ B.blocks j, dist a (X i) ^ 2) -
          ((B.blocks j).card : ℝ) * (t * (1 - t) * dist x a ^ 2) :=
      (Finset.sum_le_sum fun i _ ↦ catZero_cn_inequality_catZeroGeodesic x a (X i) ht_mem).trans_eq
        (by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]; ring)
    have hcn_obj : blockObjective B X η j a_t ≤
        (1 - t) * blockObjective B X η j x + t * blockObjective B X η j a -
          t * (1 - t) * dist x a ^ 2 := by
      simp only [blockObjective_apply, η]
      refine (mul_le_mul_of_nonneg_left hcn_sum (inv_nonneg.mpr hcard_pos.le)).trans_eq ?_
      have hc_ne : ((B.blocks j).card : ℝ) ≠ 0 := hcard_pos.ne'
      field_simp
    have hgap_pos : 0 < t * (1 - t) * dist x a ^ 2 :=
      mul_pos (mul_pos ht_pos (sub_pos.mpr ht_lt1)) (sq_pos_of_pos hdist_pos)
    nlinarith
  have hF_cont : ∀ j : Fin k, Continuous fun z : M ↦ blockObjective B X η j z := fun j ↦ by
    simp_rw [blockObjective_def]
    exact continuous_const.mul (continuous_finsetSum (B.blocks j) fun i _ ↦
      ((continuous_id.dist continuous_const).pow 2))
  have hEv_all : ∀ᶠ x' in 𝓝 x, ∀ j ∈ S,
      blockObjective B X η j a_t ≤ blockObjective B X η j x' :=
    (Filter.eventually_all_finset S).mpr fun j hj ↦
      ((hF_cont j).continuousAt.eventually (Ioi_mem_nhds (hF_gap j hj))).mono fun _ ↦ le_of_lt
  filter_upwards [hEv_all, Metric.ball_mem_nhds x (half_pos (sub_pos.mpr hy_lt_xt))] with
    x' hx'S hx'_ball
  have ha_t_mem : a_t ∈ defeatingRegion B X η 1 x' := by
    rw [mem_defeatingRegion, defeatsByFraction_iff_nat]
    refine lt_of_lt_of_le hSk (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj ↦ ?_))
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, one_mul] using hx'S j hj
  have hy_lt_x'at : y < dist x' a_t := by
    have htri := dist_triangle x x' a_t
    rw [dist_comm x x', hdist_xt] at htri
    linarith [Metric.mem_ball.mp hx'_ball]
  exact hy_lt_x'at.trans_le (dist_le_defeatingRadius_of_mem_defeatingRegion B X η 1
    (isBounded_defeatingRegion_dist_sq B X hk 1 x') ha_t_mem)

/-- On a proper $\mathrm{CAT}(0)$ metric space (`ProperSpace M`, `TauCeti.IsCATZeroSpace M`), for
every `B : BlockPartition n k` with `0 < k` and every sample `X : Fin n → M`, a quadratic
geometric-median-of-means estimator `IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) xMM` exists. -/
theorem exists_isGeometricMoM_of_properSpace {M : Type*} [MetricSpace M] [ProperSpace M]
    [TauCeti.IsCATZeroSpace M] {n k : ℕ} (B : BlockPartition n k) (hk : 0 < k) (X : Fin n → M) :
    ∃ xMM : M, IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) xMM := by
  let η : M → M → ℝ := fun u v ↦ dist u v ^ 2
  have hk_n : 0 < n := hk.trans_le B.le_n
  let x₀ : M := X ⟨0, hk_n⟩
  let r₀ : ℝ := defeatingRadius B X η 1 x₀
  let M₀ : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun j : Fin k ↦
    blockObjective B X η j x₀
  let D₀ : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_n⟩⟩) fun i : Fin n ↦
    dist x₀ (X i)
  let R₁ : ℝ := max (√M₀ + D₀) (r₀ + 1)
  have hR₁_nn : 0 ≤ R₁ :=
    le_trans (by linarith [defeatingRadius_nonneg B X η 1 x₀]) (le_max_right _ _)
  let K : Set M := Metric.closedBall x₀ R₁
  have hlsc := (lowerSemicontinuous_defeatingRadius_catZero_dist_sq B hk X).lowerSemicontinuousOn K
  obtain ⟨xMM, _, hxMM_min⟩ := hlsc.exists_isMinOn
    ⟨x₀, Metric.mem_closedBall_self hR₁_nn⟩ (isCompact_closedBall x₀ R₁)
  have houtside : ∀ x : M, R₁ < dist x₀ x → r₀ < defeatingRadius B X η 1 x := fun x hx_dist ↦ by
    have hx_gt : √M₀ + D₀ < dist x₀ x := (le_max_left _ _).trans_lt hx_dist
    have hx₀_def : x₀ ∈ defeatingRegion B X η 1 x := by
      rw [mem_defeatingRegion, defeatsByFraction_iff_nat]
      have hall : ∀ j : Fin k, blockObjective B X η j x₀ ≤ blockObjective B X η j x := fun j ↦ by
        have hM₀_nn : 0 ≤ M₀ := le_trans (by
          rw [blockObjective_apply]
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          (Finset.le_sup' (fun l : Fin k ↦ blockObjective B X η l x₀) (Finset.mem_univ j))
        have hF_le : blockObjective B X η j x₀ ≤ (√M₀) ^ 2 := by
          rw [Real.sq_sqrt hM₀_nn]
          exact Finset.le_sup' (fun l : Fin k ↦ blockObjective B X η l x₀) (Finset.mem_univ j)
        have hpt_ge : ∀ i ∈ B.blocks j, (√M₀) ^ 2 ≤ dist x (X i) ^ 2 := fun i _ ↦ by
          have hi_sup := Finset.le_sup' (fun l : Fin n ↦ dist x₀ (X l)) (Finset.mem_univ i)
          have htri := dist_triangle x₀ (X i) x
          rw [dist_comm (X i) x] at htri
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [hx_gt, hi_sup, htri]) 2
        have hcard_pos : (0 : ℝ) < (B.blocks j).card := Nat.cast_pos.mpr (B.card_pos j)
        refine hF_le.trans ?_
        rw [blockObjective_apply]
        calc (√M₀) ^ 2 = ((B.blocks j).card : ℝ)⁻¹ * ∑ _i ∈ B.blocks j, (√M₀) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne',
                one_mul]
          _ ≤ ((B.blocks j).card : ℝ)⁻¹ * ∑ i ∈ B.blocks j, dist x (X i) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_ge) (inv_nonneg.mpr hcard_pos.le)
      have hfilt : (Finset.univ.filter fun j : Fin k ↦
          blockObjective B X η j x₀ ≤ 1 * blockObjective B X η j x) = Finset.univ :=
        Finset.filter_eq_self.mpr fun j _ ↦ by simpa [one_mul] using hall j
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
      omega
    have hle_rad := Metric.dist_le_circumradius
      (isBounded_defeatingRegion_dist_sq B X hk 1 x) hx₀_def x
    rw [← defeatingRadius_def, dist_comm x x₀] at hle_rad
    exact (lt_of_lt_of_le (lt_add_one r₀) (le_max_right _ _)).trans (hx_dist.trans_le hle_rad)
  refine ⟨xMM, (isGeometricMoM_iff_forall_le_of_isBounded
    (fun z ↦ isBounded_defeatingRegion_dist_sq B X hk 1 z)).mpr fun x ↦ ?_⟩
  by_cases hxK : x ∈ K
  · exact hxMM_min hxK
  · have hx_dist : R₁ < dist x₀ x := by simpa [K, Metric.mem_closedBall, dist_comm] using hxK
    exact (hxMM_min (Metric.mem_closedBall_self hR₁_nn)).trans (houtside x hx_dist).le

end ExistenceRemark

end Papers.arxiv_2211_17155

end
