module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Huber, "Tight relative estimation in
   the mean of Bernoulli random variables", arXiv:2210.12861 (v1),
   https://arxiv.org/abs/2210.12861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12861.GeoExpGamma
public import Papers.arxiv_2210_12861.StochasticOrder

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Two-Stage DKLR Algorithm and End-to-End Relative Error Guarantee

Formalizes finite sample-size existence for `find_k`, grid partition properties of `[a, 1]`,
measurability and uniform upper bounds of the adaptive Stage-2 sample size `K(a)`, and Theorem 2.2
in Section 2 of Mark Huber, *Tight relative estimation in the mean of Bernoulli random variables*
(`arXiv:2210.12861v1`). See `Papers.arxiv_2210_12861.TwoStageStream` for the full Bernoulli-stream
filtration, stopping-time, `ℱ_τ`-measurability, and expected sample complexity theorems.

## Main declarations

* `Papers.arxiv_2210_12861.exists_findK_eventually`,
  `Papers.arxiv_2210_12861.exists_findK`,
  `Papers.arxiv_2210_12861.findK_spec`: Chebyshev tail bounds proving finite termination and
  specification of `findK ε δ a b` whenever `b < (1 + ε) * a`.
* `Papers.arxiv_2210_12861.one_le_twoStagePartitionSteps`,
  `Papers.arxiv_2210_12861.twoStageGrid_zero`,
  `Papers.arxiv_2210_12861.twoStageGrid_last`,
  `Papers.arxiv_2210_12861.twoStageGrid_step_le`,
  `Papers.arxiv_2210_12861.twoStageGrid_mono`,
  `Papers.arxiv_2210_12861.twoStageGrid_lt_one_add_mul`: partition properties of the Stage-2
  subinterval grid `a = a₀ ≤ a₁ ≤ ⋯ ≤ aₘ = 1`.
* `Papers.arxiv_2210_12861.exists_twoStageSampleSize`,
  `Papers.arxiv_2210_12861.twoStageSampleSize_spec`,
  `Papers.arxiv_2210_12861.twoStageSampleSizeBound`,
  `Papers.arxiv_2210_12861.twoStageSampleSize_le_bound`,
  `Papers.arxiv_2210_12861.measurable_twoStageSampleSize`: existence, specification, uniform upper
  bound, and Borel measurability of the Stage-2 sample size `twoStageSampleSize ε δ a`.
* `Papers.arxiv_2210_12861.twoStageDklr_negBin_isRas`,
  `Papers.arxiv_2210_12861.twoStageDklr_isRas`,
  `Papers.arxiv_2210_12861.twoStageDklr_gbas_isRas`,
  `Papers.arxiv_2210_12861.exists_twoStageDklr_witness`: Theorem 2.2 — full `(ε, δ)`-ras
  guarantee for adaptive Stage-2 `NegBin(k, p)` counts and `twoStageDklrEstimator` from a
  `(√ε, δ / 2)`-ras Stage-1 estimator `pHat₁` (in particular `GBAS`), together with a product-space
  non-vacuity witness.

## Source correspondence

* Section 2 (`arXiv:2210.12861v1`, `find_k` subroutine): `exists_findK_eventually`,
  `exists_findK`, `findK_spec`.
* Section 2 (`arXiv:2210.12861v1`, `two_stage_dklr` & Theorem 2.2 / `thm:unnamed-chunk-2` & §2.2):
  `one_le_twoStagePartitionSteps`, `twoStageGrid_zero`, `twoStageGrid_last`,
  `twoStageGrid_step_le`, `twoStageGrid_mono`, `twoStageGrid_lt_one_add_mul`,
  `exists_twoStageSampleSize`, `twoStageSampleSize_spec`, `twoStageSampleSize_le_bound`,
  `measurable_twoStageSampleSize`, `twoStageDklr_negBin_isRas`, `twoStageDklr_isRas`,
  `twoStageDklr_gbas_isRas`, `exists_twoStageDklr_witness`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the Stage-1 lower bound `a = p̂₁ / (1 + √ε)`
(`twoStageLowerBound`) replacing `p̂₁ / (1 + ε)` in Step 1 of `two_stage_dklr`, and the adaptive
Stage-2 step-width and joint-minimization repairs.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12861

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal BigOperators

/-! ### Chebyshev Termination and Specification of `find_k` -/

private lemma shiftedNegBin_dev_chebyshev {p δ c : ℝ} {k : ℕ} {S : Set ℕ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hδ : 0 < δ) (hc : 0 < c) (hk : 1 ≤ k)
    (hsub : S ⊆ {t : ℕ | c * (k : ℝ) ≤ |(t : ℝ) - (k : ℝ) / p|})
    (hk_bound : (1 - p) / (p ^ 2 * c ^ 2 * (δ / 2)) ≤ (k : ℝ)) :
    (shiftedNegBinMeasure k p).real S ≤ δ / 2 := by
  have : IsProbabilityMeasure (shiftedNegBinMeasure k p) :=
    isProbabilityMeasure_shiftedNegBinMeasure hp hp1
  set μ := (shiftedNegBinMeasure k p).map (Nat.cast : ℕ → ℝ)
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_nat
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hcast.aemeasurable).mpr inferInstance
  have hmem : MemLp id 2 μ := memLp_id_map_cast_shiftedNegBinMeasure hp hp1
  have hmean : ∫ x, x ∂μ = (k : ℝ) / p := integral_id_map_cast_shiftedNegBinMeasure hp hp1
  have hvar : variance id μ = (k : ℝ) * (1 - p) / p ^ 2 :=
    variance_id_map_cast_shiftedNegBinMeasure hp hp1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hck_pos : 0 < c * (k : ℝ) := mul_pos hc hk_pos
  have hsub' : S ⊆ (Nat.cast : ℕ → ℝ) ⁻¹' {x : ℝ | c * (k : ℝ) ≤ |x - ∫ z, z ∂μ|} := by
    intro t ht
    simpa only [mem_ofPred_eq, mem_preimage, hmean] using hsub ht
  have hmeas_set : MeasurableSet {x : ℝ | c * (k : ℝ) ≤ |x - ∫ z, z ∂μ|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem hck_pos
  have hcheb_real : μ.real {x : ℝ | c * (k : ℝ) ≤ |x - ∫ z, z ∂μ|} ≤
      variance id μ / (c * (k : ℝ)) ^ 2 := by
    rw [Measure.real,
      ← ENNReal.toReal_ofReal (div_nonneg (variance_nonneg id μ) (sq_nonneg _))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  have hvar_eq : variance id μ / (c * (k : ℝ)) ^ 2 = (1 - p) / (p ^ 2 * c ^ 2 * (k : ℝ)) := by
    rw [hvar]
    field_simp [hp.ne', hc.ne', hk_pos.ne']
  have hdenom_pos : 0 < p ^ 2 * c ^ 2 * (δ / 2) := by positivity
  have hfinal : (1 - p) / (p ^ 2 * c ^ 2 * (k : ℝ)) ≤ δ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : 1 - p ≤ (k : ℝ) * (p ^ 2 * c ^ 2 * (δ / 2)) :=
      (div_le_iff₀ hdenom_pos).mp hk_bound
    nlinarith
  calc (shiftedNegBinMeasure k p).real S
      ≤ (shiftedNegBinMeasure k p).real
          ((Nat.cast : ℕ → ℝ) ⁻¹' {x : ℝ | c * (k : ℝ) ≤ |x - ∫ z, z ∂μ|}) :=
        measureReal_mono hsub'
    _ = μ.real {x : ℝ | c * (k : ℝ) ≤ |x - ∫ z, z ∂μ|} := by
        rw [Measure.real, Measure.real, Measure.map_apply hcast hmeas_set]
    _ ≤ variance id μ / (c * (k : ℝ)) ^ 2 := hcheb_real
    _ = (1 - p) / (p ^ 2 * c ^ 2 * (k : ℝ)) := hvar_eq
    _ ≤ δ / 2 := hfinal

private lemma shiftedNegBin_upper_tail_chebyshev {a y δ c : ℝ} {k : ℕ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 0 < δ) (hc : 0 < c) (hk : 1 ≤ k)
    (hshift : c * (k : ℝ) ≤ y - (k : ℝ) / a)
    (hk_bound : (1 - a) / (a ^ 2 * c ^ 2 * (δ / 2)) ≤ (k : ℝ)) :
    (shiftedNegBinMeasure k a).real {t : ℕ | y < (t : ℝ)} ≤ δ / 2 :=
  shiftedNegBin_dev_chebyshev ha ha1 hδ hc hk
    (fun t ht ↦ (by linarith [show y < (t : ℝ) from ht] : c * (k : ℝ) ≤ (t : ℝ) - (k : ℝ) / a).trans
      (le_abs_self _))
    hk_bound

private lemma shiftedNegBin_lower_tail_chebyshev {b y δ c : ℝ} {k : ℕ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hδ : 0 < δ) (hc : 0 < c) (hk : 1 ≤ k)
    (hshift : c * (k : ℝ) ≤ (k : ℝ) / b - y)
    (hk_bound : (1 - b) / (b ^ 2 * c ^ 2 * (δ / 2)) ≤ (k : ℝ)) :
    (shiftedNegBinMeasure k b).real {t : ℕ | (t : ℝ) < y} ≤ δ / 2 :=
  shiftedNegBin_dev_chebyshev hb hb1 hδ hc hk
    (fun t ht ↦ (by linarith [show (t : ℝ) < y from ht] : c * (k : ℝ) ≤ (k : ℝ) / b - (t : ℝ)).trans
      (by linarith [neg_le_abs ((t : ℝ) - (k : ℝ) / b)]))
    hk_bound

/-- When `0 < a ≤ b ≤ 1` and `b < (1 + ε) * a` with `0 < ε < 1`, there is an explicit threshold
`K₀ ≥ 2` such that `findKError ε a b k ≤ δ` for every `k ≥ K₀`. -/
theorem exists_findK_eventually {ε a b δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) (hgap : b < (1 + ε) * a) (hδ : 0 < δ) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → findKError ε a b k ≤ δ := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have ha1 : a ≤ 1 := hab.trans hb1
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have h1p : 0 < 1 + ε := by linarith
  have hlow_gap : (1 - ε) * b < a := by
    have h1 : (1 - ε) * b < (1 - ε) * ((1 + ε) * a) := mul_lt_mul_of_pos_left hgap h1m
    have h2 : 0 < ε ^ 2 * a := mul_pos (sq_pos_of_pos hε0) ha
    linarith [show (1 - ε) * ((1 + ε) * a) = a - ε ^ 2 * a by ring]
  set c₁ : ℝ := (1 / ((1 - ε) * b) - 1 / a) / 2
  set c₂ : ℝ := (1 / b - 1 / ((1 + ε) * a)) / 2
  have hc₁ : 0 < c₁ := by
    have := one_div_lt_one_div_of_lt (mul_pos h1m hb) hlow_gap
    dsimp only [c₁]
    linarith
  have hc₂ : 0 < c₂ := by
    have := one_div_lt_one_div_of_lt hb hgap
    dsimp only [c₂]
    linarith
  set K₀ : ℕ := max 2 (max ⌈1 / (c₁ * ((1 - ε) * b))⌉₊
    (max ⌈(1 - a) / (a ^ 2 * c₁ ^ 2 * (δ / 2))⌉₊
      ⌈(1 - b) / (b ^ 2 * c₂ ^ 2 * (δ / 2))⌉₊))
  refine ⟨K₀, le_max_left _ _, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := by omega
  have hk_b1 : 1 / (c₁ * ((1 - ε) * b)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans ((Nat.cast_le.mpr ((le_max_left _ _).trans
      ((le_max_right _ _).trans hk))))
  have hk_b2 : (1 - a) / (a ^ 2 * c₁ ^ 2 * (δ / 2)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans ((Nat.cast_le.mpr ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hk)))))
  have hk_b3 : (1 - b) / (b ^ 2 * c₂ ^ 2 * (δ / 2)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans ((Nat.cast_le.mpr ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hk)))))
  have hshift1 : c₁ * (k : ℝ) ≤ ((k : ℝ) - 1) / ((1 - ε) * b) - (k : ℝ) / a := by
    have hmul : 1 ≤ (k : ℝ) * (c₁ * ((1 - ε) * b)) :=
      (div_le_iff₀ (mul_pos hc₁ (mul_pos h1m hb))).mp hk_b1
    have h1 : 1 / ((1 - ε) * b) ≤ c₁ * (k : ℝ) := by
      rw [div_le_iff₀ (mul_pos h1m hb)]
      linarith
    have hid : ((k : ℝ) - 1) / ((1 - ε) * b) - (k : ℝ) / a =
        2 * c₁ * (k : ℝ) - 1 / ((1 - ε) * b) := by
      simp only [c₁]
      ring
    linarith
  have hshift2 : c₂ * (k : ℝ) ≤ (k : ℝ) / b - ((k : ℝ) - 1) / ((1 + ε) * a) := by
    have hid : (k : ℝ) / b - ((k : ℝ) - 1) / ((1 + ε) * a) =
        2 * c₂ * (k : ℝ) + 1 / ((1 + ε) * a) := by
      simp only [c₂]
      ring
    have hpos1 : 0 < 1 / ((1 + ε) * a) := one_div_pos.mpr (mul_pos h1p ha)
    have hpos2 : 0 < c₂ * (k : ℝ) := mul_pos hc₂ (Nat.cast_pos.mpr hk1)
    linarith
  rw [findKError_def]
  exact (add_le_add
    (shiftedNegBin_upper_tail_chebyshev ha ha1 hδ hc₁ hk1 hshift1 hk_b2)
    (shiftedNegBin_lower_tail_chebyshev hb hb1 hδ hc₂ hk1 hshift2 hk_b3)).trans_eq
    (add_halves δ)

/-- Under `0 < a ≤ b ≤ 1` and `b < (1 + ε) * a`, there exists `k ≥ 2` with
`findKError ε a b k ≤ δ`. -/
theorem exists_findK {ε a b δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) (hgap : b < (1 + ε) * a) (hδ : 0 < δ) :
    ∃ k : ℕ, 2 ≤ k ∧ findKError ε a b k ≤ δ := by
  obtain ⟨K₀, hK₀2, hK₀⟩ := exists_findK_eventually hε0 hε1 ha hab hb1 hgap hδ
  exact ⟨K₀, hK₀2, hK₀ K₀ le_rfl⟩

/-- Specification of `findK ε δ a b`: when `0 < a ≤ b ≤ 1` and `b < (1 + ε) * a`, `findK ε δ a b`
satisfies `2 ≤ findK ε δ a b` and `findKError ε a b (findK ε δ a b) ≤ δ`. -/
theorem findK_spec {ε a b δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) (hgap : b < (1 + ε) * a) (hδ : 0 < δ) :
    2 ≤ findK ε δ a b ∧ findKError ε a b (findK ε δ a b) ≤ δ := by
  rw [findK_def]
  exact Nat.sInf_mem (show {k : ℕ | 2 ≤ k ∧ findKError ε a b k ≤ δ}.Nonempty from
    exists_findK hε0 hε1 ha hab hb1 hgap hδ)

/-! ### Stage-2 Partition Grid and Sample Size `K(a)` -/

/-- For `0 < ε` and `0 < a < 1`, the Stage-2 partition has at least `1` subinterval. -/
theorem one_le_twoStagePartitionSteps {ε a : ℝ} (hε0 : 0 < ε) (ha0 : 0 < a) (ha1 : a < 1) :
    1 ≤ twoStagePartitionSteps ε a := by
  rw [twoStagePartitionSteps_def]
  have hw : 0 < min (ε * (1 - a) / 10) (ε * a / 2) :=
    lt_min (by linarith [mul_pos hε0 (sub_pos.mpr ha1)]) (by linarith [mul_pos hε0 ha0])
  exact Nat.ceil_pos.mpr (div_pos (sub_pos.mpr ha1) hw)

/-- The initial Stage-2 grid point is `a`. -/
@[simp]
theorem twoStageGrid_zero (ε a : ℝ) : twoStageGrid ε a 0 = a := by
  simp [twoStageGrid_def]

/-- The final Stage-2 grid point at index `twoStagePartitionSteps ε a` is `1`. -/
theorem twoStageGrid_last {ε a : ℝ} (hε0 : 0 < ε) (ha0 : 0 < a) (ha1 : a < 1) :
    twoStageGrid ε a (twoStagePartitionSteps ε a) = 1 := by
  have hm_pos : (0 : ℝ) < (twoStagePartitionSteps ε a : ℝ) :=
    Nat.cast_pos.mpr (one_le_twoStagePartitionSteps hε0 ha0 ha1)
  rw [twoStageGrid_def]
  field_simp [hm_pos.ne']
  ring

private lemma twoStageGrid_step_le_min {ε a : ℝ} (hε0 : 0 < ε) (ha0 : 0 < a) (ha1 : a < 1)
    (i : ℕ) :
    twoStageGrid ε a (i + 1) - twoStageGrid ε a i ≤ min (ε * (1 - a) / 10) (ε * a / 2) := by
  set w := min (ε * (1 - a) / 10) (ε * a / 2)
  have hw : 0 < w :=
    lt_min (by linarith [mul_pos hε0 (sub_pos.mpr ha1)]) (by linarith [mul_pos hε0 ha0])
  have hm_pos : (0 : ℝ) < (twoStagePartitionSteps ε a : ℝ) :=
    Nat.cast_pos.mpr (one_le_twoStagePartitionSteps hε0 ha0 ha1)
  have hdiff : twoStageGrid ε a (i + 1) - twoStageGrid ε a i =
      (1 - a) / (twoStagePartitionSteps ε a : ℝ) := by
    simp only [twoStageGrid_def, Nat.cast_add, Nat.cast_one]
    ring
  rw [hdiff, div_le_iff₀ hm_pos]
  have hceil : (1 - a) / w ≤ (twoStagePartitionSteps ε a : ℝ) := by
    rw [twoStagePartitionSteps_def]
    exact Nat.le_ceil _
  have hmul : 1 - a ≤ (twoStagePartitionSteps ε a : ℝ) * w := (div_le_iff₀ hw).mp hceil
  linarith [mul_comm (twoStagePartitionSteps ε a : ℝ) w]

/-- Every Stage-2 grid step has width at most `ε * (1 - a) / 10`. -/
theorem twoStageGrid_step_le {ε a : ℝ} (hε0 : 0 < ε) (ha0 : 0 < a) (ha1 : a < 1) (i : ℕ) :
    twoStageGrid ε a (i + 1) - twoStageGrid ε a i ≤ ε * (1 - a) / 10 :=
  (twoStageGrid_step_le_min hε0 ha0 ha1 i).trans (min_le_left _ _)

/-- The Stage-2 grid points are monotonically nondecreasing. -/
theorem twoStageGrid_mono {ε a : ℝ} (ha1 : a ≤ 1) (i : ℕ) :
    twoStageGrid ε a i ≤ twoStageGrid ε a (i + 1) := by
  simp only [twoStageGrid_def, Nat.cast_add, Nat.cast_one]
  have hnonneg : 0 ≤ (1 - a) / (twoStagePartitionSteps ε a : ℝ) :=
    div_nonneg (sub_nonneg.mpr ha1) (Nat.cast_nonneg _)
  linarith

/-- Adjacent Stage-2 grid points satisfy `a_{i+1} < (1 + ε) * aᵢ`. -/
theorem twoStageGrid_lt_one_add_mul {ε a : ℝ} (hε0 : 0 < ε) (ha0 : 0 < a) (ha1 : a < 1)
    (i : ℕ) :
    twoStageGrid ε a (i + 1) < (1 + ε) * twoStageGrid ε a i := by
  have hstep : twoStageGrid ε a (i + 1) - twoStageGrid ε a i ≤ ε * a / 2 :=
    (twoStageGrid_step_le_min hε0 ha0 ha1 i).trans (min_le_right _ _)
  have ha_le : a ≤ twoStageGrid ε a i := by
    rw [twoStageGrid_def]
    have hnonneg : 0 ≤ (i : ℝ) * ((1 - a) / (twoStagePartitionSteps ε a : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr ha1.le) (Nat.cast_nonneg _))
    linarith
  have hεa_pos : 0 < ε * a := mul_pos hε0 ha0
  have hε_mono : ε * a ≤ ε * twoStageGrid ε a i := mul_le_mul_of_nonneg_left ha_le hε0.le
  linarith

private lemma twoStageGrid_pos {ε a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (i : ℕ) :
    0 < twoStageGrid ε a i := by
  rw [twoStageGrid_def]
  have hnonneg : 0 ≤ (i : ℝ) * ((1 - a) / (twoStagePartitionSteps ε a : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr ha1) (Nat.cast_nonneg _))
  linarith

private lemma twoStageGrid_le_one {ε a : ℝ} (hε0 : 0 < ε) (ha0 : 0 < a) (ha1 : a < 1)
    {i : ℕ} (hi : i ≤ twoStagePartitionSteps ε a) :
    twoStageGrid ε a i ≤ 1 := by
  rw [← twoStageGrid_last hε0 ha0 ha1]
  obtain ⟨d, hmd⟩ := Nat.exists_eq_add_of_le hi
  rw [hmd]
  clear hi hmd
  induction d with
  | zero => simp
  | succ r ih =>
    simpa only [Nat.add_assoc] using ih.trans (twoStageGrid_mono ha1.le (i + r))

/-- For `0 < ε < 1`, `0 < a < 1`, and `0 < δ`, there exists `k ≥ 2` achieving
`findKError ε (twoStageGrid ε a i) (twoStageGrid ε a (i + 1)) k ≤ δ / 2` across every subinterval
of the Stage-2 partition of `[a, 1]`. -/
theorem exists_twoStageSampleSize {ε δ a : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hδ0 : 0 < δ) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ i < twoStagePartitionSteps ε a,
      findKError ε (twoStageGrid ε a i) (twoStageGrid ε a (i + 1)) k ≤ δ / 2 := by
  set m := twoStagePartitionSteps ε a
  have hex : ∀ i < m, ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      findKError ε (twoStageGrid ε a i) (twoStageGrid ε a (i + 1)) k ≤ δ / 2 := fun i hi ↦
    exists_findK_eventually hε0 hε1 (twoStageGrid_pos ha0 ha1.le i)
      (twoStageGrid_mono ha1.le i) (twoStageGrid_le_one hε0 ha0 ha1 (by omega))
      (twoStageGrid_lt_one_add_mul hε0 ha0 ha1 i) (half_pos hδ0)
  let f : ℕ → ℕ := fun i ↦ if hi : i < m then (hex i hi).choose else 2
  set K := max 2 ((Finset.range m).sup f)
  refine ⟨K, le_max_left _ _, fun i hi ↦ ?_⟩
  have hfi_le : f i ≤ K :=
    (Finset.le_sup (f := f) (Finset.mem_range.mpr hi)).trans (le_max_right _ _)
  have hfi_eq : f i = (hex i hi).choose := dite_eq_left hi
  rw [hfi_eq] at hfi_le
  exact (hex i hi).choose_spec.2 K hfi_le

/-- Specification of `twoStageSampleSize ε δ a`: for `0 < ε < 1`, `0 < a < 1`, and `0 < δ`,
`2 ≤ twoStageSampleSize ε δ a` and every partition subinterval has `findKError ≤ δ / 2`. -/
theorem twoStageSampleSize_spec {ε δ a : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hδ0 : 0 < δ) :
    2 ≤ twoStageSampleSize ε δ a ∧ ∀ i < twoStagePartitionSteps ε a,
      findKError ε (twoStageGrid ε a i) (twoStageGrid ε a (i + 1))
        (twoStageSampleSize ε δ a) ≤ δ / 2 := by
  rw [twoStageSampleSize_def]
  exact Nat.sInf_mem
    (show {k : ℕ | 2 ≤ k ∧ ∀ i < twoStagePartitionSteps ε a,
      findKError ε (twoStageGrid ε a i) (twoStageGrid ε a (i + 1)) k ≤ δ / 2}.Nonempty from
      exists_twoStageSampleSize hε0 hε1 ha0 ha1 hδ0)

/-- Explicit `a`-independent upper bound `max 2 (max ⌈4 / ε⌉₊ ⌈256 / (ε ^ 2 * δ)⌉₊)` on the
Stage-2 sample size `twoStageSampleSize ε δ a`. -/
def twoStageSampleSizeBound (ε δ : ℝ) : ℕ :=
  max 2 (max ⌈4 / ε⌉₊ ⌈256 / (ε ^ 2 * δ)⌉₊)

theorem twoStageSampleSizeBound_def (ε δ : ℝ) :
    twoStageSampleSizeBound ε δ = max 2 (max ⌈4 / ε⌉₊ ⌈256 / (ε ^ 2 * δ)⌉₊) := by
  rfl

private lemma findKError_le_half_of_step {ε δ aᵢ bᵢ : ℝ} {k : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (haᵢ : 0 < aᵢ) (hab : aᵢ ≤ bᵢ) (hb1 : bᵢ ≤ 1)
    (hstep : bᵢ - aᵢ ≤ ε * aᵢ / 2)
    (hk : max 2 (max ⌈4 / ε⌉₊ ⌈256 / (ε ^ 2 * δ)⌉₊) ≤ k) :
    findKError ε aᵢ bᵢ k ≤ δ / 2 := by
  have hbᵢ : 0 < bᵢ := lt_of_lt_of_le haᵢ hab
  have ha1 : aᵢ ≤ 1 := hab.trans hb1
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have h1p : 0 < 1 + ε := by linarith
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_b1 : 4 / ε ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans
      ((le_max_right _ _).trans hk)))
  have hk_b2 : 256 / (ε ^ 2 * δ) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans
      ((le_max_right _ _).trans hk)))
  have hprod_le : (1 - ε) * bᵢ ≤ (1 - ε / 2) * aᵢ := by nlinarith
  have hlow_gap : (1 - ε) * bᵢ < aᵢ := by nlinarith
  have hup_gap : bᵢ < (1 + ε) * aᵢ := by nlinarith [mul_pos hε0 haᵢ]
  set c₁ : ℝ := (1 / ((1 - ε) * bᵢ) - 1 / aᵢ) / 2
  set c₂ : ℝ := (1 / bᵢ - 1 / ((1 + ε) * aᵢ)) / 2
  have hc₁ : 0 < c₁ := by
    have := one_div_lt_one_div_of_lt (mul_pos h1m hbᵢ) hlow_gap
    dsimp only [c₁]
    linarith
  have hc₂ : 0 < c₂ := by
    have := one_div_lt_one_div_of_lt hbᵢ hup_gap
    dsimp only [c₂]
    linarith
  have hdiff1 : ε / 2 * aᵢ ≤ aᵢ - (1 - ε) * bᵢ := by linarith
  have hc₁_b : ε / 4 ≤ c₁ * ((1 - ε) * bᵢ) := by
    have heq : c₁ * ((1 - ε) * bᵢ) = (aᵢ - (1 - ε) * bᵢ) / (2 * aᵢ) := by
      simp only [c₁]
      field_simp [h1m.ne', hbᵢ.ne', haᵢ.ne']
    rw [heq, le_div_iff₀ (by positivity)]
    linarith
  have hc₁_a : ε / 4 ≤ aᵢ * c₁ := by
    have heq : aᵢ * c₁ = (aᵢ - (1 - ε) * bᵢ) / (2 * (1 - ε) * bᵢ) := by
      simp only [c₁]
      field_simp [h1m.ne', hbᵢ.ne', haᵢ.ne']
    rw [heq, le_div_iff₀ (by positivity)]
    have h2 : 2 * (1 - ε) * bᵢ ≤ 2 * aᵢ := by linarith
    nlinarith
  have hc₂_b : ε / 8 ≤ bᵢ * c₂ := by
    have heq : bᵢ * c₂ = ((1 + ε) * aᵢ - bᵢ) / (2 * (1 + ε) * aᵢ) := by
      simp only [c₂]
      field_simp [h1p.ne', hbᵢ.ne', haᵢ.ne']
    rw [heq, le_div_iff₀ (by positivity)]
    have hdiff2 : ε / 2 * aᵢ ≤ (1 + ε) * aᵢ - bᵢ := by linarith
    have h1p_lt2 : 1 + ε < 2 := by linarith
    nlinarith [mul_pos hε0 haᵢ]
  have hshift1 : c₁ * (k : ℝ) ≤ ((k : ℝ) - 1) / ((1 - ε) * bᵢ) - (k : ℝ) / aᵢ := by
    have hk_e : 1 ≤ (k : ℝ) * (ε / 4) := by
      rw [div_le_iff₀ hε0] at hk_b1
      linarith
    have h1 : 1 ≤ (k : ℝ) * (c₁ * ((1 - ε) * bᵢ)) :=
      hk_e.trans (mul_le_mul_of_nonneg_left hc₁_b hk_pos.le)
    have h2 : 1 / ((1 - ε) * bᵢ) ≤ c₁ * (k : ℝ) := by
      rw [div_le_iff₀ (mul_pos h1m hbᵢ)]
      linarith
    have hid : ((k : ℝ) - 1) / ((1 - ε) * bᵢ) - (k : ℝ) / aᵢ =
        2 * c₁ * (k : ℝ) - 1 / ((1 - ε) * bᵢ) := by
      simp only [c₁]
      ring
    linarith
  have hshift2 : c₂ * (k : ℝ) ≤ (k : ℝ) / bᵢ - ((k : ℝ) - 1) / ((1 + ε) * aᵢ) := by
    have hid : (k : ℝ) / bᵢ - ((k : ℝ) - 1) / ((1 + ε) * aᵢ) =
        2 * c₂ * (k : ℝ) + 1 / ((1 + ε) * aᵢ) := by
      simp only [c₂]
      ring
    have hpos1 : 0 < 1 / ((1 + ε) * aᵢ) := one_div_pos.mpr (mul_pos h1p haᵢ)
    have hpos2 : 0 < c₂ * (k : ℝ) := mul_pos hc₂ hk_pos
    linarith
  have hk_upper : (1 - aᵢ) / (aᵢ ^ 2 * c₁ ^ 2 * ((δ / 2) / 2)) ≤ (k : ℝ) := by
    have hdenom : ε ^ 2 * δ / 64 ≤ aᵢ ^ 2 * c₁ ^ 2 * ((δ / 2) / 2) := by
      have hsq : (ε / 4) ^ 2 ≤ (aᵢ * c₁) ^ 2 := by nlinarith
      nlinarith
    have h1 : 1 - aᵢ ≤ 1 := by linarith
    calc (1 - aᵢ) / (aᵢ ^ 2 * c₁ ^ 2 * ((δ / 2) / 2))
        ≤ 1 / (ε ^ 2 * δ / 64) :=
          div_le_div₀ (by positivity) h1 (by positivity) hdenom
      _ = 64 / (ε ^ 2 * δ) := by ring
      _ ≤ 256 / (ε ^ 2 * δ) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ (k : ℝ) := hk_b2
  have hk_lower : (1 - bᵢ) / (bᵢ ^ 2 * c₂ ^ 2 * ((δ / 2) / 2)) ≤ (k : ℝ) := by
    have hdenom : ε ^ 2 * δ / 256 ≤ bᵢ ^ 2 * c₂ ^ 2 * ((δ / 2) / 2) := by
      have hsq : (ε / 8) ^ 2 ≤ (bᵢ * c₂) ^ 2 := by nlinarith
      nlinarith
    have h1 : 1 - bᵢ ≤ 1 := by linarith
    calc (1 - bᵢ) / (bᵢ ^ 2 * c₂ ^ 2 * ((δ / 2) / 2))
        ≤ 1 / (ε ^ 2 * δ / 256) :=
          div_le_div₀ (by positivity) h1 (by positivity) hdenom
      _ = 256 / (ε ^ 2 * δ) := by ring
      _ ≤ (k : ℝ) := hk_b2
  rw [findKError_def]
  exact (add_le_add
    (shiftedNegBin_upper_tail_chebyshev haᵢ ha1 (half_pos hδ0) hc₁ hk1 hshift1 hk_upper)
    (shiftedNegBin_lower_tail_chebyshev hbᵢ hb1 (half_pos hδ0) hc₂ hk1 hshift2 hk_lower)).trans_eq
    (add_halves (δ / 2))

/-- Uniform upper bound `twoStageSampleSize ε δ a ≤ twoStageSampleSizeBound ε δ` for all
`0 < ε < 1`, `0 < a < 1`, and `0 < δ`. -/
theorem twoStageSampleSize_le_bound {ε δ a : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hδ0 : 0 < δ) :
    twoStageSampleSize ε δ a ≤ twoStageSampleSizeBound ε δ := by
  rw [twoStageSampleSize_def, twoStageSampleSizeBound_def]
  refine Nat.sInf_le ⟨le_max_left _ _, fun i hi ↦ ?_⟩
  have hstep : twoStageGrid ε a (i + 1) - twoStageGrid ε a i ≤ ε * a / 2 :=
    (twoStageGrid_step_le_min hε0 ha0 ha1 i).trans (min_le_right _ _)
  have ha_le : a ≤ twoStageGrid ε a i := by
    rw [twoStageGrid_def]
    have hnonneg : 0 ≤ (i : ℝ) * ((1 - a) / (twoStagePartitionSteps ε a : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr ha1.le) (Nat.cast_nonneg _))
    linarith
  have hstep_i : twoStageGrid ε a (i + 1) - twoStageGrid ε a i ≤ ε * twoStageGrid ε a i / 2 := by
    have := mul_le_mul_of_nonneg_left ha_le hε0.le
    linarith
  exact findKError_le_half_of_step hε0 hε1 hδ0 (twoStageGrid_pos ha0 ha1.le i)
    (twoStageGrid_mono ha1.le i) (twoStageGrid_le_one hε0 ha0 ha1 (by omega)) hstep_i le_rfl

/-! ### Measurability of `twoStageSampleSize` -/

private lemma measurable_shiftedNegBinMeasure_real_singleton (k t : ℕ) :
    Measurable fun p : ℝ ↦ (shiftedNegBinMeasure k p).real {t} := by
  by_cases htk : t < k
  · have h0 : (fun p : ℝ ↦ (shiftedNegBinMeasure k p).real {t}) = fun _ ↦ 0 := by
      ext p
      exact shiftedNegBinMeasure_real_singleton_of_lt htk p
    rw [h0]
    exact measurable_const
  · set n := t - k
    have hnk : n + k = t := Nat.sub_add_cancel (Nat.not_lt.mp htk)
    have heq : (fun p : ℝ ↦ (shiftedNegBinMeasure k p).real {t}) =
        fun p : ℝ ↦ if p ∈ Ioc (0 : ℝ) 1 then
          (Nat.choose (n + k - 1) n : ℝ) * p ^ k * (1 - p) ^ n else 0 := by
      ext p
      by_cases hp : p ∈ Ioc (0 : ℝ) 1
      · rw [ite_eq_left hp, ← hnk]
        exact shiftedNegBinMeasure_real_singleton_add hp.1 hp.2
      · rw [ite_eq_right hp]
        have hinv : ¬ (0 ≤ (k : ℝ) ∧ 0 < p ∧ p ≤ 1) := by
          simp only [mem_Ioc] at hp
          tauto
        rw [shiftedNegBinMeasure_def,
          TauCeti.Probability.negativeBinomialMeasure_eq_zero_of_invalid hinv,
          Measure.map_zero]
        simp
    rw [heq]
    exact Measurable.ite measurableSet_Ioc (by fun_prop) measurable_const

private lemma isFiniteMeasure_shiftedNegBinMeasure (k : ℕ) (p : ℝ) :
    IsFiniteMeasure (shiftedNegBinMeasure k p) := by
  by_cases hp : 0 < p ∧ p ≤ 1
  · have := isProbabilityMeasure_shiftedNegBinMeasure (k := k) hp.1 hp.2
    infer_instance
  · have hinv : ¬ (0 ≤ (k : ℝ) ∧ 0 < p ∧ p ≤ 1) := by tauto
    rw [shiftedNegBinMeasure_def,
      TauCeti.Probability.negativeBinomialMeasure_eq_zero_of_invalid hinv,
      Measure.map_zero]
    infer_instance

private lemma measureReal_nat_eq_tsum (μ : Measure ℕ) [IsFiniteMeasure μ] (S : Set ℕ)
    [DecidablePred (· ∈ S)] :
    μ.real S = ∑' t : ℕ, if t ∈ S then μ.real {t} else 0 := by
  have hS : S = ⋃ t : ℕ, {x : ℕ | x = t ∧ x ∈ S} := by
    ext x
    simp
  have hdisj : Pairwise fun t₁ t₂ : ℕ ↦
      Disjoint {x : ℕ | x = t₁ ∧ x ∈ S} {x : ℕ | x = t₂ ∧ x ∈ S} := by
    intro t₁ t₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨rfl, _⟩ ⟨ht2, _⟩
    exact hne ht2
  have hmeas (t : ℕ) : MeasurableSet {x : ℕ | x = t ∧ x ∈ S} := trivial
  rw [Measure.real]
  conv_lhs => rw [hS]
  rw [measure_iUnion hdisj hmeas, ENNReal.tsum_toReal_eq (fun t ↦ measure_ne_top μ _)]
  congr 1 with t
  by_cases ht : t ∈ S
  · have hset : {x : ℕ | x = t ∧ x ∈ S} = {t} := by
      ext x
      simp only [mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ ht⟩⟩
    rw [hset, ite_eq_left ht, Measure.real]
  · have hset : {x : ℕ | x = t ∧ x ∈ S} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hx⟩
      exact ht hx
    rw [hset, ite_eq_right ht, measure_empty, ENNReal.toReal_zero]

private lemma measurable_shiftedNegBin_lt (k : ℕ) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a : ℝ ↦ (shiftedNegBinMeasure k (f a)).real {t : ℕ | (t : ℝ) < g a} := by
  have heq : (fun a : ℝ ↦ (shiftedNegBinMeasure k (f a)).real {t : ℕ | (t : ℝ) < g a}) =
      fun a : ℝ ↦ ∑' t : ℕ,
        if (t : ℝ) < g a then (shiftedNegBinMeasure k (f a)).real {t} else 0 := by
    ext a
    have := isFiniteMeasure_shiftedNegBinMeasure k (f a)
    exact measureReal_nat_eq_tsum (shiftedNegBinMeasure k (f a)) _
  rw [heq]
  refine Measurable.tsum fun t ↦ ?_
  exact Measurable.ite (measurableSet_lt measurable_const hg)
    ((measurable_shiftedNegBinMeasure_real_singleton k t).comp hf) measurable_const

private lemma measurable_shiftedNegBin_gt (k : ℕ) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a : ℝ ↦ (shiftedNegBinMeasure k (f a)).real {t : ℕ | g a < (t : ℝ)} := by
  have heq : (fun a : ℝ ↦ (shiftedNegBinMeasure k (f a)).real {t : ℕ | g a < (t : ℝ)}) =
      fun a : ℝ ↦ ∑' t : ℕ,
        if g a < (t : ℝ) then (shiftedNegBinMeasure k (f a)).real {t} else 0 := by
    ext a
    have := isFiniteMeasure_shiftedNegBinMeasure k (f a)
    exact measureReal_nat_eq_tsum (shiftedNegBinMeasure k (f a)) _
  rw [heq]
  refine Measurable.tsum fun t ↦ ?_
  exact Measurable.ite (measurableSet_lt hg measurable_const)
    ((measurable_shiftedNegBinMeasure_real_singleton k t).comp hf) measurable_const

private lemma measurable_findKError (ε : ℝ) (k : ℕ) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a : ℝ ↦ findKError ε (f a) (g a) k := by
  simp only [findKError_def]
  exact (measurable_shiftedNegBin_gt k hf (by fun_prop)).add
    (measurable_shiftedNegBin_lt k hg (by fun_prop))

private lemma measurable_twoStagePartitionSteps (ε : ℝ) :
    Measurable (twoStagePartitionSteps ε) := by
  have hinner : Measurable fun a : ℝ ↦ (1 - a) / min (ε * (1 - a) / 10) (ε * a / 2) := by
    fun_prop
  have hceil : Measurable (Nat.ceil : ℝ → ℕ) :=
    Monotone.measurable fun _ _ h ↦ Nat.ceil_mono h
  have hfun : twoStagePartitionSteps ε =
      fun a : ℝ ↦ ⌈(1 - a) / min (ε * (1 - a) / 10) (ε * a / 2)⌉₊ :=
    funext (twoStagePartitionSteps_def ε)
  rw [hfun]
  exact hceil.comp hinner

private lemma measurable_twoStageGrid (ε : ℝ) (i : ℕ) :
    Measurable fun a : ℝ ↦ twoStageGrid ε a i := by
  have hm : Measurable fun a : ℝ ↦ (twoStagePartitionSteps ε a : ℝ) :=
    measurable_from_nat.comp (measurable_twoStagePartitionSteps ε)
  simp only [twoStageGrid_def]
  fun_prop

/-- The adaptive Stage-2 sample size `twoStageSampleSize ε δ : ℝ → ℕ` is Borel measurable. -/
theorem measurable_twoStageSampleSize (ε δ : ℝ) :
    Measurable (twoStageSampleSize ε δ) := by
  let P_k : ℕ → ℝ → Prop := fun k a ↦
    2 ≤ k ∧ ∀ i < twoStagePartitionSteps ε a,
      findKError ε (twoStageGrid ε a i) (twoStageGrid ε a (i + 1)) k ≤ δ / 2
  have hmeas_Pk (k : ℕ) : MeasurableSet {a : ℝ | P_k k a} := by
    have hset : {a : ℝ | P_k k a} = {a : ℝ | 2 ≤ k} ∩
        ⋂ i : ℕ, ({a : ℝ | twoStagePartitionSteps ε a ≤ i} ∪
          {a : ℝ | findKError ε (twoStageGrid ε a i) (twoStageGrid ε a (i + 1)) k ≤ δ / 2}) := by
      ext a
      simp only [P_k, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union]
      constructor
      · rintro ⟨hk2, hall⟩
        refine ⟨hk2, fun i ↦ ?_⟩
        rcases le_or_gt (twoStagePartitionSteps ε a) i with hge | hlt
        · exact Or.inl hge
        · exact Or.inr (hall i hlt)
      · rintro ⟨hk2, hall⟩
        refine ⟨hk2, fun i hi ↦ ?_⟩
        rcases hall i with hge | hle
        · omega
        · exact hle
    rw [hset]
    refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun i ↦ ?_)
    exact (measurableSet_le (measurable_twoStagePartitionSteps ε) measurable_const).union
      (measurableSet_le (measurable_findKError ε k (measurable_twoStageGrid ε i)
        (measurable_twoStageGrid ε (i + 1))) measurable_const)
  have hfun : twoStageSampleSize ε δ = fun a : ℝ ↦ sInf {k : ℕ | P_k k a} :=
    funext (twoStageSampleSize_def ε δ)
  rw [hfun]
  refine measurable_to_countable' fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · change MeasurableSet {a : ℝ | sInf {k : ℕ | P_k k a} = 0}
    have hzero : {a : ℝ | sInf {k : ℕ | P_k k a} = 0} = (⋃ k : ℕ, {a : ℝ | P_k k a})ᶜ := by
      ext a
      simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion]
      constructor
      · intro h0 ⟨k, hk⟩
        have hne : {m : ℕ | P_k m a}.Nonempty := ⟨k, hk⟩
        have hmem := Nat.sInf_mem hne
        rw [h0] at hmem
        have : 2 ≤ 0 := hmem.1
        omega
      · intro hnone
        have hemp : {m : ℕ | P_k m a} = ∅ := by
          ext m
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun hm ↦ hnone ⟨m, hm⟩
        rw [hemp, Nat.sInf_empty]
    rw [hzero]
    exact (MeasurableSet.iUnion hmeas_Pk).compl
  · change MeasurableSet {a : ℝ | sInf {k : ℕ | P_k k a} = n}
    have hpos : {a : ℝ | sInf {k : ℕ | P_k k a} = n} =
        {a : ℝ | P_k n a} ∩ ⋂ m ∈ Finset.range n, {a : ℝ | P_k m a}ᶜ := by
      ext a
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_range, mem_compl_iff]
      constructor
      · intro hsn
        have hne : {m : ℕ | P_k m a}.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Nat.sInf_empty] at hsn
          exact hn0 hsn.symm
        have hmem : P_k n a := hsn ▸ Nat.sInf_mem hne
        refine ⟨hmem, fun m hm hPm ↦ ?_⟩
        have hle : sInf {k : ℕ | P_k k a} ≤ m := Nat.sInf_le hPm
        omega
      · rintro ⟨hPn, hmin⟩
        refine le_antisymm (Nat.sInf_le hPn) ?_
        refine le_csInf ⟨n, hPn⟩ fun m hm ↦ ?_
        by_contra hlt
        push Not at hlt
        exact hmin m hlt hm
    rw [hpos]
    exact (hmeas_Pk n).inter
      (MeasurableSet.biInter (Set.to_countable _) fun m _ ↦ (hmeas_Pk m).compl)

/-! ### Theorem 2.2: End-to-End `(ε, δ)`-RAS Guarantee for `two_stage_dklr` -/

/-- Two-stage `(ε, δ)`-ras guarantee parameterized by an arbitrary adaptive family
`S₂ k ~ NegBin(k, p)` independent of the positive `(√ε, δ / 2)`-ras Stage-1 estimator `pHat₁`. -/
theorem twoStageDklr_negBin_isRas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p ε δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    {pHat₁ : Ω → ℝ} (hpHat₁_meas : Measurable pHat₁)
    (hpHat₁_pos : ∀ᵐ ω ∂P, 0 < pHat₁ ω)
    (hStage1 : IsRas p (Real.sqrt ε) (δ / 2) P pHat₁)
    {S₂ : ℕ → Ω → ℕ}
    (hS₂_law : ∀ k, 1 ≤ k → HasLaw (S₂ k) (shiftedNegBinMeasure k p) P)
    (hStage12_indep : IndepFun pHat₁ (fun ω k ↦ S₂ k ω) P) :
    IsRas p ε δ P (fun ω ↦
      if 1 ≤ twoStageLowerBound ε (pHat₁ ω) then 1
      else
        let k := twoStageSampleSize ε δ (twoStageLowerBound ε (pHat₁ ω))
        dklrEstimator k (S₂ k ω : ℝ)) := by
  have h1sq_pos : 0 < 1 + Real.sqrt ε := by positivity
  let a : Ω → ℝ := fun ω ↦ twoStageLowerBound ε (pHat₁ ω)
  let K : Ω → ℕ := fun ω ↦ twoStageSampleSize ε δ (a ω)
  let est : Ω → ℝ := fun ω ↦
    if 1 ≤ a ω then 1 else dklrEstimator (K ω) (S₂ (K ω) ω : ℝ)
  have ha_meas : Measurable a := by
    simp only [a, twoStageLowerBound_def]
    exact hpHat₁_meas.div_const _
  have hK_meas : Measurable K := (measurable_twoStageSampleSize ε δ).comp ha_meas
  let E : ℕ → Set Ω := fun k ↦ {ω | K ω = k ∧ 0 < a ω ∧ a ω ≤ p ∧ a ω < 1}
  let F : ℕ → Set Ω := fun k ↦ {ω | |dklrEstimator k (S₂ k ω : ℝ) / p - 1| > ε}
  have hstage1_fail : P.real {ω | p < a ω} ≤ δ / 2 := by
    have hsub : {ω | p < a ω} ⊆ {ω | |pHat₁ ω / p - 1| > Real.sqrt ε} := by
      intro ω hω
      simp only [mem_ofPred_eq, a, twoStageLowerBound_def, gt_iff_lt] at hω ⊢
      have h1 : p * (1 + Real.sqrt ε) < pHat₁ ω := (lt_div_iff₀ h1sq_pos).mp hω
      have h2 : 1 + Real.sqrt ε < pHat₁ ω / p := (lt_div_iff₀ hp0).mpr (by linarith)
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    exact (measureReal_mono hsub).trans ((isRas_iff _ _ _ _ _).mp hStage1)
  have hdecomp_ae : {ω | |est ω / p - 1| > ε} ≤ᵐ[P] ({ω | p < a ω} ∪ ⋃ k : ℕ, (E k ∩ F k)) := by
    filter_upwards [hpHat₁_pos] with ω hpos hω
    simp only [mem_ofPred_eq, gt_iff_lt, mem_union, mem_iUnion, mem_inter_iff, est, E, F] at hω ⊢
    have ha_pos : 0 < a ω := by
      simp only [a, twoStageLowerBound_def]
      exact div_pos hpos h1sq_pos
    rcases lt_or_ge p (a ω) with hlt | hge
    · exact Or.inl hlt
    · right
      have ha_lt1 : a ω < 1 := by
        by_cases hp_eq1 : p = 1
        · subst hp_eq1
          by_contra h1
          push Not at h1
          have h1' : 1 ≤ a ω := h1
          simp only [ite_eq_left h1'] at hω
          have hzero : |(1 : ℝ) / 1 - 1| = 0 := by norm_num
          rw [hzero] at hω
          linarith
        · exact lt_of_le_of_lt hge (lt_of_le_of_ne hp1 hp_eq1)
      have hnot1 : ¬ 1 ≤ a ω := not_le_of_gt ha_lt1
      simp only [ite_eq_right hnot1] at hω
      exact ⟨K ω, ⟨rfl, ha_pos, hge, ha_lt1⟩, hω⟩
  have hterm_le (k : ℕ) : P.real (E k ∩ F k) ≤ P.real {ω | K ω = k} * (δ / 2) := by
    let S_k : Set ℝ := {x : ℝ | twoStageSampleSize ε δ (twoStageLowerBound ε x) = k ∧
      0 < twoStageLowerBound ε x ∧ twoStageLowerBound ε x ≤ p ∧ twoStageLowerBound ε x < 1}
    let T_k : Set (ℕ → ℕ) := {r : ℕ → ℕ | |dklrEstimator k (r k : ℝ) / p - 1| > ε}
    have hlb_meas : Measurable (twoStageLowerBound ε) := by
      have hfun : twoStageLowerBound ε = fun x : ℝ ↦ x / (1 + Real.sqrt ε) :=
        funext (twoStageLowerBound_def ε)
      rw [hfun]
      exact measurable_id.div_const _
    have hk_meas : Measurable fun x : ℝ ↦ twoStageSampleSize ε δ (twoStageLowerBound ε x) :=
      (measurable_twoStageSampleSize ε δ).comp hlb_meas
    have hS_meas : MeasurableSet S_k :=
      (hk_meas (measurableSet_singleton k)).inter
        ((measurableSet_lt measurable_const hlb_meas).inter
          ((measurableSet_le hlb_meas measurable_const).inter
            (measurableSet_lt hlb_meas measurable_const)))
    have hT_meas : MeasurableSet T_k := by
      have hm : Measurable fun r : ℕ → ℕ ↦ (r k : ℝ) :=
        measurable_from_nat.comp (measurable_pi_apply k)
      simp only [T_k, dklrEstimator_def]
      exact measurableSet_lt measurable_const (by fun_prop)
    have hEF_eq : E k ∩ F k = (pHat₁ ⁻¹' S_k) ∩ ((fun ω j ↦ S₂ j ω) ⁻¹' T_k) := rfl
    have hind_mul : P.real (E k ∩ F k) = P.real (E k) * P.real (F k) := by
      rw [hEF_eq, Measure.real, Measure.real, Measure.real,
        hStage12_indep.measure_inter_preimage_eq_mul S_k T_k hS_meas hT_meas, ENNReal.toReal_mul]
      rfl
    rcases (E k).eq_empty_or_nonempty with hemp | ⟨ω₀, hω₀⟩
    · simp only [hemp, empty_inter, measureReal_empty]
      exact mul_nonneg measureReal_nonneg (half_pos hδ0).le
    · obtain ⟨hK₀, ha₀_pos, ha₀_p, ha₀_lt1⟩ := hω₀
      have hspec := twoStageSampleSize_spec hε0 hε1 ha₀_pos ha₀_lt1 hδ0
      change 2 ≤ K ω₀ ∧ ∀ i < twoStagePartitionSteps ε (a ω₀),
        findKError ε (twoStageGrid ε (a ω₀) i) (twoStageGrid ε (a ω₀) (i + 1)) (K ω₀) ≤ δ / 2
        at hspec
      rw [hK₀] at hspec
      have hras_F : IsRas p ε (δ / 2) P (fun ω ↦ dklrEstimator k (S₂ k ω : ℝ)) :=
        dklr_partition_isRas hspec.1 (one_le_twoStagePartitionSteps hε0 ha₀_pos ha₀_lt1)
          hε0 hε1 ha₀_pos (twoStageGrid ε (a ω₀)) (twoStageGrid_zero ε (a ω₀))
          (twoStageGrid_last hε0 ha₀_pos ha₀_lt1)
          (fun i _ ↦ twoStageGrid_mono ha₀_lt1.le i)
          hspec.2 ha₀_p hp1 (hS₂_law k (by omega))
      rw [isRas_iff] at hras_F
      rw [hind_mul]
      exact mul_le_mul (measureReal_mono fun _ h ↦ h.1) hras_F
        measureReal_nonneg measureReal_nonneg
  have hdisj : Pairwise fun m n : ℕ ↦ Disjoint {ω | K ω = m} {ω | K ω = n} := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro ω hm hn
    exact hmn (hm.symm.trans hn)
  have huniv : (⋃ k : ℕ, {ω | K ω = k}) = univ := by
    ext ω
    simp
  have hsum_enn : (∑' k : ℕ, P {ω | K ω = k}) = 1 := by
    rw [← measure_iUnion hdisj (fun k ↦ hK_meas (measurableSet_singleton k)), huniv, measure_univ]
  have hsum_real : (∑' k : ℕ, P.real {ω | K ω = k}) = 1 := by
    change (∑' k : ℕ, (P {ω | K ω = k}).toReal) = 1
    rw [← ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top P _), hsum_enn, ENNReal.toReal_one]
  have hsumm_K : Summable fun k : ℕ ↦ P.real {ω | K ω = k} :=
    ENNReal.summable_toReal (hsum_enn ▸ ENNReal.one_ne_top)
  have hsumm_EF : Summable fun k : ℕ ↦ P.real (E k ∩ F k) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hterm_le (hsumm_K.mul_right (δ / 2))
  have hsum_stage2 : P.real (⋃ k : ℕ, (E k ∩ F k)) ≤ δ / 2 := by
    have htsum_ne_top : (∑' k : ℕ, P (E k ∩ F k)) ≠ ⊤ := by
      have heq : (∑' k : ℕ, P (E k ∩ F k)) =
          ENNReal.ofReal (∑' k : ℕ, (P (E k ∩ F k)).toReal) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsumm_EF]
        congr 1 with k
        exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      rw [heq]
      exact ENNReal.ofReal_ne_top
    calc P.real (⋃ k : ℕ, (E k ∩ F k))
        ≤ (∑' k : ℕ, P (E k ∩ F k)).toReal :=
          ENNReal.toReal_mono htsum_ne_top (measure_iUnion_le _)
      _ = ∑' k : ℕ, P.real (E k ∩ F k) :=
          ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top P _)
      _ ≤ ∑' k : ℕ, P.real {ω | K ω = k} * (δ / 2) :=
          Summable.tsum_le_tsum hterm_le hsumm_EF (hsumm_K.mul_right (δ / 2))
      _ = (∑' k : ℕ, P.real {ω | K ω = k}) * (δ / 2) := hsumm_K.tsum_mul_right (δ / 2)
      _ = δ / 2 := by rw [hsum_real, one_mul]
  rw [isRas_iff]
  calc P.real {ω | |est ω / p - 1| > ε}
      ≤ P.real ({ω | p < a ω} ∪ ⋃ k : ℕ, (E k ∩ F k)) := by
        rw [Measure.real, Measure.real]
        exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hdecomp_ae)
    _ ≤ P.real {ω | p < a ω} + P.real (⋃ k : ℕ, (E k ∩ F k)) := measureReal_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hstage1_fail hsum_stage2
    _ = δ := add_halves δ

/-- **Theorem 2.2 (`thm:unnamed-chunk-2`, `arXiv:2210.12861v1`)**: Given a positive
`(√ε, δ / 2)`-ras Stage-1 estimator `pHat₁` for `p ∈ (0, 1]` and an independent sequence `R` of
iid `Geo(p)` trials, the two-stage estimator `twoStageDklrEstimator ε δ pHat₁ R` is an
`(ε, δ)`-randomized approximation scheme for `p`. -/
theorem twoStageDklr_isRas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p ε δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    {pHat₁ : Ω → ℝ} (hpHat₁_meas : Measurable pHat₁)
    (hpHat₁_pos : ∀ᵐ ω ∂P, 0 < pHat₁ ω)
    (hStage1 : IsRas p (Real.sqrt ε) (δ / 2) P pHat₁)
    {R : ℕ → Ω → ℕ}
    (hR_indep : iIndepFun R P)
    (hR_law : ∀ i, HasLaw (R i) (shiftedGeoMeasure p) P)
    (hStage12_indep : IndepFun pHat₁ (fun ω i ↦ R i ω) P) :
    IsRas p ε δ P (twoStageDklrEstimator ε δ pHat₁ R) := by
  let S₂ : ℕ → Ω → ℕ := fun k ω ↦ ∑ i ∈ Finset.range k, R i ω
  have hS₂_law : ∀ k, 1 ≤ k → HasLaw (S₂ k) (shiftedNegBinMeasure k p) P := fun k _ ↦
    hasLaw_sum_iid_shiftedGeoMeasure hp0 hp1 hR_indep hR_law k
  have hS₂_indep : IndepFun pHat₁ (fun ω k ↦ S₂ k ω) P :=
    hStage12_indep.comp measurable_id
      (measurable_pi_iff.mpr fun k ↦ Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  have heq : twoStageDklrEstimator ε δ pHat₁ R = fun ω ↦
      if 1 ≤ twoStageLowerBound ε (pHat₁ ω) then 1
      else
        let k := twoStageSampleSize ε δ (twoStageLowerBound ε (pHat₁ ω))
        dklrEstimator k (S₂ k ω : ℝ) := by
    ext ω
    simp only [twoStageDklrEstimator_def, S₂]
  rw [heq]
  exact twoStageDklr_negBin_isRas hp0 hp1 hε0 hε1 hδ0 hpHat₁_meas hpHat₁_pos hStage1 hS₂_law
    hS₂_indep

/-- End-to-end `(ε, δ)`-ras guarantee when Stage 1 runs `GBAS` with sample count
`gbasSampleSize (√ε) (δ / 2)` on `M₁ ~ Gamma(k₁, p)` independent of `R`. -/
theorem twoStageDklr_gbas_isRas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p ε δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    {M₁ : Ω → ℝ} (hM₁_meas : Measurable M₁)
    (hM₁_law : HasLaw M₁
      (ProbabilityTheory.gammaMeasure (gbasSampleSize (Real.sqrt ε) (δ / 2) : ℝ) p) P)
    {R : ℕ → Ω → ℕ}
    (hR_indep : iIndepFun R P)
    (hR_law : ∀ i, HasLaw (R i) (shiftedGeoMeasure p) P)
    (hM₁R_indep : IndepFun M₁ (fun ω i ↦ R i ω) P) :
    IsRas p ε δ P
      (twoStageDklrEstimator ε δ
        (fun ω ↦ gbasEstimator (gbasSampleSize (Real.sqrt ε) (δ / 2)) (M₁ ω)) R) := by
  have hsq0 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hd2 : 0 < δ / 2 := half_pos hδ0
  set k₁ := gbasSampleSize (Real.sqrt ε) (δ / 2)
  have hk₁_spec := gbasSampleSize_spec hsq0 hd2
  have hk₁_sub_pos : 0 < (k₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁_spec.1
    linarith
  have hgbas_meas : Measurable fun x : ℝ ↦ gbasEstimator k₁ x := by
    simp only [gbasEstimator_def]
    fun_prop
  have hpHat₁_meas : Measurable fun ω ↦ gbasEstimator k₁ (M₁ ω) := hgbas_meas.comp hM₁_meas
  have hpHat₁_pos : ∀ᵐ ω ∂P, 0 < gbasEstimator k₁ (M₁ ω) := by
    filter_upwards [ae_of_ae_map hM₁_law.aemeasurable
      (hM₁_law.map_eq.symm ▸ TauCeti.Probability.ae_pos_gammaMeasure (k₁ : ℝ) p)] with ω hM₁_pos
    simp only [gbasEstimator_def]
    exact div_pos hk₁_sub_pos hM₁_pos
  have hStage1 : IsRas p (Real.sqrt ε) (δ / 2) P (fun ω ↦ gbasEstimator k₁ (M₁ ω)) :=
    gbasSampleSize_isRas hp0 hsq0 hd2 hM₁_law
  have hStage12_indep : IndepFun (fun ω ↦ gbasEstimator k₁ (M₁ ω)) (fun ω i ↦ R i ω) P :=
    hM₁R_indep.comp hgbas_meas measurable_id
  exact twoStageDklr_isRas hp0 hp1 hε0 hε1 hδ0 hpHat₁_meas hpHat₁_pos hStage1
    hR_indep hR_law hStage12_indep

/-- Non-vacuity witness for `twoStageDklr_gbas_isRas`: on the product probability space
`Gamma(k₁, p) × Geo(p)^ℕ`, coordinate projections `M₁ = Prod.fst` and `R i ω = ω.2 i` satisfy
all hypotheses and the `(ε, δ)`-ras conclusion of Theorem 2.2. -/
theorem exists_twoStageDklr_witness {p ε δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) :
    let k₁ := gbasSampleSize (Real.sqrt ε) (δ / 2)
    let P : Measure (ℝ × (ℕ → ℕ)) :=
      (ProbabilityTheory.gammaMeasure (k₁ : ℝ) p).prod
        (Measure.infinitePi fun _ : ℕ ↦ shiftedGeoMeasure p)
    ∃ (M₁ : ℝ × (ℕ → ℕ) → ℝ) (R : ℕ → ℝ × (ℕ → ℕ) → ℕ),
      IsProbabilityMeasure P ∧ Measurable M₁ ∧
        HasLaw M₁ (ProbabilityTheory.gammaMeasure (k₁ : ℝ) p) P ∧
        (∀ i, Measurable (R i)) ∧ iIndepFun R P ∧
        (∀ i, HasLaw (R i) (shiftedGeoMeasure p) P) ∧
        IndepFun M₁ (fun ω i ↦ R i ω) P ∧
        IsRas p ε δ P
          (twoStageDklrEstimator ε δ (fun ω ↦ gbasEstimator k₁ (M₁ ω)) R) := by
  intro k₁ P
  have hk₁_spec := gbasSampleSize_spec (Real.sqrt_pos.mpr hε0) (half_pos hδ0)
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by
    have : (2 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁_spec.1
    linarith
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (k₁ : ℝ) p) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk₁_pos hp0
  have : IsProbabilityMeasure (shiftedGeoMeasure p) :=
    isProbabilityMeasure_shiftedGeoMeasure hp0 hp1
  have : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ shiftedGeoMeasure p) :=
    inferInstance
  have : IsProbabilityMeasure P := inferInstance
  have hR_meas : ∀ i : ℕ, Measurable (fun ω : ℝ × (ℕ → ℕ) ↦ ω.2 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_snd
  have hR_law : ∀ i : ℕ, HasLaw (fun ω : ℝ × (ℕ → ℕ) ↦ ω.2 i) (shiftedGeoMeasure p) P := by
    intro i
    refine ⟨(hR_meas i).aemeasurable, ?_⟩
    change Measure.map ((fun x : ℕ → ℕ ↦ x i) ∘ Prod.snd) P = shiftedGeoMeasure p
    rw [← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod]
    simp [Measure.infinitePi_map_eval]
  have hR_indep : iIndepFun (fun i (ω : ℝ × (ℕ → ℕ)) ↦ ω.2 i) P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hR_law (by fun_prop)).mpr
      MeasureTheory.measurePreserving_snd.hasLaw
  have hM₁_law : HasLaw (Prod.fst : ℝ × (ℕ → ℕ) → ℝ)
      (ProbabilityTheory.gammaMeasure (k₁ : ℝ) p) P :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have hM₁R : IndepFun (Prod.fst : ℝ × (ℕ → ℕ) → ℝ) (fun (ω : ℝ × (ℕ → ℕ)) i ↦ ω.2 i) P := by
    change IndepFun (fun ω : ℝ × (ℕ → ℕ) ↦ id ω.1) (fun ω : ℝ × (ℕ → ℕ) ↦ id ω.2) P
    exact ProbabilityTheory.indepFun_prod measurable_id measurable_id
  exact ⟨Prod.fst, fun i ω ↦ ω.2 i, inferInstance, measurable_fst, hM₁_law, hR_meas,
    hR_indep, hR_law, hM₁R,
    twoStageDklr_gbas_isRas hp0 hp1 hε0 hε1 hδ0 measurable_fst hM₁_law
      hR_indep hR_law hM₁R⟩

end Papers.arxiv_2210_12861

end
