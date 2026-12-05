module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Pettie, Dingyu Wang, "Simpler and
   Better Cardinality Estimators for HyperLogLog and PCSA", arXiv:2208.10578,
   https://arxiv.org/abs/2208.10578. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10578.Dartboard
public import Papers.arxiv_2208_10578.Integrals
public import Papers.arxiv_2208_10578.ScaleInvariance

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2208_10578.AsymptoticGRA

/-!
# Generalized Remaining Area for the LogLog Sketch (`arXiv:2208.10578`, Section 4)

This module formalizes Section 4 (`main.tex:776-908`) of Seth Pettie and Dingyu Wang,
*Simpler and Better Cardinality Estimators for HyperLogLog and PCSA* (`arXiv:2208.10578`):

- Random-offset LogLog probability space `(R, N)` with `R_i ~ i.i.d. Unif[0, 1)` independent of
  the Poisson dartboard `N ~ dartboardLaw λ`.
- Highest occupied cell `X_λ^{(i)} = sInf {k : ℤ | N (dartboardUpperStrip m i (R i) k) = 0}`
  and subsketch `τ`-GRA `A_{λ;τ}^{(i)} = 2 ^ (-τ * (R_i + X_λ^{(i)}))`.
- Geometric cell-sum identity (`main.tex:784`).
- Lemma 1 (`logLog_tail_prob`, `main.tex:804-809`).
- Lemma 2 (`logLog_isTauScaleInvariant`, `main.tex:823-826`).
- Proposition 1 (`prop_ll`, `main.tex:838-843`).
- Theorem 3 (`thm_ll`, `main.tex:872-882`): scale-invariance, asymptotic unbiasedness, and
  asymptotic normalized relative variance `logLogLimVar τ`.

## Main definitions

- `Papers.arxiv_2208_10578.logLogMeasure`: product probability measure for random offsets and
  the Poisson dartboard.
- `Papers.arxiv_2208_10578.highestOccupiedCell`: integer index of the highest occupied cell.
- `Papers.arxiv_2208_10578.logLogSubsketchGRA`: subsketch `τ`-generalized remaining area.
- `Papers.arxiv_2208_10578.logLogEstimator`: bias-normalized LogLog `τ`-GRA estimator.

## Main results

- `logLog_cell_sum_eq`: geometric cell-sum identity (`main.tex:784`).
- `logLog_tail_prob`: Lemma 1 (`main.tex:804-809`).
- `logLog_isTauScaleInvariant`: Lemma 2 (`main.tex:823-826`).
- `prop_ll`: Proposition 1 (`main.tex:838-843`).
- `thm_ll`: Theorem 3 (`main.tex:872-882`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2208_10578

/-! ### Definitions for the random-offset LogLog sketch -/

/-- Joint probability measure for an `m`-subsketch LogLog sketch at cardinality `λ`:
uniform i.i.d. offsets `R ∈ [0, 1)^m` independent of the Poisson dartboard `dartboardLaw lam`. -/
@[expose] noncomputable def logLogMeasure (m : ℕ) (lam : ℝ) :
    Measure ((Fin m → ℝ) × Measure (ℝ × ℝ)) :=
  (Measure.pi fun _ : Fin m ↦ volume.restrict (Ico (0 : ℝ) 1)).prod (dartboardLaw lam)

/-- `logLogMeasure m lam` is a probability measure. -/
instance instIsProbabilityMeasureLogLogMeasure (m : ℕ) (lam : ℝ) :
    IsProbabilityMeasure (logLogMeasure m lam) := by
  have : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ico]⟩
  unfold logLogMeasure
  infer_instance

/-- Integer index `X_λ` of the highest occupied cell in column `i` with offset `r`, defined as
the least `k ∈ ℤ` whose upper strip `(0, 2^{-k-r}]` is empty (`main.tex:781, 794`). -/
@[expose] noncomputable def highestOccupiedCell (m : ℕ) (i : Fin m) (r : ℝ)
    (N : Measure (ℝ × ℝ)) : ℤ :=
  sInf {k : ℤ | N (dartboardUpperStrip m i r k) = 0}

/-- Subsketch `τ`-generalized remaining area `A_{λ;τ}^{(i)} = 2 ^ (-τ * (R_i + X_λ^{(i)}))`
for the `i`-th LogLog subsketch (`main.tex:790`). -/
@[expose] noncomputable def logLogSubsketchGRA (m : ℕ) (i : Fin m) (τ : ℝ)
    (ω : (Fin m → ℝ) × Measure (ℝ × ℝ)) : ℝ :=
  (2 : ℝ) ^ (-τ * (ω.1 i + (highestOccupiedCell m i (ω.1 i) ω.2 : ℝ)))

/-- The LogLog `τ`-GRA estimator `λ̂_{τ;m}` (`thm:ll`, `main.tex:876`). -/
@[expose] noncomputable def logLogEstimator (m : ℕ) (τ : ℝ)
    (ω : (Fin m → ℝ) × Measure (ℝ × ℝ)) : ℝ :=
  (m : ℝ) * logLogBiasConst τ *
    ((m : ℝ)⁻¹ * ∑ i : Fin m, logLogSubsketchGRA m i τ ω) ^ (-τ⁻¹)

/-! ### Geometric cell-sum identity (`main.tex:784`) -/

/-- Geometric cell-sum identity (`main.tex:784`): summing `(2^{-i-r})^τ` over all free cells
`i ≥ X + 1` yields `(2^τ - 1)⁻¹ * 2^{-τ(r + X)}`. -/
theorem logLog_cell_sum_eq (r : ℝ) (X : ℤ) {τ : ℝ} (hτ : 0 < τ) :
    (∑' k : ℕ, ((2 : ℝ) ^ (-((X + 1 + (k : ℤ) : ℤ) : ℝ) - r)) ^ τ) =
      ((2 : ℝ) ^ τ - 1)⁻¹ * (2 : ℝ) ^ (-τ * (r + (X : ℝ))) := by
  have h2t_gt : 1 < (2 : ℝ) ^ τ := Real.one_lt_rpow one_lt_two hτ
  have hr_pos : 0 < (2 : ℝ) ^ (-τ) := Real.rpow_pos_of_pos two_pos (-τ)
  have hr_lt : (2 : ℝ) ^ (-τ) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ h2t_gt
  have hterm : ∀ k : ℕ, ((2 : ℝ) ^ (-((X + 1 + (k : ℤ) : ℤ) : ℝ) - r)) ^ τ =
      ((2 : ℝ) ^ (-τ * (r + (X : ℝ))) * (2 : ℝ) ^ (-τ)) * ((2 : ℝ) ^ (-τ)) ^ k := by
    intro k
    rw [← Real.rpow_mul zero_le_two, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
  have hsub_ne : (2 : ℝ) ^ τ - 1 ≠ 0 := sub_ne_zero.mpr h2t_gt.ne'
  have h1sub : 1 - (2 : ℝ) ^ (-τ) = ((2 : ℝ) ^ τ - 1) * (2 : ℝ) ^ (-τ) := by
    rw [Real.rpow_neg zero_le_two]
    field_simp [(Real.rpow_pos_of_pos two_pos τ).ne']
  rw [h1sub]
  field_simp [hsub_ne, hr_pos.ne']

/-! ### Almost-sure regularity and joint measurability of `highestOccupiedCell` -/

/-- Auxiliary `r`-independent event of well-behaved dartboard measures for column `i`:
finite upper strips at offset `-1`, eventually empty upper strips as `k → +∞` at offset `0`,
and eventually occupied upper strips as `k → -∞` at offset `1`. -/
private def goodDartboard (m : ℕ) (i : Fin m) : Set (Measure (ℝ × ℝ)) :=
  {N | (∀ k : ℤ, N (dartboardUpperStrip m i (-1) k) < ⊤) ∧
       (∃ k : ℕ, N (dartboardUpperStrip m i 0 (k : ℤ)) = 0) ∧
       (∃ k : ℕ, N (dartboardUpperStrip m i 1 (-(k : ℤ))) ≠ 0)}

/-- `goodDartboard m i` is measurable. -/
private lemma measurableSet_goodDartboard (m : ℕ) (i : Fin m) :
    MeasurableSet (goodDartboard m i) := by
  have h1 : MeasurableSet
      {N : Measure (ℝ × ℝ) | ∀ k : ℤ, N (dartboardUpperStrip m i (-1) k) < ⊤} := by
    rw [show {N : Measure (ℝ × ℝ) | ∀ k : ℤ, N (dartboardUpperStrip m i (-1) k) < ⊤} =
        ⋂ k : ℤ, {N | N (dartboardUpperStrip m i (-1) k) < ⊤} by ext N; simp]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_lt (Measure.measurable_coe (measurableSet_dartboardUpperStrip m i (-1) k))
        measurable_const
  have h2 : MeasurableSet {N : Measure (ℝ × ℝ) |
      ∃ k : ℕ, N (dartboardUpperStrip m i 0 (k : ℤ)) = 0} := by
    rw [show {N : Measure (ℝ × ℝ) | ∃ k : ℕ, N (dartboardUpperStrip m i 0 (k : ℤ)) = 0} =
        ⋃ k : ℕ, {N | N (dartboardUpperStrip m i 0 (k : ℤ)) = 0} by ext N; simp]
    exact MeasurableSet.iUnion fun k ↦
      measurableSet_eq_fun (Measure.measurable_coe (measurableSet_dartboardUpperStrip m i 0 k))
        measurable_const
  have h3 : MeasurableSet {N : Measure (ℝ × ℝ) |
      ∃ k : ℕ, N (dartboardUpperStrip m i 1 (-(k : ℤ))) ≠ 0} := by
    rw [show {N : Measure (ℝ × ℝ) | ∃ k : ℕ, N (dartboardUpperStrip m i 1 (-(k : ℤ))) ≠ 0} =
        ⋃ k : ℕ, {N | N (dartboardUpperStrip m i 1 (-(k : ℤ))) ≠ 0} by ext N; simp]
    exact MeasurableSet.iUnion fun k ↦
      (measurableSet_eq_fun (Measure.measurable_coe (measurableSet_dartboardUpperStrip m i 1 (-k)))
        measurable_const).compl
  exact h1.inter (h2.inter h3)

/-- Membership in `goodDartboard m i` depends only on `N.restrict (dartboardColumn m i)`. -/
private lemma mem_goodDartboard_restrict_iff (m : ℕ) (i : Fin m) (N : Measure (ℝ × ℝ)) :
    N.restrict (dartboardColumn m i) ∈ goodDartboard m i ↔ N ∈ goodDartboard m i := by
  have heq : ∀ (r : ℝ) (k : ℤ),
      (N.restrict (dartboardColumn m i)) (dartboardUpperStrip m i r k) =
        N (dartboardUpperStrip m i r k) := fun r k ↦ by
    rw [Measure.restrict_apply (measurableSet_dartboardUpperStrip m i r k),
      inter_eq_self_of_subset_left (dartboardUpperStrip_subset_dartboardColumn m i r k)]
  simp only [goodDartboard, mem_ofPred_eq, heq]

/-- Almost every Poisson dartboard lies in `goodDartboard m i`. -/
private lemma ae_mem_goodDartboard {m : ℕ} (i : Fin m) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ N ∂(dartboardLaw lam), N ∈ goodDartboard m i := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i)
  have hpart1 : ∀ᵐ N ∂(dartboardLaw lam), ∀ k : ℤ, N (dartboardUpperStrip m i (-1) k) < ⊤ := by
    rw [ae_all_iff]
    intro k
    have hP := isPoissonRandomMeasure_dartboardLaw lam
    have hA := measurableSet_dartboardUpperStrip m i (-1) k
    have hfin : dartboardIntensity lam (dartboardUpperStrip m i (-1) k) < ⊤ := by
      rw [dartboardIntensity_upperStrip hlam]; exact ENNReal.ofReal_lt_top
    have hlaw := hP.hasLaw hA hfin
    have hmeas_eval : Measurable (fun N : Measure (ℝ × ℝ) ↦ N (dartboardUpperStrip m i (-1) k)) :=
      Measure.measurable_coe hA
    have hzero : dartboardLaw lam {N : Measure (ℝ × ℝ) | N (dartboardUpperStrip m i (-1) k) = ⊤} =
        0 := by
      have hpre : (fun N : Measure (ℝ × ℝ) ↦ N (dartboardUpperStrip m i (-1) k)) ⁻¹' {⊤} =
          {N | N (dartboardUpperStrip m i (-1) k) = ⊤} := rfl
      have hmap : Measure.map (fun N : Measure (ℝ × ℝ) ↦ N (dartboardUpperStrip m i (-1) k))
          (dartboardLaw lam) =
          (poissonMeasure (dartboardIntensity lam (dartboardUpperStrip m i (-1) k)).toNNReal).map
            (Nat.cast : ℕ → ℝ≥0∞) := hlaw.map_eq
      rw [← hpre, ← Measure.map_apply hmeas_eval (measurableSet_singleton ⊤), hmap,
        Measure.map_apply measurable_from_top (measurableSet_singleton ⊤)]
      have hemp : ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {⊤}) = ∅ := by ext n; simp
      rw [hemp, measure_empty]
    rw [ae_iff]
    convert hzero using 2
    ext N; simp [lt_top_iff_ne_top]
  have hpart2 : ∀ᵐ N ∂(dartboardLaw lam), ∃ k : ℕ, N (dartboardUpperStrip m i 0 (k : ℤ)) = 0 := by
    rw [ae_iff]
    let S : Set (Measure (ℝ × ℝ)) :=
      {N | ¬ ∃ k : ℕ, N (dartboardUpperStrip m i 0 (k : ℤ)) = 0}
    have hreal_le : ∀ k : ℕ, (dartboardLaw lam).real S ≤
        1 - Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(k : ℝ)))) := by
      intro k
      have hsub : S ⊆ ({N | N (dartboardUpperStrip m i 0 (k : ℤ)) = 0} : Set _)ᶜ := by
        intro N hN h0; exact hN ⟨k, h0⟩
      have hmeas0 : MeasurableSet
          {N : Measure (ℝ × ℝ) | N (dartboardUpperStrip m i 0 (k : ℤ)) = 0} :=
        measurableSet_eq_fun (Measure.measurable_coe (measurableSet_dartboardUpperStrip m i 0 k))
          measurable_const
      calc
        (dartboardLaw lam).real S
            ≤ (dartboardLaw lam).real {N | N (dartboardUpperStrip m i 0 (k : ℤ)) = 0}ᶜ :=
              measureReal_mono hsub
        _ = 1 - (dartboardLaw lam).real {N | N (dartboardUpperStrip m i 0 (k : ℤ)) = 0} := by
              rw [probReal_compl_eq_one_sub hmeas0]
        _ = 1 - Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(k : ℝ)))) := by
              rw [dartboardLaw_upperStrip_free_prob hlam]; simp
    have htend : Tendsto (fun k : ℕ ↦ 1 - Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(k : ℝ)))))
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℝ))) atTop (𝓝 0) := by
        have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
        refine h.congr fun k ↦ ?_
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
      have hneg : Tendsto (fun k : ℕ ↦ -(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(k : ℝ))))
          atTop (𝓝 0) := by
        simpa using (hpow.const_mul (lam * (m : ℝ)⁻¹)).neg
      have h1 := ((Real.continuous_exp.tendsto 0).comp hneg).const_sub 1
      simpa [Real.exp_zero] using h1
    have hle0 : (dartboardLaw lam).real S ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hreal_le)
    have h0 : (dartboardLaw lam).real S = 0 := le_antisymm hle0 measureReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  have hpart3 : ∀ᵐ N ∂(dartboardLaw lam),
      ∃ k : ℕ, N (dartboardUpperStrip m i 1 (-(k : ℤ))) ≠ 0 := by
    rw [ae_iff]
    let S : Set (Measure (ℝ × ℝ)) :=
      {N | ¬ ∃ k : ℕ, N (dartboardUpperStrip m i 1 (-(k : ℤ))) ≠ 0}
    have hreal_le : ∀ k : ℕ, (dartboardLaw lam).real S ≤
        Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ ((k : ℝ) - 1))) := by
      intro k
      have hsub : S ⊆ {N | N (dartboardUpperStrip m i 1 (-(k : ℤ))) = 0} := by
        intro N hN
        by_contra hne
        exact hN ⟨k, hne⟩
      calc
        (dartboardLaw lam).real S
            ≤ (dartboardLaw lam).real {N | N (dartboardUpperStrip m i 1 (-(k : ℤ))) = 0} :=
              measureReal_mono hsub
        _ = Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ ((k : ℝ) - 1))) := by
              rw [dartboardLaw_upperStrip_free_prob hlam]; simp
    have htend : Tendsto (fun k : ℕ ↦ Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ ((k : ℝ) - 1))))
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ ((k : ℝ) - 1)) atTop atTop := by
        have h := tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) one_lt_two
        have hmul := h.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
        refine hmul.congr fun k ↦ ?_
        rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_neg_one]
      have hc : 0 < lam * (m : ℝ)⁻¹ := mul_pos hlam (inv_pos.mpr hm)
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop hc))
    have hle0 : (dartboardLaw lam).real S ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hreal_le)
    have h0 : (dartboardLaw lam).real S = 0 := le_antisymm hle0 measureReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  filter_upwards [hpart1, hpart2, hpart3] with N h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Upper strips are antitone in the offset `r`. -/
private lemma dartboardUpperStrip_mono_offset (m : ℕ) (i : Fin m) (k : ℤ) {r₁ r₂ : ℝ}
    (h : r₁ ≤ r₂) :
    dartboardUpperStrip m i r₂ k ⊆ dartboardUpperStrip m i r₁ k := fun _ hp ↦
  ⟨hp.1, hp.2.1, hp.2.2.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))⟩

/-- Countable `ℚ`-infimum surrogate for `N (dartboardUpperStrip m i r k)` that is jointly
measurable on `ℝ × Measure (ℝ × ℝ)`. -/
private noncomputable def upperStripCountMeas (m : ℕ) (i : Fin m) (k : ℤ)
    (p : ℝ × Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  ⨅ q : ℚ, if (q : ℝ) < p.1 then p.2 (dartboardUpperStrip m i (q : ℝ) k) else ⊤

/-- Joint measurability of `upperStripCountMeas m i k`. -/
private lemma measurable_upperStripCountMeas (m : ℕ) (i : Fin m) (k : ℤ) :
    Measurable (upperStripCountMeas m i k) := by
  unfold upperStripCountMeas
  refine Measurable.iInf fun q : ℚ ↦ ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((Measure.measurable_coe (measurableSet_dartboardUpperStrip m i (q : ℝ) k)).comp measurable_snd)
    measurable_const

/-- On `r ∈ [0, 1)` and `N ∈ goodDartboard m i`, the left-continuous `ℚ`-infimum
`upperStripCountMeas` agrees identically with `N (dartboardUpperStrip m i r k)`. -/
private lemma upperStripCountMeas_eq {m : ℕ} (i : Fin m) (k : ℤ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    {N : Measure (ℝ × ℝ)} (hN : N ∈ goodDartboard m i) :
    upperStripCountMeas m i k (r, N) = N (dartboardUpperStrip m i r k) := by
  apply le_antisymm
  · -- Construct explicit strictly increasing dyadic rationals `a n < r` with `-1 ≤ a n → r`
    let a : ℕ → ℚ := fun n ↦ ((⌊r * (2 : ℝ) ^ (n + 1)⌋ - 1 : ℤ) : ℚ) / (2 : ℚ) ^ (n + 1)
    have ha_real : ∀ n : ℕ,
        (a n : ℝ) = ((⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) - 1) / (2 : ℝ) ^ (n + 1) := fun n ↦ by
      simp [a]
    have ha_lt : ∀ n : ℕ, (a n : ℝ) < r := fun n ↦ by
      rw [ha_real n, div_lt_iff₀ (by positivity)]
      linarith [Int.floor_le (r * (2 : ℝ) ^ (n + 1))]
    have ha_ge : ∀ n : ℕ, (-1 : ℝ) ≤ (a n : ℝ) := fun n ↦ by
      rw [ha_real n, le_div_iff₀ (by positivity)]
      have hfl : (0 : ℝ) ≤ (⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) := by
        exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hr.1 (by positivity))
      have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ one_le_two
      linarith
    have ha_mono : Monotone fun n : ℕ ↦ (a n : ℝ) := by
      refine monotone_nat_of_le_succ fun n ↦ ?_
      rw [ha_real n, ha_real (n + 1)]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have h2pow : (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) := by
        rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ]; ring
      have hfl_step : (2 : ℤ) * ⌊r * (2 : ℝ) ^ (n + 1)⌋ ≤ ⌊r * (2 : ℝ) ^ (n + 2)⌋ := by
        rw [Int.le_floor]
        have hle := Int.floor_le (r * (2 : ℝ) ^ (n + 1))
        push_cast
        rw [h2pow]
        linarith
      have hflR : 2 * (⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) ≤ (⌊r * (2 : ℝ) ^ (n + 2)⌋ : ℝ) := by
        exact_mod_cast hfl_step
      rw [div_le_div_iff₀ h2pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 2)), h2pow]
      rw [h2pow] at hflR
      nlinarith
    have ha_tendsto : Tendsto (fun n : ℕ ↦ (a n : ℝ)) atTop (𝓝 r) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ ↦ r - 2 * ((2⁻¹ : ℝ) ^ (n + 1))) (h := fun _ ↦ r) ?_ tendsto_const_nhds
        (fun n ↦ ?_) (fun n ↦ (ha_lt n).le)
      · have h0 :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
        have h1 := ((h0.comp (tendsto_add_atTop_nat 1)).const_mul 2).const_sub r
        simpa using h1
      · rw [ha_real n, sub_le_iff_le_add]
        have hlt := Int.lt_floor_add_one (r * (2 : ℝ) ^ (n + 1))
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
        have heq : (2 : ℝ) * (2⁻¹ : ℝ) ^ (n + 1) = 2 / (2 : ℝ) ^ (n + 1) := by
          rw [inv_pow, div_eq_mul_inv]
        rw [heq]
        have h2 : r < ((⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by
          rw [lt_div_iff₀ h2pos]; linarith
        linarith [show ((⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) - 1) / (2 : ℝ) ^ (n + 1) +
            2 / (2 : ℝ) ^ (n + 1) = ((⌊r * (2 : ℝ) ^ (n + 1)⌋ : ℝ) + 1) / (2 : ℝ) ^ (n + 1)
            by ring]
    let s : ℕ → Set (ℝ × ℝ) := fun n ↦ dartboardUpperStrip m i (a n : ℝ) k
    have hs_anti : Antitone s := fun n₁ n₂ hle ↦
      dartboardUpperStrip_mono_offset m i k (ha_mono hle)
    have hs_inter : ⋂ n : ℕ, s n = dartboardUpperStrip m i r k := by
      ext p
      simp only [mem_iInter, s, mem_dartboardUpperStrip]
      constructor
      · intro hp
        refine ⟨(hp 0).1, (hp 0).2.1, ?_⟩
        have hpow_t : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(k : ℝ) - (a n : ℝ))) atTop
            (𝓝 ((2 : ℝ) ^ (-(k : ℝ) - r))) := by
          have hcont : Continuous (fun t : ℝ ↦ (2 : ℝ) ^ (-(k : ℝ) - t)) := by fun_prop
          exact (hcont.tendsto r).comp ha_tendsto
        exact ge_of_tendsto hpow_t (Eventually.of_forall fun n ↦ (hp n).2.2)
      · intro hp n
        exact (mem_dartboardUpperStrip).mp
          (dartboardUpperStrip_mono_offset m i k (ha_lt n).le (mem_dartboardUpperStrip.mpr hp))
    have hs_fin : N (s 0) ≠ ∞ := by
      have hle : N (s 0) ≤ N (dartboardUpperStrip m i (-1) k) :=
        measure_mono (dartboardUpperStrip_mono_offset m i k (ha_ge 0))
      exact (lt_of_le_of_lt hle (hN.1 k)).ne
    have htendN : Tendsto (fun n : ℕ ↦ N (s n)) atTop (𝓝 (N (dartboardUpperStrip m i r k))) := by
      rw [← hs_inter]
      exact tendsto_measure_iInter_atTop
        (fun n ↦ (measurableSet_dartboardUpperStrip m i (a n : ℝ) k).nullMeasurableSet)
        hs_anti ⟨0, hs_fin⟩
    have hle_n : ∀ n : ℕ, upperStripCountMeas m i k (r, N) ≤ N (s n) := fun n ↦ by
      refine iInf_le_of_le (a n) ?_
      simp [ha_lt n, s]
    exact ge_of_tendsto htendN (Eventually.of_forall hle_n)
  · refine le_iInf fun q ↦ ?_
    by_cases hqr : (q : ℝ) < r
    · simp only [hqr, ↓reduceIte]
      exact measure_mono (dartboardUpperStrip_mono_offset m i k hqr.le)
    · simp [hqr]

/-- On `r ∈ [0, 1)` and `N ∈ goodDartboard m i`, the set `{k : ℤ | N (upperStrip k) = 0}` is
nonempty and bounded below, so `highestOccupiedCell m i r N ≤ k ↔ N (upperStrip k) = 0`. -/
private lemma highestOccupiedCell_le_iff {m : ℕ} (i : Fin m) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    {N : Measure (ℝ × ℝ)} (hN : N ∈ goodDartboard m i) (k : ℤ) :
    highestOccupiedCell m i r N ≤ k ↔ N (dartboardUpperStrip m i r k) = 0 := by
  let S : Set ℤ := {j : ℤ | N (dartboardUpperStrip m i r j) = 0}
  have hS_up : ∀ {j₁ j₂ : ℤ}, j₁ ∈ S → j₁ ≤ j₂ → j₂ ∈ S := fun {j₁ j₂} hj₁ hle ↦
    measure_mono_null (dartboardUpperStrip_antitone m i r hle) hj₁
  have hS_ne : S.Nonempty := by
    obtain ⟨k0, hk0⟩ := hN.2.1
    exact ⟨(k0 : ℤ), measure_mono_null (dartboardUpperStrip_mono_offset m i (k0 : ℤ) hr.1) hk0⟩
  have hS_bdd : BddBelow S := by
    obtain ⟨k1, hk1⟩ := hN.2.2
    refine ⟨-(k1 : ℤ), fun j hj ↦ ?_⟩
    by_contra hlt
    have hle : j ≤ -(k1 : ℤ) := le_of_not_ge hlt
    have h0 : N (dartboardUpperStrip m i r (-(k1 : ℤ))) = 0 := hS_up hj hle
    exact hk1 (measure_mono_null (dartboardUpperStrip_mono_offset m i (-(k1 : ℤ)) hr.2.le) h0)
  have hmem : sInf S ∈ S := by
    by_contra hnot
    have hlb : ∀ j ∈ S, sInf S + 1 ≤ j := fun j hj ↦ by
      have hle : sInf S ≤ j := csInf_le hS_bdd hj
      have hne : sInf S ≠ j := fun h ↦ hnot (h ▸ hj)
      omega
    have hge : sInf S + 1 ≤ sInf S := le_csInf hS_ne hlb
    omega
  constructor
  · intro hle
    exact hS_up hmem hle
  · intro hk
    exact csInf_le hS_bdd hk

/-- Real-threshold characterization of `highestOccupiedCell` (`main.tex:794`). -/
private lemma highestOccupiedCell_cast_le_iff {m : ℕ} (i : Fin m) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    {N : Measure (ℝ × ℝ)} (hN : N ∈ goodDartboard m i) (x : ℝ) :
    (highestOccupiedCell m i r N : ℝ) ≤ x ↔ N (dartboardUpperStrip m i r ⌊x⌋) = 0 := by
  rw [← Int.le_floor, highestOccupiedCell_le_iff i hr hN]

/-- Measurable surrogate for `highestOccupiedCell m i` on `ℝ × Measure (ℝ × ℝ)` that depends only
on `(r, N.restrict (dartboardColumn m i))` and agrees with `highestOccupiedCell m i` on
`Ico 0 1 ×ˢ goodDartboard m i`. -/
private noncomputable def highestOccupiedCellMeas (m : ℕ) (i : Fin m)
    (p : ℝ × Measure (ℝ × ℝ)) : ℤ := by
  classical
  exact if p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ goodDartboard m i
    then highestOccupiedCell m i p.1 p.2 else 0

/-- Joint measurability of `highestOccupiedCellMeas m i`. -/
private lemma measurable_highestOccupiedCellMeas (m : ℕ) (i : Fin m) :
    Measurable (highestOccupiedCellMeas m i) := by
  let G : Set (ℝ × Measure (ℝ × ℝ)) := Ico (0 : ℝ) 1 ×ˢ goodDartboard m i
  have hG_meas : MeasurableSet G := measurableSet_Ico.prod (measurableSet_goodDartboard m i)
  refine measurable_to_countable' fun k : ℤ ↦ ?_
  have heq_mem : ∀ p ∈ G, highestOccupiedCell m i p.1 p.2 = k ↔
      upperStripCountMeas m i k p = 0 ∧ upperStripCountMeas m i (k - 1) p ≠ 0 := by
    intro p hp
    rw [upperStripCountMeas_eq i k hp.1 hp.2, upperStripCountMeas_eq i (k - 1) hp.1 hp.2]
    simp only [ne_eq, ← highestOccupiedCell_le_iff i hp.1 hp.2]
    omega
  have hAk : MeasurableSet (G ∩ {p | upperStripCountMeas m i k p = 0} ∩
      {p | upperStripCountMeas m i (k - 1) p ≠ 0}) :=
    (hG_meas.inter (measurableSet_eq_fun (measurable_upperStripCountMeas m i k)
      measurable_const)).inter
      (measurableSet_eq_fun (measurable_upperStripCountMeas m i (k - 1)) measurable_const).compl
  by_cases hk0 : k = 0
  · subst hk0
    have hpre : highestOccupiedCellMeas m i ⁻¹' {0} =
        (G ∩ {p | upperStripCountMeas m i 0 p = 0} ∩
          {p | upperStripCountMeas m i (0 - 1) p ≠ 0}) ∪ Gᶜ := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
        mem_compl_iff, highestOccupiedCellMeas]
      split_ifs with hc
      · have hp : p ∈ G := hc
        simp only [hp, not_true_eq_false, or_false, true_and]
        exact heq_mem p hp
      · have hp : p ∉ G := hc
        simp [hp]
    rw [hpre]
    exact hAk.union hG_meas.compl
  · have hpre : highestOccupiedCellMeas m i ⁻¹' {k} =
        G ∩ {p | upperStripCountMeas m i k p = 0} ∩
          {p | upperStripCountMeas m i (k - 1) p ≠ 0} := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq,
        highestOccupiedCellMeas]
      split_ifs with hc
      · have hp : p ∈ G := hc
        simp only [hp, true_and]
        exact heq_mem p hp
      · have hp : p ∉ G := hc
        simp [hp, Ne.symm hk0]
    rw [hpre]
    exact hAk

/-- `highestOccupiedCellMeas m i` depends only on `N.restrict (dartboardColumn m i)`. -/
private lemma highestOccupiedCellMeas_restrict (m : ℕ) (i : Fin m) (r : ℝ)
    (N : Measure (ℝ × ℝ)) :
    highestOccupiedCellMeas m i (r, N.restrict (dartboardColumn m i)) =
      highestOccupiedCellMeas m i (r, N) := by
  have hcell : highestOccupiedCell m i r (N.restrict (dartboardColumn m i)) =
      highestOccupiedCell m i r N := by
    unfold highestOccupiedCell
    congr 1; ext k
    rw [mem_ofPred_eq, mem_ofPred_eq,
      Measure.restrict_apply (measurableSet_dartboardUpperStrip m i r k),
      inter_eq_self_of_subset_left (dartboardUpperStrip_subset_dartboardColumn m i r k)]
  unfold highestOccupiedCellMeas
  split_ifs with h1 h2 h2
  · exact hcell
  · exact absurd ⟨h1.1, (mem_goodDartboard_restrict_iff m i N).mp h1.2⟩ h2
  · exact absurd ⟨h2.1, (mem_goodDartboard_restrict_iff m i N).mpr h2.2⟩ h1
  · rfl

/-- Almost-everywhere equality between `logLogSubsketchGRA` and its measurable surrogate under
`logLogMeasure m lam`. -/
private lemma ae_eq_logLogSubsketchGRA_meas {m : ℕ} (i : Fin m) {lam : ℝ} (hlam : 0 < lam)
    (τ : ℝ) :
    logLogSubsketchGRA m i τ =ᵐ[logLogMeasure m lam]
      fun ω ↦ (2 : ℝ) ^ (-τ * (ω.1 i + (highestOccupiedCellMeas m i (ω.1 i, ω.2) : ℝ))) := by
  have : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ico]⟩
  have hR_ae : ∀ᵐ R : Fin m → ℝ ∂(Measure.pi fun _ : Fin m ↦ volume.restrict (Ico (0 : ℝ) 1)),
      R i ∈ Ico (0 : ℝ) 1 := by
    have hmap : Measure.map (fun R : Fin m → ℝ ↦ R i)
        (Measure.pi fun _ : Fin m ↦ volume.restrict (Ico (0 : ℝ) 1)) =
        volume.restrict (Ico (0 : ℝ) 1) :=
      (measurePreserving_eval (fun _ : Fin m ↦ volume.restrict (Ico (0 : ℝ) 1)) i).map_eq
    have h0 : (Measure.pi fun _ : Fin m ↦ volume.restrict (Ico (0 : ℝ) 1))
        {R | R i ∉ Ico (0 : ℝ) 1} = 0 := by
      have hpre : (fun R : Fin m → ℝ ↦ R i) ⁻¹' (Ico (0 : ℝ) 1)ᶜ =
          {R | R i ∉ Ico (0 : ℝ) 1} := rfl
      rw [← hpre, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Ico.compl, hmap,
        Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty]
    rwa [ae_iff]
  have hG_ae : ∀ᵐ ω ∂(logLogMeasure m lam),
      ω.1 i ∈ Ico (0 : ℝ) 1 ∧ ω.2 ∈ goodDartboard m i := by
    unfold logLogMeasure
    have hms : MeasurableSet {ω : (Fin m → ℝ) × Measure (ℝ × ℝ) |
        ω.1 i ∈ Ico (0 : ℝ) 1 ∧ ω.2 ∈ goodDartboard m i} :=
      ((measurable_pi_apply i).comp measurable_fst measurableSet_Ico).inter
        (measurable_snd (measurableSet_goodDartboard m i))
    rw [Measure.ae_prod_iff_ae_ae hms]
    filter_upwards [hR_ae] with R hR
    filter_upwards [ae_mem_goodDartboard i hlam] with N hN
    exact ⟨hR, hN⟩
  filter_upwards [hG_ae] with ω hω
  simp only [logLogSubsketchGRA, highestOccupiedCellMeas, hω.1, hω.2, and_self, ↓reduceIte]

/-- `logLogSubsketchGRA m i τ` is `AEMeasurable` under `logLogMeasure m lam`. -/
theorem aemeasurable_logLogSubsketchGRA {m : ℕ} (i : Fin m) {lam : ℝ} (hlam : 0 < lam) (τ : ℝ) :
    AEMeasurable (logLogSubsketchGRA m i τ) (logLogMeasure m lam) := by
  have hm : Measurable (fun ω : (Fin m → ℝ) × Measure (ℝ × ℝ) ↦
      (2 : ℝ) ^ (-τ * (ω.1 i + (highestOccupiedCellMeas m i (ω.1 i, ω.2) : ℝ)))) := by
    have hcoord : Measurable (fun ω : (Fin m → ℝ) × Measure (ℝ × ℝ) ↦ (ω.1 i, ω.2)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    have hX : Measurable (fun ω : (Fin m → ℝ) × Measure (ℝ × ℝ) ↦
        ((highestOccupiedCellMeas m i (ω.1 i, ω.2) : ℤ) : ℝ)) :=
      (measurable_from_top (f := fun z : ℤ ↦ (z : ℝ))).comp
        ((measurable_highestOccupiedCellMeas m i).comp hcoord)
    have hR : Measurable (fun ω : (Fin m → ℝ) × Measure (ℝ × ℝ) ↦ ω.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    exact measurable_const.pow ((measurable_const.mul (hR.add hX)))
  exact hm.aemeasurable.congr (ae_eq_logLogSubsketchGRA_meas i hlam τ).symm

/-- The `m` LogLog subsketches are mutually independent under `logLogMeasure m lam`. -/
theorem iIndepFun_logLogSubsketchGRA (m : ℕ) {lam : ℝ} (hlam : 0 < lam) (τ : ℝ) :
    iIndepFun (fun i ↦ logLogSubsketchGRA m i τ) (logLogMeasure m lam) := by
  have : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ico]⟩
  let μR : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ volume.restrict (Ico (0 : ℝ) 1)
  let μN : Measure (Measure (ℝ × ℝ)) := dartboardLaw lam
  let colMap : Measure (ℝ × ℝ) → (Fin m → Measure (ℝ × ℝ)) :=
    fun N i ↦ N.restrict (dartboardColumn m i)
  have hcol_meas : ∀ i : Fin m, Measurable (fun N : Measure (ℝ × ℝ) ↦ colMap N i) := fun i ↦
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simpa only [colMap, Measure.restrict_apply hs] using
        Measure.measurable_coe (hs.inter (measurableSet_dartboardColumn m i))
  let νN : Fin m → Measure (Measure (ℝ × ℝ)) := fun i ↦ μN.map (fun N ↦ colMap N i)
  have : ∀ i : Fin m, IsProbabilityMeasure (νN i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hcol_meas i).aemeasurable).mpr inferInstance
  have hcol_pi : μN.map colMap = Measure.pi νN :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hcol_meas i).aemeasurable)).mp
      (iIndepFun_restrict_dartboardColumn lam m)
  let pairMap : ((Fin m → ℝ) × Measure (ℝ × ℝ)) → (Fin m → ℝ × Measure (ℝ × ℝ)) :=
    fun ω i ↦ (ω.1 i, colMap ω.2 i)
  have hpair_coord_meas : ∀ i : Fin m, Measurable (fun ω ↦ pairMap ω i) := fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((hcol_meas i).comp measurable_snd)
  have hpair_meas : Measurable pairMap := Measurable.of_eval hpair_coord_meas
  let νPair : Fin m → Measure (ℝ × Measure (ℝ × ℝ)) :=
    fun i ↦ (volume.restrict (Ico (0 : ℝ) 1)).prod (νN i)
  have : ∀ i : Fin m, IsProbabilityMeasure (νPair i) := fun i ↦ by
    unfold νPair; infer_instance
  -- Step 1: Marginal distribution of `(ω.1 i, colMap ω.2 i)` is `νPair i`
  have hmarg : ∀ i : Fin m, (logLogMeasure m lam).map (fun ω ↦ pairMap ω i) = νPair i := by
    intro i
    have hprod_eq : (fun ω : (Fin m → ℝ) × Measure (ℝ × ℝ) ↦ pairMap ω i) =
        Prod.map (fun R : Fin m → ℝ ↦ R i) (fun N ↦ colMap N i) := rfl
    unfold logLogMeasure νPair
    rw [hprod_eq, ← Measure.map_prod_map _ _ (measurable_pi_apply i) (hcol_meas i),
      (measurePreserving_eval (fun _ : Fin m ↦ volume.restrict (Ico (0 : ℝ) 1)) i).map_eq]
  -- Step 2: Joint pushforward of `logLogMeasure m lam` by `pairMap` is `Measure.pi νPair`
  have hjoint : (logLogMeasure m lam).map pairMap = Measure.pi νPair := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hpair_meas (MeasurableSet.univ_pi hs)]
    let φ : ((Fin m → ℝ) × (Fin m → Measure (ℝ × ℝ))) → (Fin m → ℝ × Measure (ℝ × ℝ)) :=
      fun p i ↦ (p.1 i, p.2 i)
    have hφ_meas : Measurable φ := Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    have hcolMap_meas : Measurable colMap := Measurable.of_eval hcol_meas
    have hmap_mid : (logLogMeasure m lam).map (Prod.map id colMap) = μR.prod (Measure.pi νN) := by
      unfold logLogMeasure
      rw [← Measure.map_prod_map _ _ measurable_id hcolMap_meas, Measure.map_id, hcol_pi]
    have hpre : pairMap ⁻¹' (Set.univ.pi s) =
        (Prod.map id colMap) ⁻¹' (φ ⁻¹' (Set.univ.pi s)) := rfl
    rw [hpre, ← Measure.map_apply (measurable_id.prodMap hcolMap_meas)
      (hφ_meas (MeasurableSet.univ_pi hs)), hmap_mid]
    rw [Measure.prod_apply (hφ_meas (MeasurableSet.univ_pi hs))]
    have hsec : ∀ R : Fin m → ℝ,
        (Measure.pi νN) (Prod.mk R ⁻¹' (φ ⁻¹' Set.univ.pi s)) =
          ∏ i : Fin m, νN i (Prod.mk (R i) ⁻¹' s i) := by
      intro R
      have heq_set : Prod.mk R ⁻¹' (φ ⁻¹' Set.univ.pi s) =
          Set.univ.pi (fun i : Fin m ↦ Prod.mk (R i) ⁻¹' s i) := by
        ext M; simp [φ]
      rw [heq_set, Measure.pi_pi]
    simp_rw [hsec]
    have hmeas_sec : ∀ i : Fin m, Measurable (fun r : ℝ ↦ νN i (Prod.mk r ⁻¹' s i)) := fun i ↦
      measurable_measure_prodMk_left (hs i)
    have hprod_lint :
        (∫⁻ R, ∏ i : Fin m, νN i (Prod.mk (R i) ⁻¹' s i) ∂μR) =
          ∏ i : Fin m, ∫⁻ r, νN i (Prod.mk r ⁻¹' s i) ∂(volume.restrict (Ico (0 : ℝ) 1)) := by
      let f : Fin m → ℝ → ℝ := fun i r ↦ (νN i (Prod.mk r ⁻¹' s i)).toReal
      have hf_meas : ∀ i, Measurable (f i) := fun i ↦ (hmeas_sec i).ennreal_toReal
      have hf_nn : ∀ i r, 0 ≤ f i r := fun _ _ ↦ ENNReal.toReal_nonneg
      have hf_le1 : ∀ i r, f i r ≤ 1 := fun i r ↦
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := νN i)))
      have hf_ofReal : ∀ i r, ENNReal.ofReal (f i r) = νN i (Prod.mk r ⁻¹' s i) := fun i r ↦
        ENNReal.ofReal_toReal (measure_ne_top _ _)
      have hprod_int : Integrable (fun R : Fin m → ℝ ↦ ∏ i : Fin m, f i (R i)) μR := by
        refine (integrable_const (1 : ℝ)).mono'
          (Finset.measurable_prod _ fun i _ ↦
            (hf_meas i).comp (measurable_pi_apply i)).aestronglyMeasurable
          (Eventually.of_forall fun R ↦ ?_)
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ hf_nn i (R i))]
        exact Finset.prod_le_one₀ (fun i _ ↦ hf_nn i (R i)) (fun i _ ↦ hf_le1 i (R i))
      have hcoord_int : ∀ i : Fin m,
          Integrable (f i) (volume.restrict (Ico (0 : ℝ) 1)) := fun i ↦ by
        refine (integrable_const (1 : ℝ)).mono' (hf_meas i).aestronglyMeasurable
          (Eventually.of_forall fun r ↦ ?_)
        rw [Real.norm_of_nonneg (hf_nn i r)]
        exact hf_le1 i r
      have hind := iIndepFun_pi (μ := fun _ : Fin m ↦ volume.restrict (Ico (0 : ℝ) 1))
        (X := f) (fun i ↦ (hf_meas i).aemeasurable)
      have hint_eq : (∫ R, ∏ i : Fin m, f i (R i) ∂μR) =
          ∏ i : Fin m, ∫ r, f i r ∂(volume.restrict (Ico (0 : ℝ) 1)) := by
        have h1 := hind.integral_fun_prod_eq_prod_integral
          (fun i ↦ ((hf_meas i).comp (measurable_pi_apply i)).aestronglyMeasurable)
        rw [h1]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hmp := measurePreserving_eval (fun _ : Fin m ↦ volume.restrict (Ico (0 : ℝ) 1)) i
        have hmap := integral_map (μ := μR) (φ := fun R : Fin m → ℝ ↦ R i)
          (measurable_pi_apply i).aemeasurable (hf_meas i).aestronglyMeasurable
        rw [hmp.map_eq] at hmap
        exact hmap.symm
      simp_rw [← hf_ofReal]
      have hlhs : (∫⁻ R, ∏ i : Fin m, ENNReal.ofReal (f i (R i)) ∂μR) =
          ENNReal.ofReal (∫ R, ∏ i : Fin m, f i (R i) ∂μR) := by
        simp_rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hf_nn i _]
        exact (ofReal_integral_eq_lintegral_ofReal hprod_int
          (Eventually.of_forall fun R ↦ Finset.prod_nonneg fun i _ ↦ hf_nn i (R i))).symm
      have hrhs : (∏ i : Fin m, ∫⁻ r, ENNReal.ofReal (f i r) ∂(volume.restrict (Ico (0 : ℝ) 1))) =
          ENNReal.ofReal (∏ i : Fin m, ∫ r, f i r ∂(volume.restrict (Ico (0 : ℝ) 1))) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg (hf_nn i)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact (ofReal_integral_eq_lintegral_ofReal (hcoord_int i)
          (Eventually.of_forall (hf_nn i))).symm
      rw [hlhs, hrhs, hint_eq]
    rw [hprod_lint]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.prod_apply (hs i)]
  -- Step 3: Apply `iIndepFun_iff_map_fun_eq_pi_map` and compose with measurable subsketch map
  have hpair_indep : iIndepFun (fun i ω ↦ pairMap ω i) (logLogMeasure m lam) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hpair_coord_meas i).aemeasurable)]
    rw [hjoint]
    congr 1; funext i; exact (hmarg i).symm
  let ψ : ∀ i : Fin m, (ℝ × Measure (ℝ × ℝ)) → ℝ := fun i p ↦
    (2 : ℝ) ^ (-τ * (p.1 + (highestOccupiedCellMeas m i p : ℝ)))
  have hψ_meas : ∀ i : Fin m, Measurable (ψ i) := fun i ↦ by
    unfold ψ
    have hX : Measurable
        (fun p : ℝ × Measure (ℝ × ℝ) ↦ ((highestOccupiedCellMeas m i p : ℤ) : ℝ)) :=
      (measurable_from_top (f := fun z : ℤ ↦ (z : ℝ))).comp (measurable_highestOccupiedCellMeas m i)
    exact measurable_const.pow (measurable_const.mul (measurable_fst.add hX))
  have hcomp_indep : iIndepFun (fun i ω ↦ ψ i (pairMap ω i)) (logLogMeasure m lam) :=
    hpair_indep.comp ψ hψ_meas
  refine (iIndepFun_congr fun i ↦ ?_).mp hcomp_indep
  filter_upwards [ae_eq_logLogSubsketchGRA_meas i hlam τ] with ω hω
  simp only [ψ, pairMap, colMap, highestOccupiedCellMeas_restrict]
  exact hω.symm

/-! ### Lemma 1 (`main.tex:804-809`) and Lemma 2 (`main.tex:823-826`) -/

/-- Two-piece substitution identity for the floor-shifted integral in Lemma 1 (`main.tex:815-818`):
for any real `a` and `c ≥ 0`,
`∫ r in 0..1, exp(-c * 2^{-(⌊a - r⌋ + r)}) = ∫ u in 0..1, exp(-c * 2^{-a + u})`. -/
private lemma intervalIntegral_exp_floor_shift (a c : ℝ) :
    ∫ r in (0 : ℝ)..1, Real.exp (-(c * (2 : ℝ) ^ (-(⌊a - r⌋ : ℝ) - r))) =
      ∫ u in (0 : ℝ)..1, Real.exp (-(c * (2 : ℝ) ^ (-a + u))) := by
  let k : ℤ := ⌊a⌋
  let f : ℝ := a - (k : ℝ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le a)
  have hf1 : f < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one a)
  let g : ℝ → ℝ := fun u ↦ Real.exp (-(c * (2 : ℝ) ^ (-a + u)))
  have hg_cont : Continuous g := by fun_prop
  have hI1 : ∫ r in (0 : ℝ)..f, Real.exp (-(c * (2 : ℝ) ^ (-(⌊a - r⌋ : ℝ) - r))) =
      ∫ u in (0 : ℝ)..f, g u := by
    have hcongr : ∫ r in (0 : ℝ)..f, Real.exp (-(c * (2 : ℝ) ^ (-(⌊a - r⌋ : ℝ) - r))) =
        ∫ r in (0 : ℝ)..f, g (f - r) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ r : ℝ, r ≠ f := by
        rw [ae_iff]; simp
      filter_upwards [hne] with r hrf hr
      rw [uIoc_of_le hf0] at hr
      have hrl : r < f := lt_of_le_of_ne hr.2 hrf
      have hfl : ⌊a - r⌋ = k := by
        rw [Int.floor_eq_iff]
        constructor <;> linarith [hr.1]
      have hexp : -(k : ℝ) - r = -a + (f - r) := by simp only [f]; ring
      simp only [g, hfl, hexp]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (f := g) f]
    simp
  have hI2 : ∫ r in f..1, Real.exp (-(c * (2 : ℝ) ^ (-(⌊a - r⌋ : ℝ) - r))) =
      ∫ u in f..1, g u := by
    have hcongr : ∫ r in f..1, Real.exp (-(c * (2 : ℝ) ^ (-(⌊a - r⌋ : ℝ) - r))) =
        ∫ r in f..1, g (1 + f - r) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with r hr
      rw [uIoc_of_le hf1.le] at hr
      have hfl : ⌊a - r⌋ = k - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith [hr.1, hr.2]
      have hexp : -((k - 1 : ℤ) : ℝ) - r = -a + (1 + f - r) := by
        push_cast; simp only [f]; ring
      simp only [g, hfl, hexp]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (f := g) (1 + f)]
    congr 1 <;> ring
  have hint1 : IntervalIntegrable
      (fun r : ℝ ↦ Real.exp (-(c * (2 : ℝ) ^ (-(⌊a - r⌋ : ℝ) - r)))) volume 0 f := by
    have hcont1 : Continuous fun r : ℝ ↦ g (f - r) := by fun_prop
    refine (hcont1.intervalIntegrable 0 f).congr_ae ?_
    have hne : ∀ᵐ r : ℝ ∂(volume.restrict (uIoc 0 f)), r ≠ f := by
      have : ∀ᵐ r : ℝ, r ≠ f := by rw [ae_iff]; simp
      exact ae_restrict_of_ae this
    filter_upwards [ae_restrict_mem measurableSet_uIoc, hne] with r hr hrf
    rw [uIoc_of_le hf0] at hr
    have hrl : r < f := lt_of_le_of_ne hr.2 hrf
    have hfl : ⌊a - r⌋ = k := by rw [Int.floor_eq_iff]; constructor <;> linarith [hr.1]
    have hexp : -(k : ℝ) - r = -a + (f - r) := by simp only [f]; ring
    simp only [g, hfl, hexp]
  have hint2 : IntervalIntegrable
      (fun r : ℝ ↦ Real.exp (-(c * (2 : ℝ) ^ (-(⌊a - r⌋ : ℝ) - r)))) volume f 1 := by
    have hcont2 : Continuous fun r : ℝ ↦ g (1 + f - r) := by fun_prop
    refine (hcont2.intervalIntegrable f 1).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [uIoc_of_le hf1.le] at hr
    have hfl : ⌊a - r⌋ = k - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hr.1, hr.2]
    have hexp : -((k - 1 : ℤ) : ℝ) - r = -a + (1 + f - r) := by
      push_cast; simp only [f]; ring
    simp only [g, hfl, hexp]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI1, hI2,
    intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 f) (hg_cont.intervalIntegrable f 1)]

/-- Lemma 1 (`main.tex:804-809`): exact survival function of the LogLog subsketch `τ`-GRA
`A_{λ;τ}^{(i)} = 2 ^ (-τ * (R_i + X_λ^{(i)}))` for all `x > 0`. -/
theorem logLog_tail_prob {m : ℕ} (i : Fin m) {lam τ x : ℝ} (hlam : 0 < lam) (hτ : 0 < τ)
    (hx : 0 < x) :
    (logLogMeasure m lam).real {ω | x ≤ logLogSubsketchGRA m i τ ω} =
      ∫ r in (0 : ℝ)..1, Real.exp (-(x ^ τ⁻¹ * (2 : ℝ) ^ r * (m : ℝ)⁻¹ * lam)) := by
  have hprobU : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ico]⟩
  let g : (ℝ × Measure (ℝ × ℝ)) → ℝ :=
    fun p ↦ (2 : ℝ) ^ (-τ * (p.1 + (highestOccupiedCellMeas m i p : ℝ)))
  have hg_meas : Measurable g := by
    unfold g
    have hX : Measurable
        (fun p : ℝ × Measure (ℝ × ℝ) ↦ ((highestOccupiedCellMeas m i p : ℤ) : ℝ)) :=
      (measurable_from_top (f := fun z : ℤ ↦ (z : ℝ))).comp (measurable_highestOccupiedCellMeas m i)
    exact measurable_const.pow (measurable_const.mul (measurable_fst.add hX))
  have hS_meas : MeasurableSet {p : ℝ × Measure (ℝ × ℝ) | x ≤ g p} :=
    measurableSet_le measurable_const hg_meas
  -- Replace `logLogSubsketchGRA` by the measurable surrogate `g (ω.1 i, ω.2)`
  have hae_set : ({ω | x ≤ logLogSubsketchGRA m i τ ω} : Set _) =ᵐ[logLogMeasure m lam]
      {ω | x ≤ g (ω.1 i, ω.2)} := by
    rw [ae_eq_set]
    have h0 := ae_iff.mp (ae_eq_logLogSubsketchGRA_meas i hlam τ)
    have h1 : {ω | x ≤ logLogSubsketchGRA m i τ ω} \ {ω | x ≤ g (ω.1 i, ω.2)} ⊆
        {ω | logLogSubsketchGRA m i τ ω ≠ g (ω.1 i, ω.2)} := fun ω hω heq ↦
      hω.2 (show x ≤ g (ω.1 i, ω.2) by rw [← heq]; exact hω.1)
    have h2 : {ω | x ≤ g (ω.1 i, ω.2)} \ {ω | x ≤ logLogSubsketchGRA m i τ ω} ⊆
        {ω | logLogSubsketchGRA m i τ ω ≠ g (ω.1 i, ω.2)} := fun ω hω heq ↦
      hω.2 (show x ≤ logLogSubsketchGRA m i τ ω by rw [heq]; exact hω.1)
    exact ⟨measure_mono_null h1 h0, measure_mono_null h2 h0⟩
  let proj : ((Fin m → ℝ) × Measure (ℝ × ℝ)) → ℝ × Measure (ℝ × ℝ) := fun ω ↦ (ω.1 i, ω.2)
  have hproj_m : Measurable proj :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  have hpush : (logLogMeasure m lam).map proj =
      (volume.restrict (Ico (0 : ℝ) 1)).prod (dartboardLaw lam) := by
    unfold logLogMeasure
    have heq : proj = Prod.map (fun R : Fin m → ℝ ↦ R i) id := rfl
    rw [heq, ← Measure.map_prod_map _ _ (measurable_pi_apply i) measurable_id, Measure.map_id,
      (measurePreserving_eval (fun _ : Fin m ↦ volume.restrict (Ico (0 : ℝ) 1)) i).map_eq]
  have hmeas_eq : logLogMeasure m lam {ω | x ≤ logLogSubsketchGRA m i τ ω} =
      ∫⁻ r in Ico (0 : ℝ) 1, (dartboardLaw lam) {N | x ≤ g (r, N)} := by
    rw [measure_congr hae_set]
    have hpre : proj ⁻¹' {p | x ≤ g p} = {ω | x ≤ g (ω.1 i, ω.2)} := rfl
    rw [← hpre, ← Measure.map_apply hproj_m hS_meas, hpush, Measure.prod_apply hS_meas]
    rfl
  -- Evaluate the inner section measure for each `r ∈ Ico 0 1`
  let a : ℝ := -Real.logb 2 (x ^ τ⁻¹)
  have hsec : ∀ r ∈ Ico (0 : ℝ) 1,
      dartboardLaw lam {N | x ≤ g (r, N)} =
        ENNReal.ofReal (Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(⌊a - r⌋ : ℝ) - r)))) := by
    intro r hr
    have haeN : ({N : Measure (ℝ × ℝ) | x ≤ g (r, N)} : Set _) =ᵐ[dartboardLaw lam]
        {N | N (dartboardUpperStrip m i r ⌊a - r⌋) = 0} := by
      have hgood := ae_mem_goodDartboard i hlam
      have hzero : dartboardLaw lam (goodDartboard m i)ᶜ = 0 := by rwa [ae_iff] at hgood
      rw [ae_eq_set]
      have hiff : ∀ N ∈ goodDartboard m i,
          (x ≤ g (r, N)) ↔ N (dartboardUpperStrip m i r ⌊a - r⌋) = 0 := by
        intro N hN
        have hgval : g (r, N) = (2 : ℝ) ^ (-τ * (r + (highestOccupiedCell m i r N : ℝ))) := by
          simp [g, highestOccupiedCellMeas, hr, hN]
        rw [hgval, ← highestOccupiedCell_cast_le_iff i hr hN (a - r)]
        have hx2 : x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos one_lt_two.ne' hx).symm
        have hlog_pow : Real.logb 2 (x ^ τ⁻¹) = τ⁻¹ * Real.logb 2 x :=
          Real.logb_rpow_eq_mul_logb_of_pos hx
        calc
          x ≤ (2 : ℝ) ^ (-τ * (r + (highestOccupiedCell m i r N : ℝ)))
              ↔ (2 : ℝ) ^ Real.logb 2 x ≤
                  (2 : ℝ) ^ (-τ * (r + (highestOccupiedCell m i r N : ℝ))) := by
                conv_lhs => rw [hx2]
          _ ↔ Real.logb 2 x ≤ -τ * (r + (highestOccupiedCell m i r N : ℝ)) :=
                Real.rpow_le_rpow_left_iff one_lt_two
          _ ↔ (highestOccupiedCell m i r N : ℝ) ≤ a - r := by
                simp only [a, hlog_pow]
                constructor <;> intro h
                · have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hτ.le)
                  have h2 : τ⁻¹ * (-τ * (r + (highestOccupiedCell m i r N : ℝ))) =
                      -(r + (highestOccupiedCell m i r N : ℝ)) := by field_simp [hτ.ne']
                  linarith
                · have h1 := mul_le_mul_of_nonneg_left h hτ.le
                  have h2 : τ * (-(τ⁻¹ * Real.logb 2 x) - r) = -Real.logb 2 x - τ * r := by
                    field_simp [hτ.ne']
                  linarith
      have hsub1 : {N : Measure (ℝ × ℝ) | x ≤ g (r, N)} \
          {N | N (dartboardUpperStrip m i r ⌊a - r⌋) = 0} ⊆ (goodDartboard m i)ᶜ :=
        fun N hN hmem ↦ hN.2 ((hiff N hmem).mp hN.1)
      have hsub2 : {N : Measure (ℝ × ℝ) | N (dartboardUpperStrip m i r ⌊a - r⌋) = 0} \
          {N | x ≤ g (r, N)} ⊆ (goodDartboard m i)ᶜ :=
        fun N hN hmem ↦ hN.2 ((hiff N hmem).mpr hN.1)
      exact ⟨measure_mono_null hsub1 hzero, measure_mono_null hsub2 hzero⟩
    rw [measure_congr haeN]
    have hfree := dartboardLaw_upperStrip_free_prob hlam m i r ⌊a - r⌋
    rw [Measure.real] at hfree
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hfree]
  -- Convert `lintegral` on `Ico 0 1` to `intervalIntegral` on `0..1`
  have hlint_eq : logLogMeasure m lam {ω | x ≤ logLogSubsketchGRA m i τ ω} =
      ENNReal.ofReal (∫ r in (0 : ℝ)..1,
        Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(⌊a - r⌋ : ℝ) - r)))) := by
    rw [hmeas_eq, setLIntegral_congr_fun measurableSet_Ico hsec]
    let φ : ℝ → ℝ := fun r ↦ Real.exp (-(lam * (m : ℝ)⁻¹ * (2 : ℝ) ^ (-(⌊a - r⌋ : ℝ) - r)))
    have hφ_meas : Measurable φ := by
      unfold φ
      have hfl : Measurable (fun r : ℝ ↦ ((⌊a - r⌋ : ℤ) : ℝ)) :=
        (measurable_from_top (f := fun z : ℤ ↦ (z : ℝ))).comp
          ((measurable_const.sub measurable_id).floor)
      exact Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_const.pow (hfl.neg.sub measurable_id))).neg)
    have hφ_int : IntegrableOn φ (Ico (0 : ℝ) 1) := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono'
        hφ_meas.aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i)
      exact neg_nonpos.mpr (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hφ_int
      (Eventually.of_forall fun r ↦ (Real.exp_pos _).le),
      setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [Measure.real, hlint_eq, ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ (Real.exp_pos _).le),
    intervalIntegral_exp_floor_shift a (lam * (m : ℝ)⁻¹)]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have h2a : (2 : ℝ) ^ (-a + r) = x ^ τ⁻¹ * (2 : ℝ) ^ r := by
    rw [Real.rpow_add two_pos]
    simp only [a, neg_neg, Real.rpow_logb two_pos one_lt_two.ne' (Real.rpow_pos_of_pos hx _)]
  rw [h2a]
  congr 1; ring

/-- Lemma 2 (`main.tex:823-826`): for every `τ > 0` and column `i : Fin m`, the LogLog subsketch
`τ`-GRA `A_{λ;τ}^{(i)}` is `τ`-scale-invariant. -/
theorem logLog_isTauScaleInvariant {m : ℕ} (i : Fin m) {τ : ℝ} (hτ : 0 < τ) :
    IsTauScaleInvariant τ (logLogMeasure m) (fun _ ↦ logLogSubsketchGRA m i τ) := by
  intro lam hlam
  have hm1 := aemeasurable_logLogSubsketchGRA i hlam τ
  have hm2 : AEMeasurable (fun ω ↦ lam ^ (-τ) * logLogSubsketchGRA m i τ ω) (logLogMeasure m 1) :=
    (measurable_const_mul _).comp_aemeasurable (aemeasurable_logLogSubsketchGRA i one_pos τ)
  refine ⟨hm1, hm2, Measure.ext_of_Ici _ _ fun x ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm1 measurableSet_Ici,
    Measure.map_apply_of_aemeasurable hm2 measurableSet_Ici]
  by_cases hx : 0 < x
  · have hpos : 0 < lam ^ τ * x := mul_pos (Real.rpow_pos_of_pos hlam τ) hx
    have hpre2 : (fun ω ↦ lam ^ (-τ) * logLogSubsketchGRA m i τ ω) ⁻¹' Ici x =
        {ω | lam ^ τ * x ≤ logLogSubsketchGRA m i τ ω} := by
      ext ω
      simp only [mem_preimage, mem_Ici, mem_ofPred_eq]
      rw [Real.rpow_neg hlam.le]
      exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hlam τ)).trans (by rw [mul_comm])
    rw [hpre2]
    have h1 := logLog_tail_prob i hlam hτ hx
    have h2 := logLog_tail_prob i one_pos hτ hpos
    have hrhs : (∫ r in (0 : ℝ)..1, Real.exp (-(x ^ τ⁻¹ * (2 : ℝ) ^ r * (m : ℝ)⁻¹ * lam))) =
        ∫ r in (0 : ℝ)..1, Real.exp (-((lam ^ τ * x) ^ τ⁻¹ * (2 : ℝ) ^ r * (m : ℝ)⁻¹ * 1)) := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [Real.mul_rpow (Real.rpow_pos_of_pos hlam τ).le hx.le, ← Real.rpow_mul hlam.le,
        mul_inv_cancel₀ hτ.ne', Real.rpow_one]
      congr 1; ring
    have heq_real : (logLogMeasure m lam).real {ω | x ≤ logLogSubsketchGRA m i τ ω} =
        (logLogMeasure m 1).real {ω | lam ^ τ * x ≤ logLogSubsketchGRA m i τ ω} :=
      h1.trans (hrhs.trans h2.symm)
    conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact congrArg ENNReal.ofReal heq_real
  · have hle0 : x ≤ 0 := not_lt.mp hx
    have huniv1 : (logLogSubsketchGRA m i τ) ⁻¹' Ici x = Set.univ := by
      ext ω; simp only [mem_preimage, mem_Ici, mem_univ, iff_true, logLogSubsketchGRA]
      exact hle0.trans (Real.rpow_pos_of_pos two_pos _).le
    have huniv2 : (fun ω ↦ lam ^ (-τ) * logLogSubsketchGRA m i τ ω) ⁻¹' Ici x = Set.univ := by
      ext ω; simp only [mem_preimage, mem_Ici, mem_univ, iff_true, logLogSubsketchGRA]
      exact hle0.trans (mul_nonneg (Real.rpow_pos_of_pos hlam _).le
        (Real.rpow_pos_of_pos two_pos _).le)
    rw [huniv1, huniv2, measure_univ, measure_univ]

/-- Rescaling invariance across sketch sizes `m`: the rescaled subsketch
`m ^ (-τ) * logLogSubsketchGRA m i τ` under `logLogMeasure m lam` is identically distributed to
the single-column subsketch `logLogSubsketchGRA 1 0 τ` under `logLogMeasure 1 lam`. -/
theorem logLog_rescaled_identDistrib {m : ℕ} (i : Fin m) {lam τ : ℝ} (hlam : 0 < lam)
    (hτ : 0 < τ) :
    IdentDistrib (fun ω ↦ (m : ℝ) ^ (-τ) * logLogSubsketchGRA m i τ ω)
      (logLogSubsketchGRA 1 0 τ) (logLogMeasure m lam) (logLogMeasure 1 lam) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i)
  have hm1 : AEMeasurable (fun ω ↦ (m : ℝ) ^ (-τ) * logLogSubsketchGRA m i τ ω)
      (logLogMeasure m lam) :=
    (measurable_const_mul _).comp_aemeasurable (aemeasurable_logLogSubsketchGRA i hlam τ)
  have hm2 := aemeasurable_logLogSubsketchGRA (0 : Fin 1) hlam τ
  refine ⟨hm1, hm2, Measure.ext_of_Ici _ _ fun x ↦ ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm1 measurableSet_Ici,
    Measure.map_apply_of_aemeasurable hm2 measurableSet_Ici]
  by_cases hx : 0 < x
  · have hpos : 0 < (m : ℝ) ^ τ * x := mul_pos (Real.rpow_pos_of_pos hm τ) hx
    have hpre1 : (fun ω ↦ (m : ℝ) ^ (-τ) * logLogSubsketchGRA m i τ ω) ⁻¹' Ici x =
        {ω | (m : ℝ) ^ τ * x ≤ logLogSubsketchGRA m i τ ω} := by
      ext ω
      simp only [mem_preimage, mem_Ici, mem_ofPred_eq]
      rw [Real.rpow_neg hm.le]
      exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hm τ)).trans (by rw [mul_comm])
    rw [hpre1]
    have h1 := logLog_tail_prob i hlam hτ hpos
    have h2 := logLog_tail_prob (0 : Fin 1) hlam hτ hx
    have hrhs : (∫ r in (0 : ℝ)..1,
          Real.exp (-(((m : ℝ) ^ τ * x) ^ τ⁻¹ * (2 : ℝ) ^ r * (m : ℝ)⁻¹ * lam))) =
        ∫ r in (0 : ℝ)..1, Real.exp (-(x ^ τ⁻¹ * (2 : ℝ) ^ r * ((1 : ℕ) : ℝ)⁻¹ * lam)) := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [Real.mul_rpow (Real.rpow_pos_of_pos hm τ).le hx.le, ← Real.rpow_mul hm.le,
        mul_inv_cancel₀ hτ.ne', Real.rpow_one]
      have hcancel : (m : ℝ) * x ^ τ⁻¹ * (2 : ℝ) ^ r * (m : ℝ)⁻¹ * lam =
          x ^ τ⁻¹ * (2 : ℝ) ^ r * ((1 : ℕ) : ℝ)⁻¹ * lam := by
        simp only [Nat.cast_one, inv_one, mul_one]; field_simp [hm.ne']
      rw [hcancel]
    have heq_real : (logLogMeasure m lam).real {ω | (m : ℝ) ^ τ * x ≤ logLogSubsketchGRA m i τ ω} =
        (logLogMeasure 1 lam).real {ω | x ≤ logLogSubsketchGRA 1 0 τ ω} :=
      h1.trans (hrhs.trans h2.symm)
    conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact congrArg ENNReal.ofReal heq_real
  · have hle0 : x ≤ 0 := not_lt.mp hx
    have huniv1 : (fun ω ↦ (m : ℝ) ^ (-τ) * logLogSubsketchGRA m i τ ω) ⁻¹' Ici x = Set.univ := by
      ext ω; simp only [mem_preimage, mem_Ici, mem_univ, iff_true, logLogSubsketchGRA]
      exact hle0.trans (mul_nonneg (Real.rpow_pos_of_pos hm _).le
        (Real.rpow_pos_of_pos two_pos _).le)
    have huniv2 : (logLogSubsketchGRA 1 0 τ) ⁻¹' Ici x = Set.univ := by
      ext ω; simp only [mem_preimage, mem_Ici, mem_univ, iff_true, logLogSubsketchGRA]
      exact hle0.trans (Real.rpow_pos_of_pos two_pos _).le
    rw [huniv1, huniv2, measure_univ, measure_univ]

/-! ### Proposition 1 (`prop:ll`, `main.tex:838-843`) and negative moment -/

/-- Exact `L²` integrability and moments of `logLogSubsketchGRA m i τ` at `λ = 1`. -/
private lemma logLogSubsketchGRA_memLp2_and_moments {m : ℕ} (i : Fin m) {τ : ℝ} (hτ : 0 < τ) :
    MemLp (logLogSubsketchGRA m i τ) 2 (logLogMeasure m 1) ∧
      ∫ ω, logLogSubsketchGRA m i τ ω ∂(logLogMeasure m 1) =
        (m : ℝ) ^ τ * Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2) ∧
      ∫ ω, (logLogSubsketchGRA m i τ ω) ^ 2 ∂(logLogMeasure m 1) =
        (m : ℝ) ^ (2 * τ) * Real.Gamma (2 * τ) * ((1 - (2 : ℝ) ^ (-(2 * τ))) / Real.log 2) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i)
  have hae := aemeasurable_logLogSubsketchGRA i one_pos τ
  have hnn : ∀ ω, 0 ≤ logLogSubsketchGRA m i τ ω := fun ω ↦ (Real.rpow_pos_of_pos two_pos _).le
  -- First moment via layercake + `xi_eq`
  have hlint1 : ∫⁻ ω, ENNReal.ofReal (logLogSubsketchGRA m i τ ω) ∂(logLogMeasure m 1) =
      ENNReal.ofReal (xi 2 τ⁻¹ (m : ℝ)⁻¹) := by
    rw [lintegral_eq_lintegral_meas_le _ (Eventually.of_forall hnn) hae]
    have hcongr : ∀ x ∈ Ioi (0 : ℝ),
        (logLogMeasure m 1) {ω | x ≤ logLogSubsketchGRA m i τ ω} =
          ENNReal.ofReal (∫ r in (0 : ℝ)..1, Real.exp (-((2 : ℝ) ^ r * x ^ τ⁻¹ * (m : ℝ)⁻¹))) := by
      intro x hx
      have ht := logLog_tail_prob i one_pos hτ hx
      rw [Measure.real] at ht
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ht]
      congr 1
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    exact (ofReal_integral_eq_lintegral_ofReal
      (integrableOn_xi_integrand two_pos (inv_pos.mpr hτ) (inv_pos.mpr hm))
      (Eventually.of_forall fun x ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ (Real.exp_pos _).le)).symm
  have hint1 : Integrable (logLogSubsketchGRA m i τ) (logLogMeasure m 1) := by
    refine ⟨hae.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hnn ω), hlint1]
    exact ENNReal.ofReal_lt_top
  have hxi1_val : xi 2 τ⁻¹ (m : ℝ)⁻¹ =
      (m : ℝ) ^ τ * Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2) := by
    rw [xi_eq two_pos one_lt_two.ne' (inv_pos.mpr hτ) (inv_pos.mpr hm), inv_inv,
      Real.inv_rpow hm.le, Real.rpow_neg hm.le, inv_inv]
  have hmean : ∫ ω, logLogSubsketchGRA m i τ ω ∂(logLogMeasure m 1) =
      (m : ℝ) ^ τ * Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint1 (Eventually.of_forall hnn)
    rw [hlint1] at h1
    have hxi1_nn : 0 ≤ xi 2 τ⁻¹ (m : ℝ)⁻¹ :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ (Real.exp_pos _).le
    have hint1_nn : 0 ≤ ∫ ω, logLogSubsketchGRA m i τ ω ∂(logLogMeasure m 1) :=
      integral_nonneg hnn
    rw [← hxi1_val]
    exact (ENNReal.ofReal_eq_ofReal_iff hint1_nn hxi1_nn).mp h1
  -- Second moment via layercake + `xi_eq`
  have hlint2 : ∫⁻ ω, ENNReal.ofReal ((logLogSubsketchGRA m i τ ω) ^ 2) ∂(logLogMeasure m 1) =
      ENNReal.ofReal (xi 2 (τ⁻¹ / 2) (m : ℝ)⁻¹) := by
    rw [lintegral_eq_lintegral_meas_le _ (Eventually.of_forall fun ω ↦ sq_nonneg _)
      (hae.pow_const 2)]
    have hcongr : ∀ x ∈ Ioi (0 : ℝ),
        (logLogMeasure m 1) {ω | x ≤ (logLogSubsketchGRA m i τ ω) ^ 2} =
          ENNReal.ofReal (∫ r in (0 : ℝ)..1,
            Real.exp (-((2 : ℝ) ^ r * x ^ (τ⁻¹ / 2) * (m : ℝ)⁻¹))) := by
      intro x hx
      have hset : {ω | x ≤ (logLogSubsketchGRA m i τ ω) ^ 2} =
          {ω | Real.sqrt x ≤ logLogSubsketchGRA m i τ ω} := by
        ext ω
        simp only [mem_ofPred_eq]
        constructor
        · intro h; exact Real.sqrt_le_iff.mpr ⟨hnn ω, h⟩
        · intro h
          have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg x) h 2
          rwa [Real.sq_sqrt hx.le] at h2
      rw [hset]
      have ht := logLog_tail_prob i one_pos hτ (Real.sqrt_pos.mpr hx)
      rw [Measure.real] at ht
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ht]
      congr 1
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have hsqrt_pow : (Real.sqrt x) ^ τ⁻¹ = x ^ (τ⁻¹ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; congr 1; ring
      rw [hsqrt_pow]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    exact (ofReal_integral_eq_lintegral_ofReal
      (integrableOn_xi_integrand two_pos (by positivity) (inv_pos.mpr hm))
      (Eventually.of_forall fun x ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ (Real.exp_pos _).le)).symm
  have hint2 : Integrable (fun ω ↦ (logLogSubsketchGRA m i τ ω) ^ 2) (logLogMeasure m 1) := by
    refine ⟨(hae.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (sq_nonneg _), hlint2]
    exact ENNReal.ofReal_lt_top
  have hL2 : MemLp (logLogSubsketchGRA m i τ) 2 (logLogMeasure m 1) :=
    (memLp_two_iff_integrable_sq hae.aestronglyMeasurable).mpr hint2
  have hxi2_val : xi 2 (τ⁻¹ / 2) (m : ℝ)⁻¹ =
      (m : ℝ) ^ (2 * τ) * Real.Gamma (2 * τ) * ((1 - (2 : ℝ) ^ (-(2 * τ))) / Real.log 2) := by
    rw [xi_eq two_pos one_lt_two.ne' (by positivity) (inv_pos.mpr hm)]
    have hinv : (τ⁻¹ / 2)⁻¹ = 2 * τ := by field_simp [hτ.ne']
    rw [hinv, Real.inv_rpow hm.le, Real.rpow_neg hm.le, inv_inv]
  have hsq_mean : ∫ ω, (logLogSubsketchGRA m i τ ω) ^ 2 ∂(logLogMeasure m 1) =
      (m : ℝ) ^ (2 * τ) * Real.Gamma (2 * τ) * ((1 - (2 : ℝ) ^ (-(2 * τ))) / Real.log 2) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [hlint2] at h1
    have hxi2_nn : 0 ≤ xi 2 (τ⁻¹ / 2) (m : ℝ)⁻¹ :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ (Real.exp_pos _).le
    have hint2_nn : 0 ≤ ∫ ω, (logLogSubsketchGRA m i τ ω) ^ 2 ∂(logLogMeasure m 1) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [← hxi2_val]
    exact (ENNReal.ofReal_eq_ofReal_iff hint2_nn hxi2_nn).mp h1
  exact ⟨hL2, hmean, hsq_mean⟩

/-- Proposition 1 (`prop:ll`, `main.tex:838-843`): exact normalized expectation and variance of a
LogLog subsketch `τ`-GRA `A_{1;τ}^{(i)}` for any `τ > 0`. -/
theorem prop_ll {m : ℕ} (i : Fin m) {τ : ℝ} (hτ : 0 < τ) :
    (m : ℝ) ^ (-τ) * ∫ ω, logLogSubsketchGRA m i τ ω ∂(logLogMeasure m 1) =
        Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2) ∧
      (m : ℝ) ^ (-(2 * τ)) * variance (logLogSubsketchGRA m i τ) (logLogMeasure m 1) =
        Real.Gamma (2 * τ) * ((1 - (2 : ℝ) ^ (-(2 * τ))) / Real.log 2) -
          (Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2)) ^ 2 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos i)
  obtain ⟨hL2, hmean, hsq⟩ := logLogSubsketchGRA_memLp2_and_moments i hτ
  have hcancel1 : (m : ℝ) ^ (-τ) * (m : ℝ) ^ τ = 1 := by
    rw [← Real.rpow_add hm, neg_add_cancel, Real.rpow_zero]
  have hcancel2 : (m : ℝ) ^ (-(2 * τ)) * (m : ℝ) ^ (2 * τ) = 1 := by
    rw [← Real.rpow_add hm, neg_add_cancel, Real.rpow_zero]
  have hmsq : ((m : ℝ) ^ τ) ^ 2 = (m : ℝ) ^ (2 * τ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]; congr 1; ring
  constructor
  · rw [hmean]
    calc
      (m : ℝ) ^ (-τ) * ((m : ℝ) ^ τ * Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2))
          = ((m : ℝ) ^ (-τ) * (m : ℝ) ^ τ) *
              (Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2)) := by ring
      _ = Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2) := by rw [hcancel1, one_mul]
  · rw [variance_eq_sub hL2]
    change (m : ℝ) ^ (-(2 * τ)) *
      ((∫ ω, (logLogSubsketchGRA m i τ ω) ^ 2 ∂(logLogMeasure m 1)) -
        (∫ ω, logLogSubsketchGRA m i τ ω ∂(logLogMeasure m 1)) ^ 2) = _
    rw [hsq, hmean]
    have hmul_sq : ((m : ℝ) ^ τ * Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2)) ^ 2 =
        (m : ℝ) ^ (2 * τ) * (Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2)) ^ 2 := by
      rw [← hmsq]; ring
    rw [hmul_sq]
    calc
      (m : ℝ) ^ (-(2 * τ)) *
          ((m : ℝ) ^ (2 * τ) * Real.Gamma (2 * τ) * ((1 - (2 : ℝ) ^ (-(2 * τ))) / Real.log 2) -
            (m : ℝ) ^ (2 * τ) * (Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2)) ^ 2)
          = ((m : ℝ) ^ (-(2 * τ)) * (m : ℝ) ^ (2 * τ)) *
              (Real.Gamma (2 * τ) * ((1 - (2 : ℝ) ^ (-(2 * τ))) / Real.log 2) -
                (Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2)) ^ 2) := by ring
      _ = Real.Gamma (2 * τ) * ((1 - (2 : ℝ) ^ (-(2 * τ))) / Real.log 2) -
            (Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2)) ^ 2 := by
          rw [hcancel2, one_mul]

/-- Negative moment of `logLogSubsketchGRA 1 0 τ` at exponent `-1 / (2τ)`:
needed to instantiate the sharp left-tail condition of Theorem 2 (`thm_asymp`). -/
private lemma logLogSubsketchGRA_integrable_neg_moment {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun ω ↦ (logLogSubsketchGRA 1 0 τ ω) ^ (-(2 * τ)⁻¹)) (logLogMeasure 1 1) := by
  let A : ((Fin 1 → ℝ) × Measure (ℝ × ℝ)) → ℝ := logLogSubsketchGRA 1 0 τ
  let α : ℝ := (2 * τ)⁻¹
  have hα : 0 < α := by positivity
  have hA_ae : AEMeasurable A (logLogMeasure 1 1) :=
    aemeasurable_logLogSubsketchGRA (0 : Fin 1) one_pos τ
  have hA_pos : ∀ ω, 0 < A ω := fun ω ↦ Real.rpow_pos_of_pos two_pos _
  have hneg_ae : AEMeasurable (fun ω ↦ (A ω) ^ (-α)) (logLogMeasure 1 1) :=
    hA_ae.pow_const (-α)
  have hneg_nn : ∀ ω, 0 ≤ (A ω) ^ (-α) := fun ω ↦ (Real.rpow_pos_of_pos (hA_pos ω) _).le
  -- Bound `ℙ(A^(-α) ≥ t) ≤ min 1 (C * t^(-2))` for `t > 0`
  let C : ℝ := 2 * (2 : ℝ) ^ τ⁻¹
  have hC_pos : 0 < C := by positivity
  have htail : ∀ t : ℝ, 0 < t →
      (logLogMeasure 1 1) {ω | t ≤ (A ω) ^ (-α)} ≤
        ENNReal.ofReal (if t ≤ 1 then 1 else C * t ^ (-2 : ℝ)) := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · simp only [ht1, ↓reduceIte, ENNReal.ofReal_one]
      exact prob_le_one
    · simp only [ht1, ↓reduceIte]
      have ht_gt : 1 < t := not_le.mp ht1
      let y : ℝ := 2 * t ^ (-(2 * τ))
      have hy_pos : 0 < y := by positivity
      have hsub : {ω | t ≤ (A ω) ^ (-α)} ⊆ {ω | y ≤ A ω}ᶜ := by
        intro ω hω hge
        simp only [mem_ofPred_eq] at hω hge
        have h1 : (A ω) ^ α ≤ t⁻¹ := by
          rw [Real.rpow_neg (hA_pos ω).le] at hω
          exact (le_inv_comm₀ ht (Real.rpow_pos_of_pos (hA_pos ω) α)).mp hω
        have h2 : A ω ≤ t ^ (-(2 * τ)) := by
          have hp := Real.rpow_le_rpow (Real.rpow_pos_of_pos (hA_pos ω) α).le h1
            (by positivity : 0 ≤ 2 * τ)
          rw [← Real.rpow_mul (hA_pos ω).le, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at hp
          have hmul : α * (2 * τ) = 1 := inv_mul_cancel₀ (by positivity)
          rwa [hmul, Real.rpow_one] at hp
        have hlt : t ^ (-(2 * τ)) < y := by
          simp only [y]; linarith [Real.rpow_pos_of_pos ht (-(2 * τ))]
        linarith
      have hcompl : (logLogMeasure 1 1).real {ω | y ≤ A ω}ᶜ =
          1 - (logLogMeasure 1 1).real {ω | y ≤ A ω} := by
        let A' := hA_ae.mk A
        have hA'_eq : A =ᵐ[logLogMeasure 1 1] A' := hA_ae.ae_eq_mk
        have hset_eq : ({ω | y ≤ A ω} : Set _) =ᵐ[logLogMeasure 1 1] {ω | y ≤ A' ω} := by
          rw [ae_eq_set]
          have h0 := ae_iff.mp hA'_eq
          have hsub1 : {ω | y ≤ A ω} \ {ω | y ≤ A' ω} ⊆ {ω | A ω ≠ A' ω} :=
            fun ω hω heq ↦ hω.2 (show y ≤ A' ω by rw [← heq]; exact hω.1)
          have hsub2 : {ω | y ≤ A' ω} \ {ω | y ≤ A ω} ⊆ {ω | A ω ≠ A' ω} :=
            fun ω hω heq ↦ hω.2 (show y ≤ A ω by rw [heq]; exact hω.1)
          exact ⟨measure_mono_null hsub1 h0, measure_mono_null hsub2 h0⟩
        have hcompl_eq : ({ω | y ≤ A ω}ᶜ : Set _) =ᵐ[logLogMeasure 1 1] {ω | y ≤ A' ω}ᶜ :=
          hset_eq.compl
        rw [Measure.real, Measure.real, measure_congr hcompl_eq, measure_congr hset_eq]
        exact probReal_compl_eq_one_sub (measurableSet_le measurable_const hA_ae.measurable_mk)
      have hprob_y := logLog_tail_prob (0 : Fin 1) one_pos hτ hy_pos
      have hge_exp : 1 - 2 * y ^ τ⁻¹ ≤ (logLogMeasure 1 1).real {ω | y ≤ A ω} := by
        rw [hprob_y]
        have h1 : (1 - 2 * y ^ τ⁻¹) = ∫ _r in (0 : ℝ)..1, (1 - 2 * y ^ τ⁻¹) := by simp
        rw [h1]
        refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) 0 1) fun r hr ↦ ?_
        have h2r : (2 : ℝ) ^ r ≤ 2 := by
          calc (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hr.2
            _ = 2 := Real.rpow_one 2
        have hle_exp : 1 - 2 * y ^ τ⁻¹ ≤ Real.exp (-(2 * y ^ τ⁻¹)) := by
          linarith [Real.add_one_le_exp (-(2 * y ^ τ⁻¹))]
        refine hle_exp.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
        simp only [Nat.cast_one, inv_one, mul_one]
        nlinarith [Real.rpow_pos_of_pos hy_pos τ⁻¹]
      have hy_pow : 2 * y ^ τ⁻¹ = C * t ^ (-2 : ℝ) := by
        simp only [y, C]
        rw [Real.mul_rpow zero_le_two (Real.rpow_pos_of_pos ht _).le, ← Real.rpow_mul ht.le]
        have hexp : -(2 * τ) * τ⁻¹ = -2 := by field_simp [hτ.ne']
        rw [hexp]; ring
      have hreal_le : (logLogMeasure 1 1).real {ω | t ≤ (A ω) ^ (-α)} ≤ C * t ^ (-2 : ℝ) := by
        calc
          (logLogMeasure 1 1).real {ω | t ≤ (A ω) ^ (-α)}
              ≤ (logLogMeasure 1 1).real {ω | y ≤ A ω}ᶜ := measureReal_mono hsub
          _ = 1 - (logLogMeasure 1 1).real {ω | y ≤ A ω} := hcompl
          _ ≤ 2 * y ^ τ⁻¹ := by linarith
          _ = C * t ^ (-2 : ℝ) := hy_pow
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hreal_le
  -- Integrate the dominating tail on `(0, ∞)`
  have hdom_int : IntegrableOn
      (fun t : ℝ ↦ if t ≤ 1 then (1 : ℝ) else C * t ^ (-2 : ℝ)) (Ioi 0) := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, integrableOn_union]
    constructor
    · refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).congr_fun
        (fun t ht ↦ by simp [ht.2]) measurableSet_Ioc
    · have hint_pow : IntegrableOn (fun t : ℝ ↦ C * t ^ (-2 : ℝ)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C
      exact hint_pow.congr_fun (fun t ht ↦ by simp [not_le.mpr ht]) measurableSet_Ioi
  have hdom_nn : ∀ t : ℝ, 0 ≤ (if t ≤ 1 then (1 : ℝ) else C * t ^ (-2 : ℝ)) := fun t ↦ by
    split_ifs with h
    · exact zero_le_one
    · exact mul_nonneg hC_pos.le (Real.rpow_nonneg (zero_le_one.trans (le_of_not_ge h)) _)
  have hlint_lt : ∫⁻ ω, ENNReal.ofReal ((A ω) ^ (-α)) ∂(logLogMeasure 1 1) < ⊤ := by
    rw [lintegral_eq_lintegral_meas_le _ (Eventually.of_forall hneg_nn) hneg_ae]
    calc
      ∫⁻ t in Ioi (0 : ℝ), (logLogMeasure 1 1) {ω | t ≤ (A ω) ^ (-α)}
          ≤ ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (if t ≤ 1 then (1 : ℝ) else C * t ^ (-2 : ℝ)) :=
            setLIntegral_mono_ae' measurableSet_Ioi
              (Eventually.of_forall fun t ht ↦ htail t ht)
      _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), if t ≤ 1 then (1 : ℝ) else C * t ^ (-2 : ℝ)) :=
            (ofReal_integral_eq_lintegral_ofReal hdom_int
              (Eventually.of_forall hdom_nn)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨hneg_ae.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hneg_nn ω)]
  exact hlint_lt

/-! ### Theorem 3 (`thm:ll`, `main.tex:872-882`) -/

/-- Exact rewrite of `logLogEstimator m τ` as `tGRAEstimator m τ μ` on rescaled subsketches
`X_i = m ^ (-τ) * A_i`. -/
private lemma logLogEstimator_eq_tGRAEstimator {m : ℕ} (hm : 0 < m) {τ : ℝ} (hτ : 0 < τ)
    (ω : (Fin m → ℝ) × Measure (ℝ × ℝ)) :
    logLogEstimator m τ ω =
      tGRAEstimator m τ (Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2))
        (fun i ω ↦ (m : ℝ) ^ (-τ) * logLogSubsketchGRA m i τ ω) ω := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [tGRAEstimator_eq_rpow_mul_star,
    tGRAEstimatorStar_const_mul (X := fun i ω ↦ logLogSubsketchGRA m i τ ω)
      (Real.rpow_pos_of_pos hmR (-τ)).le fun i ↦ (Real.rpow_pos_of_pos two_pos _).le,
    ← Real.rpow_mul hmR.le, ← logLogBiasConst_eq_rpow]
  have hexp : -τ * -τ⁻¹ = 1 := by field_simp [hτ.ne']
  rw [hexp, Real.rpow_one]
  unfold logLogEstimator
  change (m : ℝ) * logLogBiasConst τ *
      tGRAEstimatorStar m τ (fun i ω ↦ logLogSubsketchGRA m i τ ω) ω =
    logLogBiasConst τ * ((m : ℝ) *
      tGRAEstimatorStar m τ (fun i ω ↦ logLogSubsketchGRA m i τ ω) ω)
  ring

/-- Theorem 3 (`thm:ll`, `main.tex:872-882`): for any `τ > 0`, the LogLog `τ`-GRA estimator
`logLogEstimator m τ` is scale-invariant for every `m > 0`, asymptotically unbiased as `m → ∞`
for every `λ > 0`, and has asymptotic normalized relative variance `logLogLimVar τ`. -/
theorem thm_ll {τ : ℝ} (hτ : 0 < τ) :
    (∀ m : ℕ, 0 < m → IsScaleInvariant (logLogMeasure m) (fun _ ↦ logLogEstimator m τ)) ∧
      (∀ lam : ℝ, 0 < lam →
        Tendsto (fun m : ℕ ↦ ∫ ω, logLogEstimator m τ ω ∂(logLogMeasure m lam))
          atTop (𝓝 lam) ∧
        Tendsto (fun m : ℕ ↦ (m : ℝ) * lam ^ (-2 : ℝ) *
            variance (logLogEstimator m τ) (logLogMeasure m lam))
          atTop (𝓝 (logLogLimVar τ))) := by
  let A : ℝ → ((Fin 1 → ℝ) × Measure (ℝ × ℝ)) → ℝ := fun _ ↦ logLogSubsketchGRA 1 0 τ
  let X : ∀ m : ℕ, ℝ → Fin m → ((Fin m → ℝ) × Measure (ℝ × ℝ)) → ℝ :=
    fun m _ i ω ↦ (m : ℝ) ^ (-τ) * logLogSubsketchGRA m i τ ω
  have hτ_inv : IsTauScaleInvariant τ (logLogMeasure 1) A :=
    logLog_isTauScaleInvariant (0 : Fin 1) hτ
  have hA_pos : ∀ᵐ ω ∂(logLogMeasure 1 1), 0 < A 1 ω :=
    Eventually.of_forall fun ω ↦ Real.rpow_pos_of_pos two_pos _
  have hA_L2 : MemLp (A 1) 2 (logLogMeasure 1 1) :=
    (logLogSubsketchGRA_memLp2_and_moments (0 : Fin 1) hτ).1
  have hA_neg : ∃ α : ℝ, 0 < α ∧ Integrable (fun ω ↦ (A 1 ω) ^ (-α)) (logLogMeasure 1 1) :=
    ⟨(2 * τ)⁻¹, by positivity, logLogSubsketchGRA_integrable_neg_moment hτ⟩
  have hX_indep : ∀ m lam, 0 < lam → iIndepFun (X m lam) (logLogMeasure m lam) := fun m lam hlam ↦
    (iIndepFun_logLogSubsketchGRA m hlam τ).comp (fun _ x ↦ (m : ℝ) ^ (-τ) * x)
      (fun _ ↦ measurable_const_mul _)
  have hX_id : ∀ m lam, 0 < lam → ∀ i : Fin m,
      IdentDistrib (X m lam i) (A lam) (logLogMeasure m lam) (logLogMeasure 1 lam) :=
    fun m lam hlam i ↦ logLog_rescaled_identDistrib i hlam hτ
  have hprop1 := prop_ll (0 : Fin 1) hτ
  have hμ_eq : ∫ ω, A 1 ω ∂(logLogMeasure 1 1) =
      Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2) := by
    simpa [A, Real.one_rpow] using hprop1.1
  have hvar_eq : variance (A 1) (logLogMeasure 1 1) =
      Real.Gamma (2 * τ) * ((1 - (2 : ℝ) ^ (-(2 * τ))) / Real.log 2) -
        (Real.Gamma τ * ((1 - (2 : ℝ) ^ (-τ)) / Real.log 2)) ^ 2 := by
    simpa [A, Real.one_rpow] using hprop1.2
  have hvar_formula :
      τ⁻¹ ^ 2 * (∫ ω, A 1 ω ∂(logLogMeasure 1 1)) ^ (-2 : ℝ) *
          variance (A 1) (logLogMeasure 1 1) = logLogLimVar τ := by
    rw [hμ_eq, hvar_eq]
    exact logLogLimVar_eq_variance_ratio hτ
  constructor
  · intro m hm
    have hstar : IsScaleInvariant (logLogMeasure m) (fun lam ↦ tGRAEstimatorStar m τ (X m lam)) :=
      thm_tscale hτ hτ_inv (hA_pos.mono fun _ h ↦ h.le) (hX_indep m) (hX_id m)
    intro lam hlam
    have hcomp := (hstar lam hlam).comp (measurable_const_mul (logLogBiasConst τ))
    have hL : (fun ω ↦ logLogEstimator m τ ω / lam) =
        (fun x ↦ logLogBiasConst τ * x) ∘ fun ω ↦ tGRAEstimatorStar m τ (X m lam) ω / lam := by
      ext ω
      simp only [Function.comp_apply, logLogEstimator_eq_tGRAEstimator hm hτ,
        tGRAEstimator_eq_rpow_mul_star, ← logLogBiasConst_eq_rpow, mul_div_assoc]; rfl
    have hR : logLogEstimator m τ =
        (fun x ↦ logLogBiasConst τ * x) ∘ tGRAEstimatorStar m τ (X m 1) := by
      ext ω
      simp only [Function.comp_apply, logLogEstimator_eq_tGRAEstimator hm hτ,
        tGRAEstimator_eq_rpow_mul_star, ← logLogBiasConst_eq_rpow]; rfl
    rwa [hL, hR]
  · intro lam hlam
    have hasymp := thm_asymp hτ hτ_inv hA_pos hA_L2 hA_neg hX_indep hX_id hlam
    constructor
    · refine hasymp.2.2.1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      congr 1; ext ω
      rw [hμ_eq, ← logLogEstimator_eq_tGRAEstimator (by omega) hτ ω]
    · have h4 := hasymp.2.2.2
      rw [hvar_formula] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      congr 1; congr 1; ext ω
      rw [hμ_eq, ← logLogEstimator_eq_tGRAEstimator (by omega) hτ ω]

end Papers.arxiv_2208_10578
