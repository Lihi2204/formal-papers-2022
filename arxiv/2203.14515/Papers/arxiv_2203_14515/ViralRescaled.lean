module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Benedetto Piccoli, "A
   measure model for the spread of viral infections with mutations", arXiv:2203.14515,
   https://arxiv.org/abs/2203.14515. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14515.Defs
public import Papers.arxiv_2203_14515.LatticeApprox
public import Papers.arxiv_2203_14515.BarycenterExample
public import Papers.arxiv_2203_14515.QuantileExample
public import Papers.arxiv_2203_14515.QuantileLipschitz
public import Papers.arxiv_2203_14515.GWassCompactness
public import Papers.arxiv_2203_14515.ViralExamples

import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.ContinuousMap.Weierstrass
import Papers.arxiv_2203_14515.CoupledBounds
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.Probability.Density

/-!
# Positive-Source Rescaled Cutoff ODE-MDE System for the Viral Mutation Model

Formalizes the positive-source exponential rescaling `z(t) = e^{-M_ν t}`, `J(t) = e^{M_ν t} I(t)`
for the viral infection ODE-MDE system (`eq:ODE-MDE_exmp`) of Xiaoqian Gong and Benedetto Piccoli,
*A measure model for the spread of viral infections with mutations* (`arXiv:2203.14515`), using
standard Lean axioms.
-/

namespace Papers.arxiv_2203_14515

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

public section

noncomputable section

/-! ### 1. Cutoff Operators and `withDensity` Generalized Wasserstein Estimates -/

/-- Interval clamping `x ↦ max 0 (min x K)` onto `[0, K]`. -/
def clamp0 (K x : ℝ) : ℝ := max 0 (min x K)

theorem clamp0_def (K x : ℝ) : clamp0 K x = max 0 (min x K) := by rfl

@[simp] theorem clamp0_nonneg (K x : ℝ) : 0 ≤ clamp0 K x := le_max_left 0 _

theorem clamp0_le {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : clamp0 K x ≤ K := max_le hK (min_le_right x K)

theorem clamp0_eq_self {K x : ℝ} (hx0 : 0 ≤ x) (hxK : x ≤ K) : clamp0 K x = x := by
  simp [clamp0, min_eq_left hxK, max_eq_right hx0]

theorem abs_clamp0_sub_clamp0_le (K x y : ℝ) : |clamp0 K x - clamp0 K y| ≤ |x - y| := by
  rw [clamp0_def, clamp0_def, max_comm 0 _, max_comm 0 _]
  exact (abs_max_sub_max_le_abs (min x K) (min y K) 0).trans <|
    (abs_min_sub_min_le_max x K y K).trans_eq (by rw [sub_self, abs_zero,
      max_eq_left (abs_nonneg _)])

/-- Lipschitz spatial cutoff `α ↦ max 0 (min 1 (K + 1 - |α|))` equal to `1` on `[-K, K]`
and `0` outside `(-K - 1, K + 1)`. -/
def spatialCutoff (K α : ℝ) : ℝ := max 0 (min 1 (K + 1 - |α|))

theorem spatialCutoff_def (K α : ℝ) :
    spatialCutoff K α = max 0 (min 1 (K + 1 - |α|)) := by rfl

@[simp] theorem spatialCutoff_nonneg (K α : ℝ) : 0 ≤ spatialCutoff K α := le_max_left 0 _

@[simp] theorem spatialCutoff_le_one (K α : ℝ) : spatialCutoff K α ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

theorem spatialCutoff_eq_one {K α : ℝ} (hα : |α| ≤ K) : spatialCutoff K α = 1 := by
  simp [spatialCutoff, min_eq_left (by linarith : 1 ≤ K + 1 - |α|)]

theorem spatialCutoff_eq_zero {K α : ℝ} (hα : K + 1 ≤ |α|) : spatialCutoff K α = 0 := by
  simp [spatialCutoff, min_eq_right (by linarith : K + 1 - |α| ≤ 1),
    max_eq_left (by linarith : K + 1 - |α| ≤ 0)]

theorem abs_spatialCutoff_sub_spatialCutoff_le (K α β : ℝ) :
    |spatialCutoff K α - spatialCutoff K β| ≤ |α - β| := by
  rw [spatialCutoff_def, spatialCutoff_def, max_comm 0 _, max_comm 0 _]
  refine (abs_max_sub_max_le_abs _ _ 0).trans <|
    (abs_min_sub_min_le_max 1 (K + 1 - |α|) 1 (K + 1 - |β|)).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
    show K + 1 - |α| - (K + 1 - |β|) = |β| - |α| by ring]
  exact (abs_abs_sub_abs_le β α).trans_eq (abs_sub_comm β α)

theorem continuous_spatialCutoff (K : ℝ) : Continuous (spatialCutoff K) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
    simpa [Real.dist_eq] using abs_spatialCutoff_sub_spatialCutoff_le K a b).continuous

/-- Total-mass clamping operator `μ ↦ min(1, K / μ(ℝ)) • μ` on `𝓜(ℝ^1)`. -/
def massClamp (K : ℝ) (μ : Measure (Euc 1)) : Measure (Euc 1) :=
  ENNReal.ofReal (min 1 (K / μ.real univ)) • μ

theorem massClamp_def (K : ℝ) (μ : Measure (Euc 1)) :
    massClamp K μ = ENNReal.ofReal (min 1 (K / μ.real univ)) • μ := by rfl

theorem isCompactFiniteMeasure_massClamp {K : ℝ} {μ : Measure (Euc 1)}
    (hμ : IsCompactFiniteMeasure μ) : IsCompactFiniteMeasure (massClamp K μ) :=
  isCompactFiniteMeasure_smul hμ ENNReal.ofReal_ne_top

theorem massClamp_eq_self {K : ℝ} {μ : Measure (Euc 1)} [IsFiniteMeasure μ]
    (hK : μ.real univ ≤ K) : massClamp K μ = μ := by
  rcases measureReal_nonneg.eq_or_lt with h0 | hpos
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp
      ((ENNReal.toReal_eq_zero_iff (μ univ)).mp h0.symm |>.resolve_right (measure_ne_top μ univ))
    subst hμ0; simp [massClamp_def]
  · rw [massClamp_def, min_eq_left ((one_le_div hpos).mpr hK), ENNReal.ofReal_one, one_smul]

theorem massClamp_real_univ_le {K : ℝ} (hK : 0 ≤ K) (μ : Measure (Euc 1)) :
    (massClamp K μ).real univ ≤ K := by
  rw [massClamp_def, Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (le_min zero_le_one (div_nonneg hK measureReal_nonneg)), ← Measure.real]
  rcases measureReal_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero, min_eq_right zero_le_one, mul_zero]; exact hK
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le).trans_eq
      (div_mul_cancel₀ K hpos.ne')

theorem massClamp_support_subset (K : ℝ) (μ : Measure (Euc 1)) :
    (massClamp K μ).support ⊆ μ.support := by
  rw [massClamp_def]
  by_cases hc : ENNReal.ofReal (min 1 (K / μ.real univ)) = 0
  · simp [hc]
  · rw [Measure.support_smul_measure _ _ hc]

private theorem isFiniteMeasure_ofReal_smul_vr {X : Type*} [MeasurableSpace X] (c : ℝ)
    (μ : Measure X) [IsFiniteMeasure μ] : IsFiniteMeasure (ENNReal.ofReal c • μ) :=
  ⟨by rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)⟩

/-- Global 2-Lipschitzness of `massClamp K` with respect to `W^g` for `K ≥ 0`. -/
theorem gWassDist_massClamp_le {K : ℝ} (hK : 0 ≤ K) (μ ν : Measure (Euc 1))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    gWassDist (massClamp K μ) (massClamp K ν) ≤ 2 * gWassDist μ ν := by
  suffices h : ∀ ρ σ : Measure (Euc 1), [IsFiniteMeasure ρ] → [IsFiniteMeasure σ] →
      ρ.real univ ≤ σ.real univ →
      gWassDist (massClamp K ρ) (massClamp K σ) ≤ 2 * gWassDist ρ σ by
    rcases le_total (μ.real univ) (ν.real univ) with hμν | hνμ
    · exact h μ ν hμν
    · rw [gWassDist_comm continuous_edist.measurable,
        gWassDist_comm continuous_edist.measurable μ ν]
      exact h ν μ hνμ
  intro ρ σ _ _ hρσ
  rcases le_or_gt (σ.real univ) K with hσK | hKσ
  · rw [massClamp_eq_self (hρσ.trans hσK), massClamp_eq_self hσK]
    linarith [gWassDist_nonneg ρ σ]
  · have hσ_pos : 0 < σ.real univ := lt_of_le_of_lt hK hKσ
    have hc₂_nn : 0 ≤ K / σ.real univ := div_nonneg hK hσ_pos.le
    have hc₂_lt : K / σ.real univ < 1 := (div_lt_one hσ_pos).mpr hKσ
    have hmass := abs_measureReal_sub_le_gWassDist ρ σ
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hρσ)] at hmass
    have := isFiniteMeasure_ofReal_smul_vr (K / σ.real univ) σ
    rcases le_or_gt (ρ.real univ) K with hρK | hKρ
    · rw [massClamp_eq_self hρK, massClamp_def, min_eq_right hc₂_lt.le]
      have htri := gWassDist_triangle continuous_edist.measurable ρ σ
        (ENNReal.ofReal (K / σ.real univ) • σ)
      have hsm := gWassDist_smul_ofReal_self_le zero_le_one hc₂_nn σ
      rw [ENNReal.ofReal_one, one_smul, abs_of_nonneg (sub_nonneg.mpr hc₂_lt.le),
        sub_mul, one_mul, div_mul_cancel₀ K hσ_pos.ne'] at hsm
      linarith
    · have hρ_pos : 0 < ρ.real univ := lt_of_le_of_lt hK hKρ
      have hc₁_nn : 0 ≤ K / ρ.real univ := div_nonneg hK hρ_pos.le
      have hc₁_le : K / ρ.real univ ≤ 1 := (div_le_one hρ_pos).mpr hKρ.le
      rw [massClamp_def, massClamp_def, min_eq_right hc₁_le, min_eq_right hc₂_lt.le]
      have := isFiniteMeasure_ofReal_smul_vr (K / ρ.real univ) ρ
      have := isFiniteMeasure_ofReal_smul_vr (K / ρ.real univ) σ
      have htri := gWassDist_triangle continuous_edist.measurable
        (ENNReal.ofReal (K / ρ.real univ) • ρ) (ENNReal.ofReal (K / ρ.real univ) • σ)
        (ENNReal.ofReal (K / σ.real univ) • σ)
      rw [gWassDist_smul_ofReal hc₁_nn ρ σ] at htri
      have h1 := mul_le_of_le_one_left (gWassDist_nonneg ρ σ) hc₁_le
      have h2 := gWassDist_smul_ofReal_self_le hc₁_nn hc₂_nn σ
      have halg : |K / ρ.real univ - K / σ.real univ| * σ.real univ =
          (K / ρ.real univ) * (σ.real univ - ρ.real univ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left hK hρ_pos hρσ))]; field_simp
      rw [halg] at h2
      have h3 := (mul_le_of_le_one_left (sub_nonneg.mpr hρσ) hc₁_le).trans hmass
      linarith

private theorem withDensity_min_sub_le {M L : ℝ} (hL : 0 ≤ L) {f : Euc 1 → ℝ}
    (hf_bdd : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hf_meas : Measurable f)
    {π : Measure (Euc 1 × Euc 1)} {ρ : Measure (Euc 1)} [IsFiniteMeasure ρ]
    {proj : Euc 1 × Euc 1 → Euc 1} (hproj : Measurable proj) (hmap : π.map proj ≤ ρ)
    (hmin : ∀ q, min (f q.1) (f q.2) ≤ f (proj q))
    (hlip : ∀ q, f (proj q) - min (f q.1) (f q.2) ≤ L * ‖q.1 - q.2‖)
    {T : Measure (Euc 1 × Euc 1)}
    (hT_eq : T = π.withDensity (fun q ↦ ENNReal.ofReal (min (f q.1) (f q.2))))
    [IsFiniteMeasure T] :
    (ρ.withDensity (fun y ↦ ENNReal.ofReal (f y))) univ - T univ ≤
      ENNReal.ofReal M * (ρ univ - π univ) + ENNReal.ofReal L * ∫⁻ q, edist q.1 q.2 ∂π := by
  have : IsFiniteMeasure (π.map proj) := ⟨(hmap univ).trans_lt (measure_lt_top ρ univ)⟩
  have hφ : Measurable fun y ↦ ENNReal.ofReal (f y) :=
    ENNReal.continuous_ofReal.measurable.comp hf_meas
  have hg : Measurable fun q : Euc 1 × Euc 1 ↦ ENNReal.ofReal (min (f q.1) (f q.2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((hf_meas.comp measurable_fst).min (hf_meas.comp measurable_snd))
  have hρ_eq : (ρ.withDensity fun y ↦ ENNReal.ofReal (f y)) univ =
      ∫⁻ y, ENNReal.ofReal (f y) ∂(ρ - π.map proj) + ∫⁻ q, ENNReal.ofReal (f (proj q)) ∂π := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    conv_lhs => rw [← Measure.sub_add_cancel_of_le hmap]
    rw [lintegral_add_measure, lintegral_map hφ hproj]
  have hsplit : ∫⁻ q, ENNReal.ofReal (f (proj q)) ∂π =
      T univ + ∫⁻ q, ENNReal.ofReal (f (proj q) - min (f q.1) (f q.2)) ∂π := by
    rw [hT_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_add_left hg]
    exact lintegral_congr fun q ↦ by
      rw [← ENNReal.ofReal_add (le_min (hf_bdd q.1).1 (hf_bdd q.2).1)
        (sub_nonneg.mpr (hmin q)), add_sub_cancel]
  have hsub_eq : (ρ.withDensity fun y ↦ ENNReal.ofReal (f y)) univ - T univ =
      ∫⁻ y, ENNReal.ofReal (f y) ∂(ρ - π.map proj) +
        ∫⁻ q, ENNReal.ofReal (f (proj q) - min (f q.1) (f q.2)) ∂π := by
    rw [hρ_eq, hsplit, add_comm (T univ), ← add_assoc]
    exact ENNReal.add_sub_cancel_right (measure_ne_top T univ)
  rw [hsub_eq]; refine add_le_add ?_ ?_
  · refine (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hf_bdd y).2).trans ?_
    rw [lintegral_const, Measure.sub_apply MeasurableSet.univ hmap,
      Measure.map_apply hproj MeasurableSet.univ, preimage_univ]
  · refine (lintegral_mono fun q ↦ ?_).trans_eq
      (lintegral_const_mul _ continuous_edist.measurable)
    exact (ENNReal.ofReal_le_ofReal (hlip q)).trans_eq
      (by rw [ENNReal.ofReal_mul hL, ← dist_eq_norm, edist_dist])

/-- Generalized Wasserstein Lipschitz bound for `withDensity` with bounded Lipschitz weights. -/
theorem gWassDist_withDensity_le (M L : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L) {f : Euc 1 → ℝ}
    (hf_bdd : ∀ x, 0 ≤ f x ∧ f x ≤ M) (hf_lip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    (μ ν : Measure (Euc 1)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    gWassDist (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
        (ν.withDensity (fun y ↦ ENNReal.ofReal (f y))) ≤
      (M + 2 * L) * gWassDist μ ν := by
  have hf_meas : Measurable f := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact hf_lip x y).continuous.measurable
  have hφ : Measurable fun y ↦ ENNReal.ofReal (f y) :=
    ENNReal.continuous_ofReal.measurable.comp hf_meas
  let μf := μ.withDensity (fun y ↦ ENNReal.ofReal (f y))
  let νf := ν.withDensity (fun y ↦ ENNReal.ofReal (f y))
  have hfin_wd : ∀ ρ : Measure (Euc 1), [IsFiniteMeasure ρ] →
      IsFiniteMeasure (ρ.withDensity (fun y ↦ ENNReal.ofReal (f y))) := fun ρ _ ↦ ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hf_bdd y).2).trans_lt
      (by rw [lintegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ univ))⟩
  have := hfin_wd μ; have := hfin_wd ν
  obtain ⟨π, hπ, hπ_eq⟩ := exists_isSubCoupling_eq_genWassersteinEDist (1 : ℝ≥0∞)
    ENNReal.one_ne_top one_ne_zero ENNReal.one_ne_top μ ν
  have : IsFiniteMeasure π :=
    ⟨(Measure.fst_univ.symm.trans_le (hπ.fst_le univ)).trans_lt (measure_lt_top μ univ)⟩
  have hg_meas : Measurable fun q : Euc 1 × Euc 1 ↦ ENNReal.ofReal (min (f q.1) (f q.2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((hf_meas.comp measurable_fst).min (hf_meas.comp measurable_snd))
  let T : Measure (Euc 1 × Euc 1) := π.withDensity (fun q ↦ ENNReal.ofReal (min (f q.1) (f q.2)))
  have hT_sub : IsSubCoupling T μf νf := by
    refine ⟨Measure.le_iff.mpr fun s hs ↦ ?_, Measure.le_iff.mpr fun s hs ↦ ?_⟩
    · rw [Measure.fst_apply hs, withDensity_apply _ (hs.preimage measurable_fst),
        withDensity_apply _ hs]
      refine (setLIntegral_mono' (hs.preimage measurable_fst) fun q _ ↦
        ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
      rw [← setLIntegral_map hs hφ measurable_fst, ← Measure.fst]
      exact lintegral_mono' (Measure.restrict_mono Subset.rfl hπ.fst_le) le_rfl
    · rw [Measure.snd_apply hs, withDensity_apply _ (hs.preimage measurable_snd),
        withDensity_apply _ hs]
      refine (setLIntegral_mono' (hs.preimage measurable_snd) fun q _ ↦
        ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_
      rw [← setLIntegral_map hs hφ measurable_snd, ← Measure.snd]
      exact lintegral_mono' (Measure.restrict_mono Subset.rfl hπ.snd_le) le_rfl
  have : IsFiniteMeasure T :=
    ⟨(Measure.fst_univ.symm.trans_le (hT_sub.fst_le univ)).trans_lt (measure_lt_top μf univ)⟩
  have h1 := withDensity_min_sub_le hL hf_bdd hf_meas measurable_fst hπ.fst_le
    (fun _ ↦ min_le_left _ _)
    (fun q ↦ by
      rcases le_total (f q.1) (f q.2) with h | h
      · rw [min_eq_left h, sub_self]; positivity
      · rw [min_eq_right h]; exact (le_abs_self _).trans (hf_lip q.1 q.2)) rfl
  have h2 := withDensity_min_sub_le hL hf_bdd hf_meas measurable_snd hπ.snd_le
    (fun _ ↦ min_le_right _ _)
    (fun q ↦ by
      rcases le_total (f q.1) (f q.2) with h | h
      · rw [min_eq_left h]
        exact (le_abs_self _).trans ((hf_lip q.2 q.1).trans_eq (by rw [norm_sub_rev]))
      · rw [min_eq_right h, sub_self]; positivity) rfl
  have h3 : ∫⁻ q, edist q.1 q.2 ∂T ≤ ENNReal.ofReal M * ∫⁻ q, edist q.1 q.2 ∂π := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hg_meas continuous_edist.measurable]
    exact (lintegral_mono fun q ↦ mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (hf_bdd q.1).2)) zero_le).trans_eq
      (lintegral_const_mul _ continuous_edist.measurable)
  have hgw := genWassersteinEDist_le_of_isSubCoupling (a := 1) (b := 1) (p := 1) hT_sub
  rw [one_mul, one_mul,
    eLpNorm_one_eq_lintegral_eNorm continuous_edist.measurable.aestronglyMeasurable] at hgw hπ_eq
  simp only [eNorm_eq_self] at hgw hπ_eq
  have hML : ENNReal.ofReal M + (ENNReal.ofReal L + ENNReal.ofReal L) =
      ENNReal.ofReal (M + 2 * L) := by
    rw [← ENNReal.ofReal_add hL hL, ← two_mul, ← ENNReal.ofReal_add hM (by positivity)]
  have hle_edist : genWassersteinEDist 1 1 1 μf νf ≤
      ENNReal.ofReal (M + 2 * L) * genWassersteinEDist 1 1 1 μ ν := by
    calc genWassersteinEDist 1 1 1 μf νf
        ≤ (μf univ - T univ) + (νf univ - T univ) + ∫⁻ q, edist q.1 q.2 ∂T := hgw
      _ ≤ (ENNReal.ofReal M * (μ univ - π univ) + ENNReal.ofReal L * ∫⁻ q, edist q.1 q.2 ∂π) +
            (ENNReal.ofReal M * (ν univ - π univ) + ENNReal.ofReal L * ∫⁻ q, edist q.1 q.2 ∂π) +
            ENNReal.ofReal M * ∫⁻ q, edist q.1 q.2 ∂π := add_le_add (add_le_add h1 h2) h3
      _ = ENNReal.ofReal M * ((μ univ - π univ) + (ν univ - π univ)) +
            ENNReal.ofReal (M + 2 * L) * ∫⁻ q, edist q.1 q.2 ∂π := by rw [← hML]; ring
      _ ≤ ENNReal.ofReal (M + 2 * L) * ((μ univ - π univ) + (ν univ - π univ)) +
            ENNReal.ofReal (M + 2 * L) * ∫⁻ q, edist q.1 q.2 ∂π :=
          add_le_add (mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal (by linarith)) zero_le) le_rfl
      _ = ENNReal.ofReal (M + 2 * L) * genWassersteinEDist 1 1 1 μ ν := by rw [← hπ_eq]; ring
  rw [gWassDist_def, genWassersteinDist_def, gWassDist_def, genWassersteinDist_def]
  simp only [ENNReal.coe_one]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (genWassersteinEDist_ne_top ENNReal.one_ne_top 1 1 μ ν)) hle_edist).trans_eq <| by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Perturbation bound in `W^g` when varying the density of a fixed finite measure. -/
theorem gWassDist_withDensity_sub_le {C : ℝ} {f₁ f₂ : Euc 1 → ℝ}
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hdiff : ∀ x, |f₁ x - f₂ x| ≤ C) (μ : Measure (Euc 1)) [IsFiniteMeasure μ] :
    gWassDist (μ.withDensity (fun y ↦ ENNReal.ofReal (f₁ y)))
        (μ.withDensity (fun y ↦ ENNReal.ofReal (f₂ y))) ≤ C * μ.real univ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hdiff 0)
  let μ₁ := μ.withDensity (fun y ↦ ENNReal.ofReal (f₁ y))
  let μ₂ := μ.withDensity (fun y ↦ ENNReal.ofReal (f₂ y))
  by_cases hfin : IsFiniteMeasure μ₁
  · have : IsFiniteMeasure μ₂ := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hle : ∫⁻ y, ENNReal.ofReal (f₂ y) ∂μ ≤
          ∫⁻ y, (ENNReal.ofReal (f₁ y) + ENNReal.ofReal C) ∂μ :=
        lintegral_mono fun y ↦
          (ENNReal.ofReal_le_ofReal (by linarith [neg_le_of_abs_le (hdiff y)])).trans_eq
            (ENNReal.ofReal_add (hf₁_nn y) hC)
      have hμ₁ : ∫⁻ y, ENNReal.ofReal (f₁ y) ∂μ = μ₁ univ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [lintegral_add_right _ measurable_const, lintegral_const, hμ₁] at hle
      exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨measure_lt_top μ₁ univ,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)⟩)⟩
    let g : Euc 1 → ℝ := fun y ↦ min (f₁ y) (f₂ y)
    have hφg : Measurable fun y ↦ ENNReal.ofReal (g y) :=
      ENNReal.continuous_ofReal.measurable.comp (hf₁_meas.min hf₂_meas)
    let σ := μ.withDensity (fun y ↦ ENNReal.ofReal (g y))
    have hσ_le1 : σ ≤ μ₁ :=
      withDensity_mono (.of_forall fun y ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
    have hσ_le2 : σ ≤ μ₂ :=
      withDensity_mono (.of_forall fun y ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _))
    have : IsFiniteMeasure σ := isFiniteMeasure_of_le μ₁ hσ_le1
    have hc := Measure.isCoupling_diagonalCoupling σ
    have hT_sub : IsSubCoupling σ.diagonalCoupling μ₁ μ₂ :=
      ⟨hc.fst_eq.le.trans hσ_le1, hc.snd_eq.le.trans hσ_le2⟩
    have hT_cost : ∫⁻ p, edist p.1 p.2 ∂σ.diagonalCoupling = 0 := by
      rw [← (Measure.measurePreserving_diagonal σ).map_eq,
        lintegral_map continuous_edist.measurable (measurable_id'.prodMk measurable_id')]; simp
    have hsub_eq : ∀ (f : Euc 1 → ℝ), (∀ y, g y ≤ f y) →
        (μ.withDensity (fun y ↦ ENNReal.ofReal (f y))) univ - σ univ =
          ∫⁻ y, ENNReal.ofReal (f y - g y) ∂μ := fun f hgf ↦ by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hadd : ∫⁻ y, ENNReal.ofReal (f y) ∂μ = σ univ + ∫⁻ y, ENNReal.ofReal (f y - g y) ∂μ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← lintegral_add_left hφg]
        exact lintegral_congr fun y ↦ by
          rw [← ENNReal.ofReal_add (le_min (hf₁_nn y) (hf₂_nn y)) (sub_nonneg.mpr (hgf y)),
            add_sub_cancel]
      rw [hadd]; exact ENNReal.add_sub_cancel_left (measure_ne_top σ univ)
    have hgw := genWassersteinEDist_le_of_isSubCoupling (a := 1) (b := 1) (p := 1) hT_sub
    rw [one_mul, one_mul,
      eLpNorm_one_eq_lintegral_eNorm continuous_edist.measurable.aestronglyMeasurable] at hgw
    simp only [eNorm_eq_self] at hgw
    have hφsub : Measurable fun y ↦ ENNReal.ofReal (f₁ y - g y) :=
      ENNReal.continuous_ofReal.measurable.comp (hf₁_meas.sub (hf₁_meas.min hf₂_meas))
    have hdiag_u : σ.diagonalCoupling univ = σ univ := by rw [← Measure.fst_univ, hc.fst_eq]
    rw [hT_cost, add_zero, hdiag_u, hsub_eq f₁ (fun y ↦ min_le_left _ _),
      hsub_eq f₂ (fun y ↦ min_le_right _ _), ← lintegral_add_left hφsub] at hgw
    have hbound : ∫⁻ y, (ENNReal.ofReal (f₁ y - g y) + ENNReal.ofReal (f₂ y - g y)) ∂μ ≤
        ENNReal.ofReal C * μ univ := by
      refine (lintegral_mono fun y ↦ ?_).trans (by rw [lintegral_const])
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (min_le_left _ _))
        (sub_nonneg.mpr (min_le_right _ _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total (f₁ y) (f₂ y) with h12 | h21
      · rw [min_eq_left h12, sub_self, zero_add]
        exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (hdiff y))
      · rw [min_eq_right h21, sub_self, add_zero]
        exact (le_abs_self _).trans (hdiff y)
    rw [gWassDist_def, genWassersteinDist_def]; simp only [ENNReal.coe_one]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ))
      (hgw.trans hbound)).trans_eq <| by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, Measure.real]
  · have htop : genWassersteinEDist 1 1 1 μ₁ μ₂ = ∞ := by
      rw [genWassersteinEDist_def]
      refine iInf_eq_top.mpr fun _ ↦ iInf_eq_top.mpr fun _ ↦
        iInf_eq_top.mpr fun _ ↦ iInf_eq_top.mpr fun _ ↦ iInf_eq_top.mpr fun _ ↦ ?_
      simp [etvDist_of_not_isFiniteMeasure_left hfin]
    rw [gWassDist_def, genWassersteinDist_def]; simp only [ENNReal.coe_one]
    rw [htop, ENNReal.toReal_top]; exact mul_nonneg hC measureReal_nonneg

/-! ### 2. Rescaled Cutoff ODE-MDE System and `ODEMDEAssumptions` -/

/-- State constructor `(S, R, z) ↦ WithLp.toLp 2 ![S, R, z]` in `ℝ^3`. -/
def mkState3 (S R z : ℝ) : Euc 3 := WithLp.toLp 2 ![S, R, z]

theorem mkState3_def (S R z : ℝ) : mkState3 S R z = WithLp.toLp 2 ![S, R, z] := by rfl

@[simp] theorem mkState3_0 (S R z : ℝ) : mkState3 S R z 0 = S := by rfl
@[simp] theorem mkState3_1 (S R z : ℝ) : mkState3 S R z 1 = R := by rfl
@[simp] theorem mkState3_2 (S R z : ℝ) : mkState3 S R z 2 = z := by rfl

theorem mkState3_eta (x : Euc 3) : mkState3 (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

private theorem norm_euc3_le (x : Euc 3) : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs]
  have ha := abs_nonneg (x 0); have hb := abs_nonneg (x 1); have hc := abs_nonneg (x 2)
  calc Real.sqrt (|x 0| ^ 2 + |x 1| ^ 2 + |x 2| ^ 2)
      ≤ Real.sqrt ((|x 0| + |x 1| + |x 2|) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = |x 0| + |x 1| + |x 2| := Real.sqrt_sq (by linarith)

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ Ma La Mb Lb d : ℝ}
    (ha₁ : |a₁| ≤ Ma) (had : |a₁ - a₂| ≤ La * d) (hb₂ : |b₂| ≤ Mb) (hbd : |b₁ - b₂| ≤ Lb * d) :
    |a₁ * b₁ - a₂ * b₂| ≤ (La * Mb + Ma * Lb) * d := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₂ + a₁ * (b₁ - b₂) by ring]
  have t1 : |(a₁ - a₂) * b₂| ≤ (La * d) * Mb := by
    rw [abs_mul]; exact mul_le_mul had hb₂ (abs_nonneg _) ((abs_nonneg _).trans had)
  have t2 : |a₁ * (b₁ - b₂)| ≤ Ma * (Lb * d) := by
    rw [abs_mul]; exact mul_le_mul ha₁ hbd (abs_nonneg _) ((abs_nonneg _).trans ha₁)
  linarith [abs_add_le ((a₁ - a₂) * b₂) (a₁ * (b₁ - b₂))]

/-- Rescaled cutoff ODE vector field `g_K(x, J)` for `(S, R, z)` on `ℝ^3 × 𝓜(ℝ^1)`. -/
def viralRescaledG (Npop : ℝ) (β ν : ℝ → ℝ) (Mν K : ℝ) (x : Euc 3) (J : Measure (Euc 1)) :
    Euc 3 :=
  mkState3
    (-(clamp0 K (x 0) / Npop) * clamp0 1 (x 2) * ∫ y, β (euc1ToReal y) ∂(massClamp K J))
    (clamp0 1 (x 2) * ∫ y, ν (euc1ToReal y) ∂(massClamp K J))
    (-Mν * clamp0 1 (x 2))

theorem viralRescaledG_def (Npop : ℝ) (β ν : ℝ → ℝ) (Mν K : ℝ) (x : Euc 3)
    (J : Measure (Euc 1)) :
    viralRescaledG Npop β ν Mν K x J =
      mkState3
        (-(clamp0 K (x 0) / Npop) * clamp0 1 (x 2) * ∫ y, β (euc1ToReal y) ∂(massClamp K J))
        (clamp0 1 (x 2) * ∫ y, ν (euc1ToReal y) ∂(massClamp K J))
        (-Mν * clamp0 1 (x 2)) := by rfl

/-- Rescaled cutoff positive measure source `s_K[J, x]` on `ℝ^1`. -/
def viralRescaledS (Npop : ℝ) (β ν : ℝ → ℝ) (Mν K : ℝ) (J : Measure (Euc 1)) (x : Euc 3) :
    Measure (Euc 1) :=
  (massClamp K J).withDensity (fun y ↦ ENNReal.ofReal
    (spatialCutoff K (euc1ToReal y) *
      ((clamp0 K (x 0) / Npop) * β (euc1ToReal y) + (Mν - ν (euc1ToReal y)))))

theorem viralRescaledS_def (Npop : ℝ) (β ν : ℝ → ℝ) (Mν K : ℝ) (J : Measure (Euc 1))
    (x : Euc 3) :
    viralRescaledS Npop β ν Mν K J x =
      (massClamp K J).withDensity (fun y ↦ ENNReal.ofReal
        (spatialCutoff K (euc1ToReal y) *
          ((clamp0 K (x 0) / Npop) * β (euc1ToReal y) + (Mν - ν (euc1ToReal y))))) := by rfl

/-- Explicit support and total-mass bound `Rbar` for `viralRescaledS`. -/
def viralRescaledRbar (Npop Mβ Mν K : ℝ) : ℝ :=
  max (K + 2) (K * ((K / Npop) * Mβ + Mν)) + 1

theorem viralRescaledRbar_def (Npop Mβ Mν K : ℝ) :
    viralRescaledRbar Npop Mβ Mν K = max (K + 2) (K * ((K / Npop) * Mβ + Mν)) + 1 := by rfl

theorem viralRescaledRbar_pos {Npop Mβ Mν K : ℝ} (hK : 0 < K) :
    0 < viralRescaledRbar Npop Mβ Mν K := by
  rw [viralRescaledRbar_def]; linarith [le_max_left (K + 2) (K * ((K / Npop) * Mβ + Mν))]

theorem abs_integral_rate_le {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_bdd : ∀ α, |g α| ≤ M) (μ : Measure (Euc 1)) [IsFiniteMeasure μ] :
    |∫ y, g (euc1ToReal y) ∂μ| ≤ M * μ.real univ := by
  calc |∫ y, g (euc1ToReal y) ∂μ|
      ≤ ∫ y, ‖g (euc1ToReal y)‖ ∂μ := (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ _, M ∂μ := by
        by_cases hint : Integrable (fun y ↦ ‖g (euc1ToReal y)‖) μ
        · exact integral_mono_ae hint (integrable_const M)
            (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hg_bdd (euc1ToReal y))
        · rw [integral_undef hint, integral_const, smul_eq_mul]
          exact mul_nonneg ENNReal.toReal_nonneg hM
    _ = M * μ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]

theorem viralRate_bdd {Npop Mβ Mν K : ℝ} {β ν : ℝ → ℝ}
    (hN : 0 < Npop) (hK : 0 ≤ K) (hβ_nn : ∀ α, 0 ≤ β α) (hβ_bdd : ∀ α, β α ≤ Mβ)
    (hν_nn : ∀ α, 0 ≤ ν α) (hν_bdd : ∀ α, ν α ≤ Mν) (s α : ℝ) :
    0 ≤ (clamp0 K s / Npop) * β α + (Mν - ν α) ∧
    (clamp0 K s / Npop) * β α + (Mν - ν α) ≤ (K / Npop) * Mβ + Mν := by
  refine ⟨add_nonneg (mul_nonneg (div_nonneg (clamp0_nonneg _ _) hN.le) (hβ_nn α))
    (sub_nonneg.mpr (hν_bdd α)), ?_⟩
  have hm := mul_le_mul (div_le_div_of_nonneg_right (clamp0_le hK s) hN.le)
    (hβ_bdd α) (hβ_nn α) (div_nonneg hK hN.le)
  linarith [hν_nn α]

/-- Spatially cut-off positive source density for the rescaled viral ODE-MDE system. -/
def viralCutoffRate (Npop Mν K : ℝ) (β ν : ℝ → ℝ) (s α : ℝ) : ℝ :=
  spatialCutoff K α * ((clamp0 K s / Npop) * β α + (Mν - ν α))

theorem viralCutoffRate_def (Npop Mν K : ℝ) (β ν : ℝ → ℝ) (s α : ℝ) :
    viralCutoffRate Npop Mν K β ν s α =
      spatialCutoff K α * ((clamp0 K s / Npop) * β α + (Mν - ν α)) := by rfl

private lemma viralCutoffRate_props {Npop Mβ Lβ Mν Lν K : ℝ} {β ν : ℝ → ℝ}
    (hN : 0 < Npop) (hK : 0 ≤ K) (hβ_cont : Continuous β) (hν_cont : Continuous ν)
    (hβ_nn : ∀ α, 0 ≤ β α) (hβ_bdd : ∀ α, β α ≤ Mβ)
    (hβ_lip : ∀ α₁ α₂, |β α₁ - β α₂| ≤ Lβ * |α₁ - α₂|)
    (hν_nn : ∀ α, 0 ≤ ν α) (hν_bdd : ∀ α, ν α ≤ Mν)
    (hν_lip : ∀ α₁ α₂, |ν α₁ - ν α₂| ≤ Lν * |α₁ - α₂|) :
    (∀ s : ℝ, Continuous (fun u ↦ viralCutoffRate Npop Mν K β ν s (euc1ToReal u))) ∧
    (∀ s α : ℝ, 0 ≤ viralCutoffRate Npop Mν K β ν s α ∧
      viralCutoffRate Npop Mν K β ν s α ≤ (K / Npop) * Mβ + Mν) ∧
    (∀ s₁ s₂ α : ℝ,
      |viralCutoffRate Npop Mν K β ν s₁ α - viralCutoffRate Npop Mν K β ν s₂ α| ≤
        (Mβ / Npop) * |s₁ - s₂|) ∧
    (∀ (s : ℝ) (u v : Euc 1),
      |viralCutoffRate Npop Mν K β ν s (euc1ToReal u) -
        viralCutoffRate Npop Mν K β ν s (euc1ToReal v)| ≤
        (((K / Npop) * Mβ + Mν) + (K / Npop) * Lβ + Lν) * ‖u - v‖) := by
  have hMβ : 0 ≤ Mβ := (hβ_nn 0).trans (hβ_bdd 0)
  refine ⟨fun s ↦ ((continuous_spatialCutoff K).comp euc1ToReal.continuous).mul
      ((continuous_const.mul (hβ_cont.comp euc1ToReal.continuous)).add
        (continuous_const.sub (hν_cont.comp euc1ToReal.continuous))),
    fun s α ↦ ?_, fun s₁ s₂ α ↦ ?_, fun s u v ↦ ?_⟩
  · have hb := viralRate_bdd hN hK hβ_nn hβ_bdd hν_nn hν_bdd s α
    exact ⟨mul_nonneg (spatialCutoff_nonneg _ _) hb.1,
      (mul_le_of_le_one_left hb.1 (spatialCutoff_le_one _ _)).trans hb.2⟩
  · rw [show viralCutoffRate Npop Mν K β ν s₁ α - viralCutoffRate Npop Mν K β ν s₂ α =
        spatialCutoff K α * (((clamp0 K s₁ - clamp0 K s₂) / Npop) * β α) by
          dsimp [viralCutoffRate]; ring,
      abs_mul, abs_mul, abs_of_nonneg (spatialCutoff_nonneg _ _),
      abs_of_nonneg (hβ_nn α), abs_div, abs_of_pos hN]
    calc spatialCutoff K α * (|clamp0 K s₁ - clamp0 K s₂| / Npop * β α)
        ≤ 1 * ((|s₁ - s₂| / Npop) * Mβ) := mul_le_mul (spatialCutoff_le_one _ _)
          (mul_le_mul (div_le_div_of_nonneg_right (abs_clamp0_sub_clamp0_le K s₁ s₂) hN.le)
            (hβ_bdd α) (hβ_nn α) (by positivity))
          (mul_nonneg (div_nonneg (abs_nonneg _) hN.le) (hβ_nn α)) zero_le_one
      _ = (Mβ / Npop) * |s₁ - s₂| := by ring
  · let gu : ℝ → ℝ := fun α ↦ (clamp0 K s / Npop) * β α + (Mν - ν α)
    have hgu_bd : |gu (euc1ToReal v)| ≤ (K / Npop) * Mβ + Mν := by
      have hb := viralRate_bdd hN hK hβ_nn hβ_bdd hν_nn hν_bdd s (euc1ToReal v)
      dsimp only [gu]; rw [abs_of_nonneg hb.1]; exact hb.2
    have hgu_lip : |gu (euc1ToReal u) - gu (euc1ToReal v)| ≤
        ((K / Npop) * Lβ + Lν) * ‖u - v‖ := by
      have heuc : |euc1ToReal u - euc1ToReal v| = ‖u - v‖ := by
        rw [← Real.norm_eq_abs, ← map_sub, euc1ToReal.norm_map]
      rw [← heuc, show gu (euc1ToReal u) - gu (euc1ToReal v) =
          (clamp0 K s / Npop) * (β (euc1ToReal u) - β (euc1ToReal v)) +
            (ν (euc1ToReal v) - ν (euc1ToReal u)) by dsimp [gu]; ring]
      have ha : |(clamp0 K s / Npop) * (β (euc1ToReal u) - β (euc1ToReal v))| ≤
          (K / Npop) * Lβ * |euc1ToReal u - euc1ToReal v| := by
        rw [abs_mul, abs_of_nonneg (div_nonneg (clamp0_nonneg _ _) hN.le)]
        exact (mul_le_mul (div_le_div_of_nonneg_right (clamp0_le hK _) hN.le)
          (hβ_lip _ _) (abs_nonneg _) (div_nonneg hK hN.le)).trans_eq (by ring)
      have hb : |ν (euc1ToReal v) - ν (euc1ToReal u)| ≤ Lν * |euc1ToReal u - euc1ToReal v| := by
        rw [abs_sub_comm]; exact hν_lip _ _
      linarith [abs_add_le ((clamp0 K s / Npop) * (β (euc1ToReal u) - β (euc1ToReal v)))
        (ν (euc1ToReal v) - ν (euc1ToReal u))]
    have hsc_bd : |spatialCutoff K (euc1ToReal u)| ≤ 1 := by
      rw [abs_of_nonneg (spatialCutoff_nonneg _ _)]; exact spatialCutoff_le_one _ _
    have hsc_lip : |spatialCutoff K (euc1ToReal u) - spatialCutoff K (euc1ToReal v)| ≤
        1 * ‖u - v‖ := by
      rw [one_mul, ← euc1ToReal.norm_map, map_sub, Real.norm_eq_abs]
      exact abs_spatialCutoff_sub_spatialCutoff_le K _ _
    exact (abs_mul_sub_mul_le hsc_bd hsc_lip hgu_bd hgu_lip).trans_eq (by ring)

private theorem viralRescaledS_bound {Npop : ℝ} {β ν : ℝ → ℝ} {Mβ Mν K : ℝ}
    (hN : 0 < Npop) (hK : 0 < K) (hMβ : 0 ≤ Mβ) (hMν : 0 ≤ Mν)
    (hβ_cont : Continuous β) (hν_cont : Continuous ν)
    (hβ_nn : ∀ α, 0 ≤ β α) (hβ_bdd : ∀ α, β α ≤ Mβ)
    (hν_nn : ∀ α, 0 ≤ ν α) (hν_bdd : ∀ α, ν α ≤ Mν)
    (J : Measure (Euc 1)) (x : Euc 3) (hJ : IsCompactFiniteMeasure J) :
    let Rbar := viralRescaledRbar Npop Mβ Mν K
    IsCompactFiniteMeasure (viralRescaledS Npop β ν Mν K J x) ∧
    (viralRescaledS Npop β ν Mν K J x).support ⊆ Metric.ball 0 Rbar ∧
    (viralRescaledS Npop β ν Mν K J x).real univ ≤ Rbar := by
  intro Rbar
  have := hJ.isFiniteMeasure; have hJK := isCompactFiniteMeasure_massClamp (K := K) hJ
  have := hJK.isFiniteMeasure
  let Ms : ℝ := (K / Npop) * Mβ + Mν
  have hMs_nn : 0 ≤ Ms := by positivity
  let f : Euc 1 → ℝ := fun y ↦ viralCutoffRate Npop Mν K β ν (x 0) (euc1ToReal y)
  have hf_cont : Continuous f := ((continuous_spatialCutoff K).comp euc1ToReal.continuous).mul
    ((continuous_const.mul (hβ_cont.comp euc1ToReal.continuous)).add
      (continuous_const.sub (hν_cont.comp euc1ToReal.continuous)))
  have hf_le : ∀ y, f y ≤ Ms := fun y ↦ by
    have hb := viralRate_bdd hN hK.le hβ_nn hβ_bdd hν_nn hν_bdd (x 0) (euc1ToReal y)
    exact (mul_le_of_le_one_left hb.1 (spatialCutoff_le_one _ _)).trans hb.2
  have hs_le : viralRescaledS Npop β ν Mν K J x ≤ ENNReal.ofReal Ms • massClamp K J := by
    rw [viralRescaledS_def]; refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [withDensity_apply _ hA, smul_apply, smul_eq_mul]
    exact (setLIntegral_mono' hA fun y _ ↦ ENNReal.ofReal_le_ofReal (hf_le y)).trans_eq
      (by rw [setLIntegral_const, mul_comm])
  have := isFiniteMeasure_ofReal_smul_vr Ms (massClamp K J)
  have hs_fin : IsFiniteMeasure (viralRescaledS Npop β ν Mν K J x) := isFiniteMeasure_of_le _ hs_le
  have hsupp_cb : (viralRescaledS Npop β ν Mν K J x).support ⊆ Metric.closedBall 0 (K + 1) := by
    have hnull : (viralRescaledS Npop β ν Mν K J x) (Metric.closedBall (0 : Euc 1) (K + 1))ᶜ =
      0 := by
      rw [viralRescaledS_def, withDensity_apply _ measurableSet_closedBall.compl]
      refine (setLIntegral_eq_zero_iff' measurableSet_closedBall.compl
        (ENNReal.continuous_ofReal.measurable.comp hf_cont.measurable).aemeasurable).mpr
        (Eventually.of_forall fun y hy ↦ ?_)
      have hgt : K + 1 ≤ |euc1ToReal y| := by
        rw [← Real.norm_eq_abs, euc1ToReal.norm_map]
        have : ¬ ‖y‖ ≤ K + 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
        linarith
      simp only [f, viralCutoffRate, Function.comp_apply]; rw [spatialCutoff_eq_zero hgt]; simp
    intro y hy; by_contra hnot
    exact ((Measure.mem_support_iff_forall y).mp hy _
      (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot)).ne' hnull
  have hcomp := (isCompact_closedBall (0 : Euc 1) (K + 1)).of_isClosed_subset
    Measure.isClosed_support hsupp_cb
  have hsupp_ball : (viralRescaledS Npop β ν Mν K J x).support ⊆ Metric.ball 0 Rbar :=
    hsupp_cb.trans (Metric.closedBall_subset_ball <| by
      dsimp only [Rbar]; rw [viralRescaledRbar_def]
      linarith [le_max_left (K + 2) (K * ((K / Npop) * Mβ + Mν))])
  have hmass_le : (viralRescaledS Npop β ν Mν K J x).real univ ≤ Rbar := by
    have h2 := ENNReal.toReal_mono (measure_ne_top (ENNReal.ofReal Ms • massClamp K J) univ)
      (hs_le univ)
    have h3 := mul_le_mul_of_nonneg_left (massClamp_real_univ_le hK.le J) hMs_nn
    dsimp only [Measure.real] at h2 h3 ⊢
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hMs_nn] at h2
    have h4 : K * Ms ≤ Rbar := by
      dsimp only [Rbar, Ms]; rw [viralRescaledRbar_def]
      linarith [le_max_right (K + 2) (K * ((K / Npop) * Mβ + Mν))]
    linarith
  exact ⟨isCompactFiniteMeasure_iff.mpr ⟨hs_fin, hcomp⟩, hsupp_ball, hmass_le⟩

/-- Verification of `ODEMDEAssumptions` and explicit `Rbar` bound for
`(viralRescaledG, liftPVF1D (quantilePVF φ), viralRescaledS)`. -/
theorem viralRescaled_assumptions {Npop : ℝ} {φ β ν : ℝ → ℝ}
    {Mφ Lφ Mβ Lβ Mν Lν K : ℝ}
    (hN : 0 < Npop) (hK : 0 < K) (_hMφ : 0 ≤ Mφ) (hLφ : 0 ≤ Lφ)
    (hMβ : 0 ≤ Mβ) (hLβ : 0 ≤ Lβ) (hMν : 0 ≤ Mν) (hLν : 0 ≤ Lν)
    (hφ_meas : Measurable φ) (hφ_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |φ u| ≤ Mφ)
    (hφ_lip : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, |φ u - φ v| ≤ Lφ * |u - v|)
    (hβ_nn : ∀ α, 0 ≤ β α) (hβ_bdd : ∀ α, β α ≤ Mβ)
    (hβ_lip : ∀ α₁ α₂, |β α₁ - β α₂| ≤ Lβ * |α₁ - α₂|)
    (hν_nn : ∀ α, 0 ≤ ν α) (hν_bdd : ∀ α, ν α ≤ Mν)
    (hν_lip : ∀ α₁ α₂, |ν α₁ - ν α₂| ≤ Lν * |α₁ - α₂|) :
    ODEMDEAssumptions (viralRescaledG Npop β ν Mν K) (liftPVF1D (quantilePVF φ))
        (viralRescaledS Npop β ν Mν K) ∧
      ∀ J x, IsCompactFiniteMeasure J →
        let Rbar := viralRescaledRbar Npop Mβ Mν K
        IsCompactFiniteMeasure (viralRescaledS Npop β ν Mν K J x) ∧
        (viralRescaledS Npop β ν Mν K J x).support ⊆ Metric.ball 0 Rbar ∧
        (viralRescaledS Npop β ν Mν K J x).real univ ≤ Rbar := by
  have hβ_abs : ∀ α, |β α| ≤ Mβ := fun α ↦ abs_le.mpr ⟨by linarith [hβ_nn α], hβ_bdd α⟩
  have hν_abs : ∀ α, |ν α| ≤ Mν := fun α ↦ abs_le.mpr ⟨by linarith [hν_nn α], hν_bdd α⟩
  have hβ_cont : Continuous β := (LipschitzWith.of_dist_le_mul (K := ⟨Lβ, hLβ⟩) fun a b ↦ by
    rw [Real.dist_eq]; exact hβ_lip a b).continuous
  have hν_cont : Continuous ν := (LipschitzWith.of_dist_le_mul (K := ⟨Lν, hLν⟩) fun a b ↦ by
    rw [Real.dist_eq]; exact hν_lip a b).continuous
  have hbound_s := viralRescaledS_bound hN hK hMβ hMν hβ_cont hν_cont hβ_nn hβ_bdd hν_nn hν_bdd
  have hlip_g : ∀ R > (0 : ℝ), ∃ L > (0 : ℝ), ∀ x y : Euc 3, ∀ μ νm : Measure (Euc 1),
      IsCompactFiniteMeasure μ → IsCompactFiniteMeasure νm →
      ‖x‖ ≤ R → ‖y‖ ≤ R → μ.support ⊆ Metric.ball 0 R → νm.support ⊆ Metric.ball 0 R →
      ‖viralRescaledG Npop β ν Mν K x μ - viralRescaledG Npop β ν Mν K y νm‖ ≤
        L * (‖x - y‖ + gWassDist μ νm) := by
    intro _ _
    let Lx : ℝ := Mβ * K / Npop + (K / Npop) * Mβ * K + Mν * K + Mν
    let Lg : ℝ := (K / Npop) * (2 * max Lβ Mβ) + 2 * max Lν Mν
    let L : ℝ := max Lx Lg + 1
    refine ⟨L, by positivity, fun x y μ νm hμ hνm _ _ _ _ ↦ ?_⟩
    have := hμ.isFiniteMeasure; have := hνm.isFiniteMeasure
    have := (isCompactFiniteMeasure_massClamp (K := K) hμ).isFiniteMeasure
    have := (isCompactFiniteMeasure_massClamp (K := K) hνm).isFiniteMeasure
    set s₁ := clamp0 K (x 0) / Npop; set s₂ := clamp0 K (y 0) / Npop
    set z₁ := clamp0 1 (x 2); set z₂ := clamp0 1 (y 2)
    set Iβ₁ := ∫ u, β (euc1ToReal u) ∂(massClamp K μ)
    set Iβ₂ := ∫ u, β (euc1ToReal u) ∂(massClamp K νm)
    set Iν₁ := ∫ u, ν (euc1ToReal u) ∂(massClamp K μ)
    set Iν₂ := ∫ u, ν (euc1ToReal u) ∂(massClamp K νm)
    have hs_bd : ∀ w : Euc 3, |clamp0 K (w 0) / Npop| ≤ K / Npop := fun w ↦ by
      rw [abs_of_nonneg (div_nonneg (clamp0_nonneg _ _) hN.le)]
      exact div_le_div_of_nonneg_right (clamp0_le hK.le _) hN.le
    have hz_bd : ∀ w : Euc 3, |clamp0 1 (w 2)| ≤ 1 := fun w ↦ by
      rw [abs_of_nonneg (clamp0_nonneg _ _)]; exact clamp0_le zero_le_one _
    have hs_diff : |s₁ - s₂| ≤ (1 / Npop) * ‖x - y‖ := by
      rw [show s₁ - s₂ = (clamp0 K (x 0) - clamp0 K (y 0)) / Npop by ring,
        abs_div, abs_of_pos hN, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right
        ((abs_clamp0_sub_clamp0_le K (x 0) (y 0)).trans (PiLp.norm_apply_le (x - y) 0)) hN.le
    have hz_diff : |z₁ - z₂| ≤ ‖x - y‖ :=
      (abs_clamp0_sub_clamp0_le 1 (x 2) (y 2)).trans (PiLp.norm_apply_le (x - y) 2)
    have hIβ₁_bd := (abs_integral_rate_le hMβ hβ_abs (massClamp K μ)).trans
      (mul_le_mul_of_nonneg_left (massClamp_real_univ_le hK.le μ) hMβ)
    have hIν₂_bd := (abs_integral_rate_le hMν hν_abs (massClamp K νm)).trans
      (mul_le_mul_of_nonneg_left (massClamp_real_univ_le hK.le νm) hMν)
    have hIβ_diff : |Iβ₁ - Iβ₂| ≤ (2 * max Lβ Mβ) * gWassDist μ νm :=
      (section_4_beta_bound_repaired hLβ hMβ hβ_abs hβ_lip (massClamp K μ) (massClamp K νm)).trans
        ((mul_le_mul_of_nonneg_left (gWassDist_massClamp_le hK.le μ νm)
          (le_max_of_le_left hLβ)).trans_eq (by ring))
    have hIν_diff : |Iν₁ - Iν₂| ≤ (2 * max Lν Mν) * gWassDist μ νm :=
      (section_4_beta_bound_repaired hLν hMν hν_abs hν_lip (massClamp K μ) (massClamp K νm)).trans
        ((mul_le_mul_of_nonneg_left (gWassDist_massClamp_le hK.le μ νm)
          (le_max_of_le_left hLν)).trans_eq (by ring))
    have hc0 : |(viralRescaledG Npop β ν Mν K x μ - viralRescaledG Npop β ν Mν K y νm) 0| ≤
        (Mβ * K / Npop + (K / Npop) * Mβ * K) * ‖x - y‖ +
          ((K / Npop) * (2 * max Lβ Mβ)) * gWassDist μ νm := by
      rw [PiLp.sub_apply, viralRescaledG_def, viralRescaledG_def, mkState3_0, mkState3_0]
      change |-s₁ * z₁ * Iβ₁ - -s₂ * z₂ * Iβ₂| ≤ _
      rw [show -s₁ * z₁ * Iβ₁ - -s₂ * z₂ * Iβ₂ = -(s₁ * z₁ * Iβ₁ - s₂ * z₂ * Iβ₂) by ring, abs_neg]
      have hsz : |s₁ * z₁ - s₂ * z₂| ≤ (1 / Npop + K / Npop) * ‖x - y‖ :=
        (abs_mul_sub_mul_le (hs_bd x) hs_diff (hz_bd y)
          (hz_diff.trans_eq (one_mul _).symm)).trans_eq (by ring)
      have hA : |((s₁ * z₁) - (s₂ * z₂)) * Iβ₁| ≤
          ((1 / Npop + K / Npop) * (Mβ * K)) * ‖x - y‖ := by
        rw [abs_mul]
        exact (mul_le_mul hsz hIβ₁_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hB : |(s₂ * z₂) * (Iβ₁ - Iβ₂)| ≤ ((K / Npop) * (2 * max Lβ Mβ)) * gWassDist μ νm := by
        have hs₂z₂ : |s₂ * z₂| ≤ K / Npop := by
          rw [abs_mul]; exact (mul_le_mul (hs_bd y) (hz_bd y) (abs_nonneg _)
            (div_nonneg hK.le hN.le)).trans_eq (mul_one _)
        rw [abs_mul]
        exact (mul_le_mul hs₂z₂ hIβ_diff (abs_nonneg _) (div_nonneg hK.le hN.le)).trans_eq (by ring)
      rw [show (s₁ * z₁) * Iβ₁ - (s₂ * z₂) * Iβ₂ =
          ((s₁ * z₁) - (s₂ * z₂)) * Iβ₁ + (s₂ * z₂) * (Iβ₁ - Iβ₂) by ring]
      have hid : (1 / Npop + K / Npop) * (Mβ * K) = Mβ * K / Npop + (K / Npop) * Mβ * K := by ring
      rw [hid] at hA; linarith [abs_add_le (((s₁ * z₁) - (s₂ * z₂)) * Iβ₁) ((s₂ * z₂) * (Iβ₁ -
        Iβ₂))]
    have hc1 : |(viralRescaledG Npop β ν Mν K x μ - viralRescaledG Npop β ν Mν K y νm) 1| ≤
        (Mν * K) * ‖x - y‖ + (2 * max Lν Mν) * gWassDist μ νm := by
      rw [PiLp.sub_apply, viralRescaledG_def, viralRescaledG_def, mkState3_1, mkState3_1]
      change |z₁ * Iν₁ - z₂ * Iν₂| ≤ _
      rw [show z₁ * Iν₁ - z₂ * Iν₂ = (z₁ - z₂) * Iν₂ + z₁ * (Iν₁ - Iν₂) by ring]
      have hA : |(z₁ - z₂) * Iν₂| ≤ (Mν * K) * ‖x - y‖ := by
        rw [abs_mul]
        exact (mul_le_mul hz_diff hIν₂_bd (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)
      have hB : |z₁ * (Iν₁ - Iν₂)| ≤ (2 * max Lν Mν) * gWassDist μ νm := by
        rw [abs_mul]
        exact (mul_le_mul (hz_bd x) hIν_diff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith [abs_add_le ((z₁ - z₂) * Iν₂) (z₁ * (Iν₁ - Iν₂))]
    have hc2 : |(viralRescaledG Npop β ν Mν K x μ - viralRescaledG Npop β ν Mν K y νm) 2| ≤
        Mν * ‖x - y‖ := by
      rw [PiLp.sub_apply, viralRescaledG_def, viralRescaledG_def, mkState3_2, mkState3_2]
      change |-Mν * z₁ - -Mν * z₂| ≤ _
      rw [show -Mν * z₁ - -Mν * z₂ = -Mν * (z₁ - z₂) by ring, abs_mul, abs_neg, abs_of_nonneg hMν]
      exact mul_le_mul_of_nonneg_left hz_diff hMν
    have hnorm := norm_euc3_le (viralRescaledG Npop β ν Mν K x μ -
      viralRescaledG Npop β ν Mν K y νm)
    have hsum : ‖viralRescaledG Npop β ν Mν K x μ - viralRescaledG Npop β ν Mν K y νm‖ ≤
        Lx * ‖x - y‖ + Lg * gWassDist μ νm := by dsimp only [Lx, Lg]; linarith
    calc ‖viralRescaledG Npop β ν Mν K x μ - viralRescaledG Npop β ν Mν K y νm‖
        ≤ Lx * ‖x - y‖ + Lg * gWassDist μ νm := hsum
      _ ≤ L * ‖x - y‖ + L * gWassDist μ νm := add_le_add
          (mul_le_mul_of_nonneg_right ((le_max_left Lx Lg).trans (by linarith)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right ((le_max_right Lx Lg).trans (by linarith))
            (gWassDist_nonneg _ _))
      _ = L * (‖x - y‖ + gWassDist μ νm) := (mul_add L _ _).symm
  have hlip_s : ∃ M > (0 : ℝ), ∀ x y : Euc 3, ∀ μ νm : Measure (Euc 1),
      IsCompactFiniteMeasure μ → IsCompactFiniteMeasure νm →
      gWassDist (viralRescaledS Npop β ν Mν K μ x) (viralRescaledS Npop β ν Mν K νm y) ≤
        M * (‖x - y‖ + gWassDist μ νm) := by
    let Ms_bdd : ℝ := (K / Npop) * Mβ + Mν
    let Ls : ℝ := Ms_bdd + (K / Npop) * Lβ + Lν
    let Ms_lip : ℝ := max (K * Mβ / Npop) (2 * (Ms_bdd + 2 * Ls)) + 1
    obtain ⟨hrc_cont, hrc_bdd, hrc_s, hrc_u⟩ :=
      viralCutoffRate_props hN hK.le hβ_cont hν_cont hβ_nn hβ_bdd hβ_lip hν_nn hν_bdd hν_lip
    refine ⟨Ms_lip, by positivity, fun x y μ νm hμ hνm ↦ ?_⟩
    have := hμ.isFiniteMeasure; have := hνm.isFiniteMeasure
    have := (isCompactFiniteMeasure_massClamp (K := K) hμ).isFiniteMeasure
    have := (isCompactFiniteMeasure_massClamp (K := K) hνm).isFiniteMeasure
    have := (hbound_s μ x hμ).1.isFiniteMeasure; have := (hbound_s νm y hνm).1.isFiniteMeasure
    let fy : Euc 1 → ℝ := fun u ↦ viralCutoffRate Npop Mν K β ν (y 0) (euc1ToReal u)
    let mid : Measure (Euc 1) := (massClamp K μ).withDensity (fun u ↦ ENNReal.ofReal (fy u))
    have : IsFiniteMeasure mid := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact (lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal
          (hrc_bdd (y 0) (euc1ToReal u)).2).trans_lt
        (by rw [lintegral_const]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (massClamp K μ) univ))⟩
    have hdiff_sub : gWassDist (viralRescaledS Npop β ν Mν K μ x) mid ≤
        (K * Mβ / Npop) * ‖x - y‖ := by
      rw [viralRescaledS_def]
      refine (gWassDist_withDensity_sub_le (C := (Mβ / Npop) * ‖x - y‖)
        (fun u ↦ (hrc_bdd (x 0) (euc1ToReal u)).1) (fun u ↦ (hrc_bdd (y 0) (euc1ToReal u)).1)
        (hrc_cont (x 0)).measurable (hrc_cont (y 0)).measurable (fun u ↦
          (hrc_s (x 0) (y 0) (euc1ToReal u)).trans
            (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) 0) (by positivity)))
        (massClamp K μ)).trans ?_
      calc ((Mβ / Npop) * ‖x - y‖) * (massClamp K μ).real univ
          ≤ ((Mβ / Npop) * ‖x - y‖) * K :=
            mul_le_mul_of_nonneg_left (massClamp_real_univ_le hK.le μ) (by positivity)
        _ = (K * Mβ / Npop) * ‖x - y‖ := by ring
    have hdiff_meas : gWassDist mid (viralRescaledS Npop β ν Mν K νm y) ≤
        2 * (Ms_bdd + 2 * Ls) * gWassDist μ νm := by
      rw [viralRescaledS_def]
      calc gWassDist mid ((massClamp K νm).withDensity (fun u ↦ ENNReal.ofReal (fy u)))
          ≤ (Ms_bdd + 2 * Ls) * gWassDist (massClamp K μ) (massClamp K νm) :=
            gWassDist_withDensity_le Ms_bdd Ls (by positivity) (by positivity)
              (fun u ↦ hrc_bdd (y 0) (euc1ToReal u)) (fun u v ↦ hrc_u (y 0) u v)
              (massClamp K μ) (massClamp K νm)
        _ ≤ (Ms_bdd + 2 * Ls) * (2 * gWassDist μ νm) :=
            mul_le_mul_of_nonneg_left (gWassDist_massClamp_le hK.le μ νm) (by positivity)
        _ = 2 * (Ms_bdd + 2 * Ls) * gWassDist μ νm := by ring
    calc gWassDist (viralRescaledS Npop β ν Mν K μ x) (viralRescaledS Npop β ν Mν K νm y)
        ≤ gWassDist (viralRescaledS Npop β ν Mν K μ x) mid +
            gWassDist mid (viralRescaledS Npop β ν Mν K νm y) :=
          gWassDist_triangle continuous_edist.measurable _ mid _
      _ ≤ (K * Mβ / Npop) * ‖x - y‖ + 2 * (Ms_bdd + 2 * Ls) * gWassDist μ νm :=
          add_le_add hdiff_sub hdiff_meas
      _ ≤ Ms_lip * ‖x - y‖ + Ms_lip * gWassDist μ νm := add_le_add
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith))
            (gWassDist_nonneg _ _))
      _ = Ms_lip * (‖x - y‖ + gWassDist μ νm) := (mul_add Ms_lip _ _).symm
  have hgrowth_g : ∃ Cg > (0 : ℝ), ∀ x : Euc 3, ∀ μ : Measure (Euc 1),
      IsCompactFiniteMeasure μ →
      ‖viralRescaledG Npop β ν Mν K x μ‖ ≤ Cg * (1 + ‖x‖ + μ.real univ) := by
    let Cg : ℝ := (K / Npop) * (Mβ * K) + Mν * K + Mν + 1
    refine ⟨Cg, by positivity, fun x μ hμ ↦ ?_⟩
    have := hμ.isFiniteMeasure
    have := (isCompactFiniteMeasure_massClamp (K := K) hμ).isFiniteMeasure
    have hIβ := (abs_integral_rate_le hMβ hβ_abs (massClamp K μ)).trans
      (mul_le_mul_of_nonneg_left (massClamp_real_univ_le hK.le μ) hMβ)
    have hIν := (abs_integral_rate_le hMν hν_abs (massClamp K μ)).trans
      (mul_le_mul_of_nonneg_left (massClamp_real_univ_le hK.le μ) hMν)
    have hc0 : |(viralRescaledG Npop β ν Mν K x μ) 0| ≤ (K / Npop) * (Mβ * K) := by
      rw [viralRescaledG_def, mkState3_0, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (div_nonneg (clamp0_nonneg _ _) hN.le), abs_of_nonneg (clamp0_nonneg _ _)]
      exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (clamp0_le hK.le _) hN.le)
        (clamp0_le zero_le_one _) (clamp0_nonneg _ _) (div_nonneg hK.le hN.le)) hIβ
        (abs_nonneg _) (mul_nonneg (div_nonneg hK.le hN.le) zero_le_one)).trans_eq (by ring)
    have hc1 : |(viralRescaledG Npop β ν Mν K x μ) 1| ≤ Mν * K := by
      rw [viralRescaledG_def, mkState3_1, abs_mul, abs_of_nonneg (clamp0_nonneg _ _)]
      exact (mul_le_mul (clamp0_le zero_le_one _) hIν (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have hc2 : |(viralRescaledG Npop β ν Mν K x μ) 2| ≤ Mν := by
      rw [viralRescaledG_def, mkState3_2, abs_mul, abs_neg, abs_of_nonneg hMν,
        abs_of_nonneg (clamp0_nonneg _ _)]
      exact mul_le_of_le_one_right hMν (clamp0_le zero_le_one _)
    have hnorm := norm_euc3_le (viralRescaledG Npop β ν Mν K x μ)
    have hbd : ‖viralRescaledG Npop β ν Mν K x μ‖ ≤ Cg := by dsimp only [Cg]; linarith
    have h1le : 1 ≤ 1 + ‖x‖ + μ.real univ := by
      linarith [norm_nonneg x, measureReal_nonneg (μ := μ) (s := univ)]
    exact hbd.trans ((le_mul_of_one_le_right (by positivity) h1le))
  refine ⟨⟨⟨isPVF_quantilePVF hφ_meas hφ_bdd, isSupportSublinear_quantilePVF hφ_meas hφ_bdd,
    hlip_g, fun _ _ ↦ ⟨Lφ + 1, by positivity, fun μ νm hμ hνm _ _ ↦
      (velocityGWassOp_quantilePVF_le hLφ hφ_lip hφ_meas hφ_bdd hμ hνm).trans
        (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by linarith) (gWassDist_nonneg _ _)))⟩,
    ⟨viralRescaledRbar Npop Mβ Mν K, viralRescaledRbar_pos hK, fun μ x hμ ↦ hbound_s μ x hμ⟩,
    hlip_s⟩, hgrowth_g⟩, fun J x hJ ↦ hbound_s J x hJ⟩


end

end

end Papers.arxiv_2203_14515
