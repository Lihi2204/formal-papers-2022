module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bernard, "Loskot-Rudnicki's
   inequality and General Relative Entropy inequality for Cauchy problems preserving
   positivity", arXiv:2206.12249 (v1), https://arxiv.org/abs/2206.12249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12249.TransportGRE
public import Papers.arxiv_2206_12249.TransportUnitBall
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Bounded Smooth-Domain 3D Transport Witnesses and Boltzmann Counterexample

This module builds on `Papers/arxiv_2206_12249/TransportUnitBall.lean` to establish global strict
positivity, joint non-vacuity witnesses, and the Section 3.2 Boltzmann counterexample for Étienne
Bernard, *"Loskot-Rudnicki's inequality and General Relative Entropy inequality for Cauchy
problems preserving positivity"*, `arXiv:2206.12249v1`, verified under standard Lean axioms:

- `unitBall_isotropic_strict_pos`: positive isotropic scattering on `B₁(0) × B₁(0)` keeps
  `T_t g₀ > 0` almost everywhere on `B₁(0) × B₁(0)` for every `t ≥ 0`.
- `transport_boltzmann_entropy_strict_increase_counterexample`,
  `transport_boltzmann_mul_entropy_strict_increase_counterexample`, &
  `transport_boltzmann_mul_entropy_not_antitoneOn`: bounded smooth-domain counterexamples on
  $B_1(0) \times B_1(0)$ with conservative isotropic scattering and Boltzmann entropy
  $H(s) = s \log s - s$ ($H + 1 \ge 0$), proving that unshifted relative entropy strictly
  increases for every $t > 0$ and fails `AntitoneOn` for mild solutions under strict boundary mass
  loss (documented in `Papers/arxiv_2206_12249/README.md` under `## Refuted Key Results` and
  `## Formalization Notes`).
- `transport_gre_nonvacuity_witness` & `transport_mul_entropy_nonvacuity_witness`: joint
  non-vacuity witnesses on $B_1(0) \times B_1(0)$ combining strict boundary mass loss (and global
  strict positivity under isotropic scattering) with Proposition 3.1 monotonicity for
  $H(s) = (s - 1)^2$.
-/

public section

namespace Papers.arxiv_2206_12249

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

section Concrete3DWitnesses

/-- Under conservative isotropic velocity scattering on `B₁(0) × B₁(0)` with `σ = 1`, the evolved
density `T_t unitBallInitialDensity` remains strictly positive almost everywhere on
`B₁(0) × B₁(0)` for every `t ≥ 0`. -/
theorem unitBall_isotropic_strict_pos {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ p ∂phaseMeasure unitBall3 unitBall3,
      0 < (neutronTransportSemigroup unitBall3 unitBall3 isOpen_unitBall3
        unitBallIsotropicScattering 1).realOperator t unitBallInitialDensity p := by
  let μ := phaseMeasure unitBall3 unitBall3
  let K := unitBallIsotropicScattering
  let T := neutronTransportSemigroup unitBall3 unitBall3 isOpen_unitBall3 K 1
  let S₀ := freeStreamSemigroup unitBall3 unitBall3 isOpen_unitBall3
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [T.realOperator_zero_apply]
    filter_upwards [coeFn_unitBallInitialDensity,
      ae_mem_unitBall3_prod] with p hp hmem
    have hp' : (unitBallInitialDensity : PhaseSpace 3 → ℝ) p =
        (unitBall3 ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ)) p := hp
    rw [hp', Set.indicator_of_mem hmem]
    exact zero_lt_one
  by_contra hnot
  have hneg_pos : 0 < μ ({p | ¬ 0 < T.realOperator t unitBallInitialDensity p} ∩
      (unitBall3 ×ˢ unitBall3)) := by
    rw [ae_iff] at hnot
    by_contra hle
    rw [not_lt, nonpos_iff_eq_zero] at hle
    have hsub : {p | ¬ 0 < T.realOperator t unitBallInitialDensity p} ⊆
        ({p | ¬ 0 < T.realOperator t unitBallInitialDensity p} ∩ (unitBall3 ×ˢ unitBall3)) ∪
          (unitBall3 ×ˢ unitBall3)ᶜ := fun p hp ↦ by
      by_cases hmem : p ∈ unitBall3 ×ˢ unitBall3
      · exact Or.inl ⟨hp, hmem⟩
      · exact Or.inr hmem
    have hc0 : μ (unitBall3 ×ˢ unitBall3)ᶜ = 0 := ae_iff.mp ae_mem_unitBall3_prod
    have h0 : μ {p | ¬ 0 < T.realOperator t unitBallInitialDensity p} = 0 :=
      le_antisymm
        ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hle, hc0, add_zero])))
        bot_le
    exact hnot h0
  let B : ℕ → Set (PhaseSpace 3) := fun k ↦
    {p | ¬ 0 < T.realOperator t unitBallInitialDensity p} ∩
      (ball (0 : EuclideanSpace ℝ (Fin 3)) (1 - 1 / ((k : ℝ) + 2)) ×ˢ unitBall3)
  have hB_union : (⋃ k : ℕ, B k) =
      {p | ¬ 0 < T.realOperator t unitBallInitialDensity p} ∩ (unitBall3 ×ˢ unitBall3) := by
    ext ⟨x, v⟩
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, B,
      mem_unitBall3_iff, mem_ball, dist_zero_right]
    constructor
    · rintro ⟨k, hneg, hx, hv⟩
      have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      exact ⟨hneg, hx.trans_le (by linarith), hv⟩
    · rintro ⟨hneg, hx, hv⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      refine ⟨k, hneg, ?_, hv⟩
      have hk' : 1 / ((k : ℝ) + 2) < 1 - ‖x‖ := by
        calc 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by
              gcongr
              linarith
          _ < 1 - ‖x‖ := hk
      linarith
  have hB_ex : ∃ k : ℕ, 0 < μ (B k) := by
    by_contra hall
    push Not at hall
    have hnull : ∀ k : ℕ, μ (B k) = 0 := fun k ↦ le_antisymm (hall k) bot_le
    have hun : μ (⋃ k : ℕ, B k) = 0 := measure_iUnion_null hnull
    rw [hB_union] at hun
    exact hneg_pos.ne' hun
  obtain ⟨k, hk_pos⟩ := hB_ex
  let E₀ : Set (PhaseSpace 3) := B k
  have hE₀_meas : MeasurableSet E₀ := by
    have hle_set : {p | ¬ 0 < T.realOperator t unitBallInitialDensity p} =
        {p | T.realOperator t unitBallInitialDensity p ≤ 0} := by
      ext p; simp only [Set.mem_ofPred_eq, not_lt]
    dsimp only [E₀, B]
    rw [hle_set]
    exact (measurableSet_le
      (Lp.stronglyMeasurable (T.realOperator t unitBallInitialDensity)).measurable
      measurable_const).inter (isOpen_ball.measurableSet.prod isOpen_unitBall3.measurableSet)
  let r₀ : ℝ := 1 - 1 / ((k : ℝ) + 2)
  have hr₀_pos : 0 < r₀ := by
    have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
      gcongr
      linarith [show (0 : ℝ) ≤ (k : ℝ) by exact Nat.cast_nonneg k]
    linarith
  have hr₀_lt : r₀ < 1 := by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  let r₁ : ℝ := (1 + r₀) / 2
  let δ : ℝ := (1 - r₀) / 2
  let ρ : ℝ := min (1 / 2) ((1 - r₁) / (t + 1))
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith
  have hr₁_lt : r₁ < 1 := by dsimp only [r₁]; linarith
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt1 : ρ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let s₀ : ℝ := max 0 (t - δ)
  have hs₀_lt : s₀ < t := max_lt ht_pos (by linarith)
  have hs₀_nonneg : 0 ≤ s₀ := le_max_left _ _
  let setIntegralCLM : TransportL1 unitBall3 unitBall3 →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun h ↦ ∫ p in E₀, h p ∂μ
        map_add' := fun h₁ h₂ ↦
          (setIntegral_congr_ae hE₀_meas ((Lp.coeFn_add h₁ h₂).mono fun _ hp _ ↦ hp)).trans
            (integral_add (memLp_one_iff_integrable.mp (Lp.memLp h₁)).integrableOn
              (memLp_one_iff_integrable.mp (Lp.memLp h₂)).integrableOn)
        map_smul' := fun c h ↦ by
          simp only [RingHom.id_apply, smul_eq_mul]
          exact (setIntegral_congr_ae hE₀_meas ((Lp.coeFn_smul c h).mono fun _ hp _ ↦ hp)).trans
            (integral_const_mul c _) }
      1
      fun h ↦ by
        rw [one_mul, MeasureTheory.L1.norm_eq_integral_norm]
        have hle1 : ‖∫ p in E₀, h p ∂μ‖ ≤ ∫ p in E₀, ‖h p‖ ∂μ :=
          norm_integral_le_integral_norm _
        have hle2 : ∫ p in E₀, ‖h p‖ ∂μ ≤ ∫ p, ‖h p‖ ∂μ :=
          setIntegral_le_integral (memLp_one_iff_integrable.mp (Lp.memLp h)).norm
            (Eventually.of_forall fun p ↦ norm_nonneg (h p))
        exact hle1.trans hle2
  have hLHS_le : setIntegralCLM (T.realOperator t unitBallInitialDensity) ≤ 0 := by
    change ∫ p in E₀, T.realOperator t unitBallInitialDensity p ∂μ ≤ 0
    refine setIntegral_nonpos_of_ae_restrict ?_
    exact (ae_restrict_mem hE₀_meas).mono fun p hp ↦ not_lt.mp hp.1
  have hduh := neutronTransportSemigroup_duhamel_right unitBall3 unitBall3 isOpen_unitBall3 K
    zero_le_one ht_pos.le unitBallInitialDensity
  have hRHS_ge :
      setIntegralCLM (∫ s in Set.Ioc 0 t,
        (Real.exp (-s)) • T.realOperator (t - s)
          (fiberScatteringOp unitBall3 unitBall3 K (S₀.realOperator s unitBallInitialDensity))) ≤
        setIntegralCLM (T.realOperator t unitBallInitialDensity) := by
    have hS_nn : 0 ≤ Real.exp (-(1 * t)) • S₀.realOperator t unitBallInitialDensity :=
      smul_nonneg (Real.exp_nonneg _)
        (freeStreamSemigroup_nonneg unitBall3 unitBall3 isOpen_unitBall3 ht_pos.le
          unitBall_initial_pos.1)
    have hsum_le :
        (∫ s in Set.Ioc 0 t,
          (Real.exp (-s)) • T.realOperator (t - s)
            (fiberScatteringOp unitBall3 unitBall3 K
              (S₀.realOperator s unitBallInitialDensity))) ≤
          T.realOperator t unitBallInitialDensity := by
      have hduh' :
          T.realOperator t unitBallInitialDensity =
            Real.exp (-(1 * t)) • S₀.realOperator t unitBallInitialDensity +
              ∫ s in Set.Ioc 0 t,
                (Real.exp (-s)) • T.realOperator (t - s)
                  (fiberScatteringOp unitBall3 unitBall3 K
                    (S₀.realOperator s unitBallInitialDensity)) := by
        simpa [T, S₀, K] using hduh
      rw [hduh']
      exact le_add_of_nonneg_left hS_nn
    change ∫ p in E₀, _ ∂μ ≤ ∫ p in E₀, _ ∂μ
    exact setIntegral_mono_ae
      (memLp_one_iff_integrable.mp (Lp.memLp _)).integrableOn
      (memLp_one_iff_integrable.mp (Lp.memLp _)).integrableOn
      ((Lp.coeFn_le _ _).mpr hsum_le)
  have hint_on : IntegrableOn (fun s : ℝ ↦
      (Real.exp (-s)) • T.realOperator (t - s)
        (fiberScatteringOp unitBall3 unitBall3 K (S₀.realOperator s unitBallInitialDensity)))
      (Set.Ioc 0 t) := by
    have hcont : Continuous fun s : ℝ ↦
        (Real.exp (-s)) • T.realOperator (t - s)
          (fiberScatteringOp unitBall3 unitBall3 K
            (S₀.realOperator s unitBallInitialDensity)) := by
      have h1 : Continuous fun s : ℝ ↦ Real.exp (-s) := by fun_prop
      have h2 : Continuous fun s : ℝ ↦
          T.realOperator (t - s)
            (fiberScatteringOp unitBall3 unitBall3 K
              (S₀.toStronglyContinuousSemigroup.realOperator s unitBallInitialDensity)) :=
        continuous_iff_continuousAt.mpr fun s ↦
          T.tendsto_realOperator_apply
            ((continuous_const.sub continuous_id).continuousAt (x := s))
            (((fiberScatteringOp unitBall3 unitBall3 K).continuous.comp
              (S₀.toStronglyContinuousSemigroup.continuous_realOperator_apply
                unitBallInitialDensity)).continuousAt (x := s))
      exact h1.smul h2
    exact (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hcomm := ContinuousLinearMap.integral_comp_comm setIntegralCLM hint_on
  rw [← hcomm] at hRHS_ge
  let A_set := ball (0 : EuclideanSpace ℝ (Fin 3)) r₁
  let W_set := ball (0 : EuclideanSpace ℝ (Fin 3)) ρ
  have hA_sub : A_set ⊆ unitBall3 := ball_subset_ball hr₁_lt.le
  have hW_sub : W_set ⊆ unitBall3 := ball_subset_ball hρ_lt1.le
  have hA_lt : volume.restrict unitBall3 A_set < ⊤ :=
    (Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top
  have hW_lt : volume.restrict unitBall3 W_set < ⊤ :=
    (Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top
  have hW_mem : MemLp (W_set.indicator (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ))) 1
      (volume.restrict unitBall3) :=
    memLp_one_iff_integrable.mpr
      ((integrableOn_const (hs := hW_lt.ne)).integrable_indicator isOpen_ball.measurableSet)
  have hAW_mem : MemLp ((A_set ×ˢ W_set).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ))) 1 μ :=
    memLp_one_iff_integrable.mpr
      ((integrableOn_const (hs := by
        change phaseMeasure unitBall3 unitBall3 (A_set ×ˢ W_set) ≠ ⊤
        rw [phaseMeasure_def, Measure.prod_prod]
        exact (ENNReal.mul_lt_top hA_lt hW_lt).ne)).integrable_indicator
        (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet))
  have hAU_mem : MemLp ((A_set ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ))) 1 μ :=
    memLp_one_iff_integrable.mpr
      ((integrableOn_const (hs := by
        change phaseMeasure unitBall3 unitBall3 (A_set ×ˢ unitBall3) ≠ ⊤
        rw [phaseMeasure_def, Measure.prod_prod]
        exact (ENNReal.mul_lt_top hA_lt (by
          rw [Measure.restrict_apply isOpen_unitBall3.measurableSet, Set.inter_self]
          exact volume_unitBall3_lt_top)).ne)).integrable_indicator
        (isOpen_ball.measurableSet.prod isOpen_unitBall3.measurableSet))
  let f_AW : TransportL1 unitBall3 unitBall3 := hAW_mem.toLp _
  let f_AU : TransportL1 unitBall3 unitBall3 := hAU_mem.toLp _
  let α_vol : ℝ :=
    (volume unitBall3).toReal⁻¹ * (volume (unitBall3 ∩ W_set)).toReal
  have hα_pos : 0 < α_vol := by
    refine mul_pos (inv_pos.mpr volume_unitBall3_toReal_pos) ?_
    rw [Set.inter_eq_right.mpr hW_sub]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 hρ_pos).ne' measure_ball_lt_top.ne
  have hK_lower : α_vol • f_AU ≤ fiberScatteringOp unitBall3 unitBall3 K f_AW := by
    have hK_eq := fiberScatteringOp_indicator_prod unitBall3 unitBall3 K
      isOpen_ball.measurableSet hA_lt isOpen_ball.measurableSet hW_lt hW_mem hAW_mem
    have hK_iso := unitBallIsotropicScattering_indicator_ball hW_mem
    rw [← Lp.coeFn_le]
    filter_upwards [hK_eq, Lp.coeFn_smul α_vol f_AU, MemLp.coeFn_toLp hAU_mem,
      Measure.quasiMeasurePreserving_snd.ae hK_iso] with p hp1 hp2 hp3 hp4
    rw [hp2, Pi.smul_apply, smul_eq_mul, hp3, hp1, hp4]
    by_cases hpA : p.1 ∈ A_set
    · by_cases hpV : p.2 ∈ unitBall3
      · have hpAW : p ∈ A_set ×ˢ unitBall3 := ⟨hpA, hpV⟩
        rw [Set.indicator_of_mem hpAW, Set.indicator_of_mem hpA, mul_one, one_mul]
      · have hpnot : p ∉ A_set ×ˢ unitBall3 := fun h ↦ hpV h.2
        rw [Set.indicator_of_notMem hpnot, mul_zero, Set.indicator_of_mem hpA, one_mul]
        exact hα_pos.le
    · have hpnot : p ∉ A_set ×ˢ unitBall3 := fun h ↦ hpA h.1
      rw [Set.indicator_of_notMem hpnot, mul_zero, Set.indicator_of_notMem hpA, zero_mul]
  have hS_lower : ∀ s ∈ Set.Ioc s₀ t, f_AW ≤ S₀.realOperator s unitBallInitialDensity := by
    intro s hs
    have hs0 : 0 ≤ s := hs₀_nonneg.trans hs.1.le
    rw [freeStreamSemigroup_realOperator_of_nonneg unitBall3 unitBall3 isOpen_unitBall3 hs0,
      ← Lp.coeFn_le]
    filter_upwards [MemLp.coeFn_toLp hAW_mem,
      freeStreamOp_apply unitBall3 unitBall3 isOpen_unitBall3 s hs0 unitBallInitialDensity,
      freeStreamRaw_ae_eq_of_ae_eq isOpen_unitBall3 hs0
        (coeFn_unitBallInitialDensity)] with p hp1 hp2 hp3
    have hp3' : freeStreamRaw unitBall3 s (unitBallInitialDensity : PhaseSpace 3 → ℝ) p =
        freeStreamRaw unitBall3 s
          ((unitBall3 ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ))) p := hp3
    rw [hp1, hp2, hp3', freeStreamRaw_def]
    by_cases hp_aw : p ∈ A_set ×ˢ W_set
    · have hpA : ‖p.1‖ < r₁ := by simpa [A_set, dist_zero_right] using hp_aw.1
      have hpW : ‖p.2‖ < ρ := by simpa [W_set, dist_zero_right] using hp_aw.2
      have hρ_le : ρ ≤ (1 - r₁) / (t + 1) := min_le_right _ _
      have hsurv : p ∈ survivesSet unitBall3 s := fun r hr ↦ by
        rw [mem_unitBall3_iff]
        calc ‖p.1 - r • p.2‖ ≤ ‖p.1‖ + r * ‖p.2‖ := by
              calc ‖p.1 - r • p.2‖ ≤ ‖p.1‖ + ‖r • p.2‖ := norm_sub_le _ _
                _ = ‖p.1‖ + r * ‖p.2‖ := by rw [norm_smul, Real.norm_of_nonneg hr.1]
          _ < r₁ + t * ((1 - r₁) / (t + 1)) := by
              have hrt : r ≤ t := hr.2.trans hs.2
              have hmul : r * ‖p.2‖ ≤ t * ((1 - r₁) / (t + 1)) :=
                mul_le_mul hrt (hpW.le.trans hρ_le) (norm_nonneg _) ht_pos.le
              linarith
          _ < 1 := by
              have ht1 : (0 : ℝ) < t + 1 := by positivity
              have hdiv : t / (t + 1) < 1 := (div_lt_one ht1).mpr (by linarith)
              calc r₁ + t * ((1 - r₁) / (t + 1)) = r₁ + (t / (t + 1)) * (1 - r₁) := by ring
                _ < r₁ + 1 * (1 - r₁) :=
                  add_lt_add_right (mul_lt_mul_of_pos_right hdiv (sub_pos.mpr hr₁_lt)) r₁
                _ = 1 := by ring
      have hback_mem : (p.1 - s • p.2, p.2) ∈ unitBall3 ×ˢ unitBall3 :=
        ⟨hsurv s ⟨hs0, le_rfl⟩, hW_sub hp_aw.2⟩
      classical
      rw [Set.indicator_of_mem hp_aw, ite_eq_left hsurv, Set.indicator_of_mem hback_mem]
    · rw [Set.indicator_of_notMem hp_aw]
      classical
      split_ifs
      · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      · exact le_rfl
  have hT_lower : ∀ s ∈ Set.Ioc s₀ t,
      (Real.exp (-t) * α_vol) •
          S₀.realOperator (t - s) f_AU ≤
        (Real.exp (-s)) • T.realOperator (t - s)
          (fiberScatteringOp unitBall3 unitBall3 K (S₀.realOperator s unitBallInitialDensity)) := by
    intro s hs
    have hs0 : 0 ≤ s := hs₀_nonneg.trans hs.1.le
    have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hK_mono : α_vol • f_AU ≤
        fiberScatteringOp unitBall3 unitBall3 K (S₀.realOperator s unitBallInitialDensity) := by
      refine hK_lower.trans ?_
      rw [← sub_nonneg, ← map_sub]
      exact fiberScatteringOp_nonneg unitBall3 unitBall3 unitBallIsotropicScattering_nonneg
        (sub_nonneg.mpr (hS_lower s hs))
    have hT_mono : T.realOperator (t - s) (α_vol • f_AU) ≤
        T.realOperator (t - s)
          (fiberScatteringOp unitBall3 unitBall3 K (S₀.realOperator s unitBallInitialDensity)) := by
      rw [← sub_nonneg, ← map_sub]
      exact neutronTransportSemigroup_nonneg unitBall3 unitBall3 isOpen_unitBall3 K
        unitBallIsotropicScattering_nonneg zero_le_one hts0 (sub_nonneg.mpr hK_mono)
    have hdom_T := expShift_freeStream_le_neutronTransportSemigroup unitBall3 unitBall3
      isOpen_unitBall3 K unitBallIsotropicScattering_nonneg zero_le_one hts0
      (show (0 : TransportL1 unitBall3 unitBall3) ≤ f_AU by
        rw [← Lp.coeFn_le]
        filter_upwards [MemLp.coeFn_toLp hAU_mem, Lp.coeFn_zero ℝ 1 μ] with p hp h0
        rw [h0, Pi.zero_apply, hp]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    calc (Real.exp (-t) * α_vol) • S₀.realOperator (t - s) f_AU
        = (Real.exp (-s) * α_vol) •
            (Real.exp (-(1 * (t - s))) • S₀.realOperator (t - s) f_AU) := by
          rw [smul_smul]
          congr 1
          have hexp_eq : Real.exp (-t) = Real.exp (-s) * Real.exp (-(t - s)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [one_mul, hexp_eq]
          ring
      _ ≤ (Real.exp (-s) * α_vol) • T.realOperator (t - s) f_AU :=
          smul_le_smul_of_nonneg_left hdom_T (mul_nonneg (Real.exp_nonneg _) hα_pos.le)
      _ = Real.exp (-s) • T.realOperator (t - s) (α_vol • f_AU) := by
          rw [map_smul, smul_smul]
      _ ≤ Real.exp (-s) • T.realOperator (t - s)
            (fiberScatteringOp unitBall3 unitBall3 K
              (S₀.realOperator s unitBallInitialDensity)) :=
          smul_le_smul_of_nonneg_left hT_mono (Real.exp_nonneg _)
  have hRHS_pos : 0 < ∫ s in Set.Ioc 0 t,
      setIntegralCLM ((Real.exp (-s)) • T.realOperator (t - s)
        (fiberScatteringOp unitBall3 unitBall3 K
          (S₀.realOperator s unitBallInitialDensity))) := by
    have h_nn_s : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 t)] fun s : ℝ ↦
        setIntegralCLM ((Real.exp (-s)) • T.realOperator (t - s)
          (fiberScatteringOp unitBall3 unitBall3 K
            (S₀.realOperator s unitBallInitialDensity))) := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun s hs ↦ ?_
      change 0 ≤ setIntegralCLM ((Real.exp (-s)) • T.realOperator (t - s)
          (fiberScatteringOp unitBall3 unitBall3 K
            (S₀.realOperator s unitBallInitialDensity)))
      rw [map_smul, smul_eq_mul]
      refine mul_nonneg (Real.exp_nonneg _) ?_
      change 0 ≤ ∫ p in E₀, _ ∂μ
      refine setIntegral_nonneg_of_ae ?_
      have hpos_Lp := neutronTransportSemigroup_nonneg unitBall3 unitBall3 isOpen_unitBall3 K
        unitBallIsotropicScattering_nonneg zero_le_one (sub_nonneg.mpr hs.2)
        (fiberScatteringOp_nonneg unitBall3 unitBall3 unitBallIsotropicScattering_nonneg
          (freeStreamSemigroup_nonneg unitBall3 unitBall3 isOpen_unitBall3 hs.1.le
            unitBall_initial_pos.1))
      filter_upwards [(Lp.coeFn_le 0 _).mpr hpos_Lp, Lp.coeFn_zero ℝ 1 μ] with p hp h0
      rwa [h0, Pi.zero_apply] at hp
    have hint_f : IntegrableOn (fun s : ℝ ↦
        setIntegralCLM ((Real.exp (-s)) • T.realOperator (t - s)
          (fiberScatteringOp unitBall3 unitBall3 K
            (S₀.realOperator s unitBallInitialDensity))))
        (Set.Ioc 0 t) :=
      setIntegralCLM.integrable_comp hint_on
    have h_sub_Ioc : Set.Ioc s₀ t ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_left hs₀_nonneg
    have h_mono_set :
        ∫ s in Set.Ioc s₀ t,
          setIntegralCLM ((Real.exp (-s)) • T.realOperator (t - s)
            (fiberScatteringOp unitBall3 unitBall3 K
              (S₀.realOperator s unitBallInitialDensity))) ≤
        ∫ s in Set.Ioc 0 t,
          setIntegralCLM ((Real.exp (-s)) • T.realOperator (t - s)
            (fiberScatteringOp unitBall3 unitBall3 K
              (S₀.realOperator s unitBallInitialDensity))) :=
      setIntegral_mono_set hint_f h_nn_s h_sub_Ioc.eventuallySubset
    have h_lower_s : ∀ s ∈ Set.Ioc s₀ t,
        Real.exp (-t) * α_vol * μ.real E₀ ≤
          setIntegralCLM ((Real.exp (-s)) • T.realOperator (t - s)
            (fiberScatteringOp unitBall3 unitBall3 K
              (S₀.realOperator s unitBallInitialDensity))) := by
      intro s hs
      have hs0 : 0 ≤ s := hs₀_nonneg.trans hs.1.le
      have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hts_lt : t - s < δ := by
        have h1 : t - δ ≤ s₀ := le_max_right _ _
        linarith [hs.1]
      have h_S0_const : setIntegralCLM ((Real.exp (-t) * α_vol) • S₀.realOperator (t - s) f_AU) =
          Real.exp (-t) * α_vol * μ.real E₀ := by
        rw [map_smul, smul_eq_mul]
        congr 1
        change ∫ p in E₀, S₀.realOperator (t - s) f_AU p ∂μ = μ.real E₀
        have hae_E₀ : ∀ᵐ p ∂μ.restrict E₀,
            (S₀.realOperator (t - s) f_AU : PhaseSpace 3 → ℝ) p = 1 := by
          rw [freeStreamSemigroup_realOperator_of_nonneg unitBall3 unitBall3 isOpen_unitBall3 hts0,
            ae_restrict_iff' hE₀_meas]
          filter_upwards [freeStreamOp_apply unitBall3 unitBall3 isOpen_unitBall3 (t - s) hts0 f_AU,
            freeStreamRaw_ae_eq_of_ae_eq isOpen_unitBall3 hts0 (MemLp.coeFn_toLp hAU_mem)] with
            p hp1 hp2 hpE₀
          have hp2' : freeStreamRaw unitBall3 (t - s) (f_AU : PhaseSpace 3 → ℝ) p =
              freeStreamRaw unitBall3 (t - s)
                ((A_set ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ))) p := hp2
          have hp_raw : (freeStreamOp unitBall3 unitBall3 isOpen_unitBall3 (t - s) hts0 f_AU :
              PhaseSpace 3 → ℝ) p =
              freeStreamRaw unitBall3 (t - s)
                ((A_set ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ))) p :=
            hp1.trans hp2'
          rw [hp_raw, freeStreamRaw_def]
          have hp_r0 : ‖p.1‖ < r₀ := by
            simpa [E₀, B, r₀, mem_ball, dist_zero_right] using hpE₀.2.1
          have hp_v : ‖p.2‖ < 1 := mem_unitBall3_iff.mp hpE₀.2.2
          have hsurv : p ∈ survivesSet unitBall3 (t - s) := fun r hr ↦ by
            rw [mem_unitBall3_iff]
            calc ‖p.1 - r • p.2‖ ≤ ‖p.1‖ + r * ‖p.2‖ := by
                  calc ‖p.1 - r • p.2‖ ≤ ‖p.1‖ + ‖r • p.2‖ := norm_sub_le _ _
                    _ = ‖p.1‖ + r * ‖p.2‖ := by rw [norm_smul, Real.norm_of_nonneg hr.1]
              _ < r₀ + δ * 1 := by
                  have hr_lt : r < δ := hr.2.trans_lt hts_lt
                  have hmul : r * ‖p.2‖ < δ * 1 := by
                    nlinarith [hr.1, hp_v, norm_nonneg p.2]
                  linarith
              _ = r₁ := by dsimp [r₁, δ]; ring
              _ < 1 := hr₁_lt
          have hback : (p.1 - (t - s) • p.2, p.2) ∈ A_set ×ˢ unitBall3 := by
            refine ⟨?_, hpE₀.2.2⟩
            rw [mem_ball, dist_zero_right]
            calc ‖p.1 - (t - s) • p.2‖ ≤ ‖p.1‖ + (t - s) * ‖p.2‖ := by
                  calc ‖p.1 - (t - s) • p.2‖ ≤ ‖p.1‖ + ‖(t - s) • p.2‖ := norm_sub_le _ _
                    _ = ‖p.1‖ + (t - s) * ‖p.2‖ := by rw [norm_smul, Real.norm_of_nonneg hts0]
              _ < r₀ + δ * 1 := by
                  have hmul : (t - s) * ‖p.2‖ < δ * 1 := by
                    nlinarith [hts0, hts_lt, hp_v, norm_nonneg p.2]
                  linarith
              _ = r₁ := by dsimp [r₁, δ]; ring
          classical
          rw [ite_eq_left hsurv, Set.indicator_of_mem hback]
        rw [setIntegral_congr_ae hE₀_meas ((ae_restrict_iff' hE₀_meas).mp hae_E₀),
          setIntegral_const, smul_eq_mul, mul_one]
      rw [← h_S0_const]
      change ∫ p in E₀, _ ∂μ ≤ ∫ p in E₀, _ ∂μ
      exact setIntegral_mono_ae
        (memLp_one_iff_integrable.mp (Lp.memLp _)).integrableOn
        (memLp_one_iff_integrable.mp (Lp.memLp _)).integrableOn
        ((Lp.coeFn_le _ _).mpr (hT_lower s hs))
    have h_const_pos : 0 < ∫ _ in Set.Ioc s₀ t, Real.exp (-t) * α_vol * μ.real E₀ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hs₀_lt.le]
      have hμ_E₀_lt : μ E₀ < ⊤ := by
        have hE₀_sub : E₀ ⊆ unitBall3 ×ˢ unitBall3 :=
          fun p hp ↦ ⟨ball_subset_ball hr₀_lt.le hp.2.1, hp.2.2⟩
        refine lt_of_le_of_lt (measure_mono hE₀_sub) ?_
        change phaseMeasure unitBall3 unitBall3 (unitBall3 ×ˢ unitBall3) < ⊤
        rw [phaseMeasure_def, Measure.prod_prod]
        exact ENNReal.mul_lt_top
          ((Measure.restrict_apply_le _ _).trans_lt volume_unitBall3_lt_top)
          ((Measure.restrict_apply_le _ _).trans_lt volume_unitBall3_lt_top)
      have hμ_E₀_pos : 0 < μ.real E₀ := ENNReal.toReal_pos hk_pos.ne' hμ_E₀_lt.ne
      positivity
    have h_const_le :
        ∫ _ in Set.Ioc s₀ t, Real.exp (-t) * α_vol * μ.real E₀ ≤
          ∫ s in Set.Ioc s₀ t,
            setIntegralCLM ((Real.exp (-s)) • T.realOperator (t - s)
              (fiberScatteringOp unitBall3 unitBall3 K
                (S₀.realOperator s unitBallInitialDensity))) :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hint_f.mono_set h_sub_Ioc) measurableSet_Ioc h_lower_s
    linarith
  linarith

private lemma perspectivePhi_mul_nonneg {H : ℝ → ℝ}
    {c : ℝ} {g : ℝ} (hg : 0 < g) :
    perspectivePhi H (c * g) g = ((g * H c : ℝ) : EReal) := by
  have hdiv : c * g / g = c := mul_div_cancel_right₀ c hg.ne'
  rw [perspectivePhi_of_pos _ _ hg, hdiv]

private lemma relativeEntropyReal_smul_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {H : ℝ → ℝ} (hH : ConvexOn ℝ (Set.Ici 0) H)
    {c : ℝ} (hc : 0 ≤ c) {g : Lp ℝ 1 μ} (hg : ∀ᵐ x ∂μ, 0 < g x) :
    relativeEntropyReal μ H hH (c • g) g =
      (((H c) * ∫ x, g x ∂μ : ℝ) : EReal) := by
  have hg_nn : 0 ≤ g := by
    rw [← Lp.coeFn_le]
    filter_upwards [hg, Lp.coeFn_zero ℝ 1 μ] with x hx h0
    rw [h0, Pi.zero_apply]; exact hx.le
  have hcg_nn : 0 ≤ c • g := smul_nonneg hc hg_nn
  have hae_phi : (aePerspectivePhi μ H hH
      (KoetheFunctionSpace.toAEEqFun (μ := μ) (c • g))
      (KoetheFunctionSpace.toAEEqFun (μ := μ) g) : X → EReal) =ᵐ[μ]
      fun x ↦ ((H c * g x : ℝ) : EReal) := by
    filter_upwards [coeFn_aePerspectivePhi_of_nonneg μ H hH
        ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mpr hcg_nn)
        ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mpr hg_nn),
      hg, Lp.coeFn_smul c g] with x hphi hxg hsmul
    have h1 : (KoetheFunctionSpace.toAEEqFun (μ := μ) (c • g) x : ℝ) = c * g x := by
      change (c • g : Lp ℝ 1 μ) x = c * g x
      rw [hsmul, Pi.smul_apply, smul_eq_mul]
    have h2 : (KoetheFunctionSpace.toAEEqFun (μ := μ) g x : ℝ) = g x := rfl
    rw [hphi, h1, h2, perspectivePhi_mul_nonneg hxg, mul_comm (g x) (H c)]
  let hHc : Lp ℝ 1 μ := H c • g
  have hh_eq : aePerspectivePhi μ H hH
      (KoetheFunctionSpace.toAEEqFun (μ := μ) (c • g))
      (KoetheFunctionSpace.toAEEqFun (μ := μ) g) = toERealAEEqFun μ hHc := by
    rw [AEEqFun.ext_iff]
    filter_upwards [hae_phi, coeFn_toERealAEEqFun μ hHc, Lp.coeFn_smul (H c) g] with x h1 h2 h3
    rw [h1, h2]
    congr 1
    change H c * g x = (H c • g : Lp ℝ 1 μ) x
    rw [h3, Pi.smul_apply, smul_eq_mul]
  rw [relativeEntropyReal_def, relativeEntropy_def]
  change erealIntegral μ (aePerspectivePhi μ H hH
      (KoetheFunctionSpace.toAEEqFun (μ := μ) (c • g))
      (KoetheFunctionSpace.toAEEqFun (μ := μ) g)) = _
  rw [hh_eq, erealIntegral_toERealAEEqFun μ hHc]
  congr 1
  rw [integral_congr_ae (Lp.coeFn_smul (H c) g)]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- **Counterexample to unshifted Proposition 3.1 (`GREArXiv.tex:254-269`; see `README.md`,
`## Formalization Notes`)**:
On the bounded smooth open unit ball `Ω = unitBall3` ($B_1(0) \subset \mathbb{R}^3$,
`IsOpen unitBall3`, `Bornology.IsBounded unitBall3`, `frontier unitBall3 = sphere 0 1`), with
velocity domain `V = unitBall3`, absorption rate `σ = 1`, conservative isotropic velocity
scattering `K = unitBallIsotropicScattering` (`0 ≤ K g` and `∫ K g = ∫ g`), Boltzmann entropy
density $H(s) = s \log s - s$ ($H + 1 \ge 0$), and distinct initial densities
$f_0 = e^{-1} g_0 \ne g_0$ lying in $L^p(B_1(0) \times B_1(0))$ for every $1 \le p \le \infty$:
- `T_t g₀ > 0` a.e. on $B_1(0) \times B_1(0)$ for all `t ≥ 0`,
- `g₀ H(f₀ / g₀) ∈ L¹(B_1(0) × B_1(0))`,
- yet for every `t > 0`, the unshifted relative entropy **strictly increases**:
  $\mathcal{H}_H(f_0 \mid g_0) < \mathcal{H}_H(T_t f_0 \mid T_t g_0) < 0$. -/
theorem transport_boltzmann_entropy_strict_increase_counterexample :
    ∃ (Ω V : Set (EuclideanSpace ℝ (Fin 3))) (hΩ : IsOpen Ω)
      (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V))
      (H : ℝ → ℝ) (hH : ConvexOn ℝ (Set.Ici 0) H) (C : ℝ)
      (f₀ g₀ : TransportL1 Ω V),
      Bornology.IsBounded Ω ∧ frontier Ω = sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      (∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g → 0 ≤ K g) ∧
      (∀ g : Lp ℝ 1 (volume.restrict V),
        ∫ v, K g v ∂volume.restrict V = ∫ v, g v ∂volume.restrict V) ∧
      0 ≤ f₀ ∧ 0 ≤ g₀ ∧ f₀ ≠ g₀ ∧
      (∀ p : ℝ≥0∞, MemLp (f₀ : PhaseSpace 3 → ℝ) p (phaseMeasure Ω V) ∧
        MemLp (g₀ : PhaseSpace 3 → ℝ) p (phaseMeasure Ω V)) ∧
      (∀ s : ℝ, 0 ≤ s → (0 : ℝ) ≤ H s + C) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ᵐ p ∂phaseMeasure Ω V,
        0 < (neutronTransportSemigroup Ω V hΩ K 1).realOperator t g₀ p) ∧
      (∃ h₀ : TransportL1 Ω V,
        aePerspectivePhi (phaseMeasure Ω V) H hH
          (KoetheFunctionSpace.toAEEqFun (μ := phaseMeasure Ω V) f₀)
          (KoetheFunctionSpace.toAEEqFun (μ := phaseMeasure Ω V) g₀) =
          toERealAEEqFun (phaseMeasure Ω V) h₀) ∧
      ∀ {t : ℝ}, 0 < t →
        relativeEntropyReal (phaseMeasure Ω V) H hH f₀ g₀ <
          relativeEntropyReal (phaseMeasure Ω V) H hH
            ((neutronTransportSemigroup Ω V hΩ K 1).realOperator t f₀)
            ((neutronTransportSemigroup Ω V hΩ K 1).realOperator t g₀) := by
  let H : ℝ → ℝ := fun s ↦ s * Real.log s - s
  have hH : ConvexOn ℝ (Set.Ici 0) H :=
    Real.convexOn_mul_log.sub (concaveOn_id (convex_Ici 0))
  let g₀ : TransportL1 unitBall3 unitBall3 := unitBallInitialDensity
  let f₀ : TransportL1 unitBall3 unitBall3 := (Real.exp (-1)) • g₀
  let μ := phaseMeasure unitBall3 unitBall3
  have hg₀_pos : ∀ᵐ p ∂μ, 0 < g₀ p := by
    filter_upwards [coeFn_unitBallInitialDensity,
      ae_mem_unitBall3_prod] with p hp hmem
    have hp' : (g₀ : PhaseSpace 3 → ℝ) p =
        (unitBall3 ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ)) p := hp
    rw [hp', Set.indicator_of_mem hmem]
    exact zero_lt_one
  have hg₀_nn : 0 ≤ g₀ := unitBall_initial_pos.1
  have hf₀_nn : 0 ≤ f₀ := smul_nonneg (Real.exp_pos (-1)).le hg₀_nn
  have hfg_ne : f₀ ≠ g₀ := by
    intro heq
    have hnorm : ‖f₀‖ = ‖g₀‖ := congrArg norm heq
    dsimp only [f₀] at hnorm
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos (-1)).le] at hnorm
    have hg_norm_pos : 0 < ‖g₀‖ := by
      have hint_norm : ∫ p, g₀ p ∂μ = ‖g₀‖ := by
        rw [MeasureTheory.L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [(Lp.coeFn_le 0 g₀).mpr hg₀_nn, Lp.coeFn_zero ℝ 1 μ] with p hp h0
        rw [h0, Pi.zero_apply] at hp
        exact (Real.norm_of_nonneg hp).symm
      rw [← hint_norm]
      exact unitBall_initial_pos.2
    have hexp_eq : Real.exp (-1) = 1 :=
      mul_right_cancel₀ hg_norm_pos.ne' (hnorm.trans (one_mul ‖g₀‖).symm)
    have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hmemLp_all :
      ∀ p : ℝ≥0∞, MemLp (f₀ : PhaseSpace 3 → ℝ) p μ ∧ MemLp (g₀ : PhaseSpace 3 → ℝ) p μ := by
    have hg_top : MemLp (g₀ : PhaseSpace 3 → ℝ) ∞ μ := by
      refine memLp_top_of_bound (Lp.aestronglyMeasurable g₀) 1 ?_
      filter_upwards [coeFn_unitBallInitialDensity] with q hq
      have hq' : (g₀ : PhaseSpace 3 → ℝ) q =
          (unitBall3 ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ)) q := hq
      rw [hq', Real.norm_eq_abs]
      by_cases hmem : q ∈ unitBall3 ×ˢ unitBall3 <;> simp [hmem]
    have hf_top : MemLp (f₀ : PhaseSpace 3 → ℝ) ∞ μ := by
      refine memLp_top_of_bound (Lp.aestronglyMeasurable f₀) (Real.exp (-1)) ?_
      filter_upwards [Lp.coeFn_smul (Real.exp (-1)) g₀,
        coeFn_unitBallInitialDensity] with q hsm hq
      have hsm' : (f₀ : PhaseSpace 3 → ℝ) q = Real.exp (-1) * (g₀ : PhaseSpace 3 → ℝ) q := by
        change (Real.exp (-1) • g₀ : TransportL1 unitBall3 unitBall3) q = _
        rw [hsm, Pi.smul_apply, smul_eq_mul]
      have hq' : (g₀ : PhaseSpace 3 → ℝ) q =
          (unitBall3 ×ˢ unitBall3).indicator (fun _ : PhaseSpace 3 ↦ (1 : ℝ)) q := hq
      rw [hsm', hq', Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-1))]
      by_cases hmem : q ∈ unitBall3 ×ˢ unitBall3
      · simp [hmem]
      · simp [hmem, (Real.exp_pos (-1)).le]
    have _ : IsFiniteMeasure μ := by
      let _ := isFiniteMeasure_restrict_unitBall3
      change IsFiniteMeasure (phaseMeasure unitBall3 unitBall3)
      rw [phaseMeasure_def]
      infer_instance
    intro p
    exact ⟨hf_top.mono_exponent le_top, hg_top.mono_exponent le_top⟩
  have hC : ∀ s : ℝ, 0 ≤ s → (0 : ℝ) ≤ H s + 1 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp [H]
    · have hlog : 1 - s⁻¹ ≤ Real.log s := Real.one_sub_inv_le_log_of_pos hs_pos
      have hmul : s * (1 - s⁻¹) ≤ s * Real.log s := mul_le_mul_of_nonneg_left hlog hs
      have hsimp : s * (1 - s⁻¹) = s - 1 := by field_simp [hs_pos.ne']
      linarith [show H s = s * Real.log s - s from rfl]
  have hH_val : H (Real.exp (-1)) = -(2 * Real.exp (-1)) := by simp only [H, Real.log_exp]; ring
  let h₀ : TransportL1 unitBall3 unitBall3 := H (Real.exp (-1)) • g₀
  have hh₀ : aePerspectivePhi μ H hH (KoetheFunctionSpace.toAEEqFun (μ := μ) f₀)
      (KoetheFunctionSpace.toAEEqFun (μ := μ) g₀) = toERealAEEqFun μ h₀ := by
    rw [AEEqFun.ext_iff]
    filter_upwards [coeFn_aePerspectivePhi_of_nonneg μ H hH
        ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mpr hf₀_nn)
        ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mpr hg₀_nn),
      coeFn_toERealAEEqFun μ h₀, hg₀_pos, Lp.coeFn_smul (Real.exp (-1)) g₀,
      Lp.coeFn_smul (H (Real.exp (-1))) g₀] with p hphi hh₀p hgp hsm1 hsm2
    rw [hphi, hh₀p]
    have hf_eq : (KoetheFunctionSpace.toAEEqFun (μ := μ) f₀ p : ℝ) = Real.exp (-1) * g₀ p := by
      change f₀ p = Real.exp (-1) * g₀ p
      rw [show f₀ = Real.exp (-1) • g₀ from rfl, hsm1, Pi.smul_apply, smul_eq_mul]
    have hg_eq : (KoetheFunctionSpace.toAEEqFun (μ := μ) g₀ p : ℝ) = g₀ p := rfl
    have hh_eq : (KoetheFunctionSpace.toAEEqFun (μ := μ) h₀ p : ℝ) =
        H (Real.exp (-1)) * g₀ p := by
      change h₀ p = H (Real.exp (-1)) * g₀ p
      rw [show h₀ = H (Real.exp (-1)) • g₀ from rfl, hsm2, Pi.smul_apply, smul_eq_mul]
    rw [hf_eq, hg_eq, hh_eq, perspectivePhi_mul_nonneg hgp, mul_comm]
  refine ⟨unitBall3, unitBall3, isOpen_unitBall3, unitBallIsotropicScattering, H, hH, 1, f₀, g₀,
    isBounded_unitBall3, frontier_unitBall3, unitBallIsotropicScattering_nonneg,
    unitBallIsotropicScattering_integral_eq, hf₀_nn, hg₀_nn, hfg_ne, hmemLp_all, hC,
    fun _ ht ↦ unitBall_isotropic_strict_pos ht, ⟨h₀, hh₀⟩, ?_⟩
  intro t ht
  let T := neutronTransportSemigroup unitBall3 unitBall3 isOpen_unitBall3
    unitBallIsotropicScattering 1
  have hTg_pos : ∀ᵐ p ∂μ, 0 < T.realOperator t g₀ p := unitBall_isotropic_strict_pos ht.le
  have hTf : T.realOperator t f₀ = Real.exp (-1) • T.realOperator t g₀ := by
    dsimp only [f₀]; rw [map_smul]
  rw [hTf, relativeEntropyReal_smul_eq μ hH (Real.exp_pos (-1)).le hg₀_pos,
    relativeEntropyReal_smul_eq μ hH (Real.exp_pos (-1)).le hTg_pos,
    EReal.coe_lt_coe_iff, hH_val]
  have hmass_drop : ∫ p, T.realOperator t g₀ p ∂μ < ∫ p, g₀ p ∂μ :=
    unitBall_isotropic_strict_mass_loss ht
  have hcoef_neg : -(2 * Real.exp (-1)) < 0 := by have := Real.exp_pos (-1); linarith
  exact mul_lt_mul_of_neg_left hmass_drop hcoef_neg

/-- **Joint non-vacuity witness for Section 3.2**: combines the 3D unit-ball boundary-escape
witness, strict mass loss, and Proposition 3.1 monotonicity for the nonnegative convex entropy
`H(s) = (s - 1)²` on `(B₁(0) × B₁(0))` with pure absorption `σ = 1`. -/
theorem transport_gre_nonvacuity_witness :
    ∃ (H : ℝ → ℝ) (hH : ConvexOn ℝ (Set.Ici 0) H),
      (∀ s : ℝ, 0 ≤ s → 0 ≤ H s) ∧
      0 ≤ unitBallInitialDensity ∧
      (0 < ∫ p, unitBallInitialDensity p ∂phaseMeasure unitBall3 unitBall3) ∧
      (∫ p, (neutronTransportSemigroup unitBall3 unitBall3 isOpen_unitBall3 0 1).realOperator 4
          unitBallInitialDensity p ∂phaseMeasure unitBall3 unitBall3 <
        ∫ p, unitBallInitialDensity p ∂phaseMeasure unitBall3 unitBall3) ∧
      AntitoneOn
        (fun t : ℝ ↦ relativeEntropyReal (phaseMeasure unitBall3 unitBall3) H hH
          ((neutronTransportSemigroup unitBall3 unitBall3 isOpen_unitBall3 0 1).realOperator t
            ((2 : ℝ) • unitBallInitialDensity))
          ((neutronTransportSemigroup unitBall3 unitBall3 isOpen_unitBall3 0 1).realOperator t
            unitBallInitialDensity))
        (Set.Ici 0) := by
  let H : ℝ → ℝ := fun s ↦ (s - 1) ^ 2
  have hH : ConvexOn ℝ (Set.Ici 0) H := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [H, smul_eq_mul]
    have heq : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by
      calc a * x + b * y - 1 = a * x + b * y - (a + b) := by rw [hab]
        _ = a * (x - 1) + b * (y - 1) := by ring
    rw [heq]
    have hsq := (even_two.convexOn_pow (𝕜 := ℝ)).2 (Set.mem_univ (x - 1))
      (Set.mem_univ (y - 1)) ha hb hab
    simpa only [smul_eq_mul] using hsq
  refine ⟨H, hH, fun s _ ↦ sq_nonneg _, unitBall_initial_pos.1, unitBall_initial_pos.2,
    unitBall_strict_mass_loss zero_le_one, ?_⟩
  exact transport_relativeEntropy_antitoneOn unitBall3 unitBall3 isOpen_unitBall3 0
    (fun g hg ↦ by simpa only [zero_apply] using le_rfl)
    (fun g hg ↦ by
      refine integral_mono_ae
        (memLp_one_iff_integrable.mp (Lp.memLp ((0 : Lp ℝ 1 (volume.restrict unitBall3) →L[ℝ]
          Lp ℝ 1 (volume.restrict unitBall3)) g)))
        (memLp_one_iff_integrable.mp (Lp.memLp g)) ?_
      filter_upwards [(Lp.coeFn_le 0 g).mpr hg, Lp.coeFn_zero ℝ 1 (volume.restrict unitBall3),
        (Lp.coeFn_le 0 ((0 : Lp ℝ 1 (volume.restrict unitBall3) →L[ℝ]
          Lp ℝ 1 (volume.restrict unitBall3)) g)).mpr le_rfl] with v hv h0 hz0
      rw [zero_apply] at hz0 ⊢
      rw [h0, Pi.zero_apply] at hv ⊢
      exact hv)
    zero_le_one (ConvexOn.isConvexERealOnIciZero hH)
    (fun s _ ↦ EReal.coe_le_coe_iff.mpr (sq_nonneg (s - 1)))
    (smul_nonneg (by norm_num) unitBall_initial_pos.1) unitBall_initial_pos.1

/-- **Literal quotient-integral counterexample to unshifted Proposition 3.1
(`GREArXiv.tex:254-269`, see `README.md`, `## Formalization Notes`)**:
under the exact standing assumptions of Section 3.2 (bounded smooth `Ω = B₁(0) ⊂ ℝ³`,
`V = B₁(0)`, positive conservative `K`, `σ = 1`, convex `H` bounded below by `-C`,
`f₀, g₀ ∈ L^p(Ω × V)` for all `p`, `f₀ ≠ g₀`, `g₀ > 0` a.e., `T_t g₀ > 0` a.e. for all `t ≥ 0`,
and `p ↦ g₀ p * H (f₀ p / g₀ p)` Bochner integrable), the evolved integrand
`p ↦ T_t g₀ p * H (T_t f₀ p / T_t g₀ p)` is Bochner integrable yet its unshifted Bochner integral
strictly increases for every `t > 0`. -/
theorem transport_boltzmann_mul_entropy_strict_increase_counterexample :
    ∃ (Ω V : Set (EuclideanSpace ℝ (Fin 3))) (hΩ : IsOpen Ω)
      (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V))
      (H : ℝ → ℝ) (_hH : ConvexOn ℝ (Set.Ici 0) H) (C : ℝ)
      (f₀ g₀ : TransportL1 Ω V),
      Bornology.IsBounded Ω ∧ frontier Ω = sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      (∀ g : Lp ℝ 1 (volume.restrict V), 0 ≤ g → 0 ≤ K g) ∧
      (∀ g : Lp ℝ 1 (volume.restrict V),
        ∫ v, K g v ∂volume.restrict V = ∫ v, g v ∂volume.restrict V) ∧
      0 ≤ f₀ ∧ 0 ≤ g₀ ∧ f₀ ≠ g₀ ∧
      (∀ p : ℝ≥0∞, MemLp (f₀ : PhaseSpace 3 → ℝ) p (phaseMeasure Ω V) ∧
        MemLp (g₀ : PhaseSpace 3 → ℝ) p (phaseMeasure Ω V)) ∧
      (∀ s : ℝ, 0 ≤ s → (0 : ℝ) ≤ H s + C) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ᵐ p ∂phaseMeasure Ω V,
        0 < (neutronTransportSemigroup Ω V hΩ K 1).realOperator t g₀ p) ∧
      Integrable (fun p ↦ g₀ p * H (f₀ p / g₀ p)) (phaseMeasure Ω V) ∧
      ∀ {t : ℝ}, 0 < t →
        let T := neutronTransportSemigroup Ω V hΩ K 1
        Integrable
          (fun p ↦ T.realOperator t g₀ p * H (T.realOperator t f₀ p / T.realOperator t g₀ p))
          (phaseMeasure Ω V) ∧
        ∫ p, g₀ p * H (f₀ p / g₀ p) ∂phaseMeasure Ω V <
          ∫ p, T.realOperator t g₀ p * H (T.realOperator t f₀ p / T.realOperator t g₀ p)
            ∂phaseMeasure Ω V := by
  obtain ⟨Ω, V, hΩ, K, H, hH, C, f₀, g₀, hbdd, hfront, hK_pos, hK_eq, hf₀, hg₀, hne, hmemLp,
    hC, hTg_pos, ⟨h₀, hh₀⟩, hlt⟩ := transport_boltzmann_entropy_strict_increase_counterexample
  let μ := phaseMeasure Ω V
  let T := neutronTransportSemigroup Ω V hΩ K 1
  have hg₀_pos : ∀ᵐ p ∂μ, 0 < g₀ p := by
    have h0 := hTg_pos 0 le_rfl
    rwa [T.realOperator_zero_apply] at h0
  have hint₀ : Integrable (fun p ↦ g₀ p * H (f₀ p / g₀ p)) μ := by
    refine (memLp_one_iff_integrable.mp (Lp.memLp h₀)).congr ?_
    have hto := toReal_coeFn_aePerspectivePhi_eq_mul_div μ H hH
      ((KoetheFunctionSpace.toAEEqFun_nonneg (μ := μ)).mpr hf₀) hg₀_pos
    filter_upwards [hto, AEEqFun.ext_iff.mp hh₀, coeFn_toERealAEEqFun μ h₀] with p hp hheq hh0
    have h1 : ((aePerspectivePhi μ H hH (KoetheFunctionSpace.toAEEqFun (μ := μ) f₀)
        (KoetheFunctionSpace.toAEEqFun (μ := μ) g₀) : PhaseSpace 3 → EReal) p).toReal =
        h₀ p := by
      rw [hheq, hh0]; exact EReal.toReal_coe (h₀ p)
    exact h1.symm.trans hp
  refine ⟨Ω, V, hΩ, K, H, hH, C, f₀, g₀, hbdd, hfront, hK_pos, hK_eq, hf₀, hg₀, hne, hmemLp,
    hC, hTg_pos, hint₀, fun {t} ht ↦ ?_⟩
  have hint_t : Integrable
      (fun p ↦ T.realOperator t g₀ p * H (T.realOperator t f₀ p / T.realOperator t g₀ p)) μ :=
    (transport_mul_entropy_integrable_and_shifted_le Ω V hΩ K hK_pos
      (fun g _ ↦ (hK_eq g).le) zero_le_one hH hC hf₀ hg₀_pos hTg_pos hint₀ ht.le).1
  refine ⟨hint_t, ?_⟩
  have hlt_t := hlt ht
  have hf_t_nn : 0 ≤ T.realOperator t f₀ :=
    neutronTransportSemigroup_nonneg Ω V hΩ K hK_pos zero_le_one ht.le hf₀
  rw [relativeEntropyReal_eq_integral_mul_div μ hH hf₀ hg₀_pos hint₀,
    relativeEntropyReal_eq_integral_mul_div μ hH hf_t_nn (hTg_pos t ht.le) hint_t,
    EReal.coe_lt_coe_iff] at hlt_t
  exact hlt_t

/-- **Joint non-vacuity witness for literal quotient Proposition 3.1**: on `B₁(0) × B₁(0)` with
conservative isotropic scattering `K = unitBallIsotropicScattering` and `σ = 1`, `T_t g₀ > 0` a.e.
for all `t ≥ 0`, strict mass loss occurs for every `t > 0`, `g₀ H(f₀ / g₀) ∈ L¹`, and the literal
quotient relative entropy `t ↦ ∫ (T_t g₀) H(T_t f₀ / T_t g₀)` is antitone on `[0, ∞)` for
`H(s) = (s - 1)²`. -/
theorem transport_mul_entropy_nonvacuity_witness :
    ∃ (H : ℝ → ℝ) (_hH : ConvexOn ℝ (Set.Ici 0) H),
      (∀ s : ℝ, 0 ≤ s → 0 ≤ H s) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ᵐ p ∂phaseMeasure unitBall3 unitBall3,
        0 < (neutronTransportSemigroup unitBall3 unitBall3 isOpen_unitBall3
          unitBallIsotropicScattering 1).realOperator t unitBallInitialDensity p) ∧
      (∀ t : ℝ, 0 < t →
        ∫ p, (neutronTransportSemigroup unitBall3 unitBall3 isOpen_unitBall3
          unitBallIsotropicScattering 1).realOperator t unitBallInitialDensity p
            ∂phaseMeasure unitBall3 unitBall3 <
          ∫ p, unitBallInitialDensity p ∂phaseMeasure unitBall3 unitBall3) ∧
      AntitoneOn
        (fun t : ℝ ↦
          let T := neutronTransportSemigroup unitBall3 unitBall3 isOpen_unitBall3
            unitBallIsotropicScattering 1
          ∫ p, T.realOperator t unitBallInitialDensity p *
            H (T.realOperator t ((2 : ℝ) • unitBallInitialDensity) p /
              T.realOperator t unitBallInitialDensity p) ∂phaseMeasure unitBall3 unitBall3)
        (Set.Ici 0) := by
  let H : ℝ → ℝ := fun s ↦ (s - 1) ^ 2
  have hH : ConvexOn ℝ (Set.Ici 0) H := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [H, smul_eq_mul]
    have heq : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by
      calc a * x + b * y - 1 = a * x + b * y - (a + b) := by rw [hab]
        _ = a * (x - 1) + b * (y - 1) := by ring
    rw [heq]
    have hsq := (even_two.convexOn_pow (𝕜 := ℝ)).2 (Set.mem_univ (x - 1))
      (Set.mem_univ (y - 1)) ha hb hab
    simpa only [smul_eq_mul] using hsq
  let μ := phaseMeasure unitBall3 unitBall3
  have hg₀_pos : ∀ᵐ p ∂μ, 0 < unitBallInitialDensity p := by
    have h0 := unitBall_isotropic_strict_pos le_rfl
    rwa [(neutronTransportSemigroup unitBall3 unitBall3 isOpen_unitBall3
      unitBallIsotropicScattering 1).realOperator_zero_apply] at h0
  have hint₀ : Integrable
      (fun p ↦ unitBallInitialDensity p *
        H (((2 : ℝ) • unitBallInitialDensity) p / unitBallInitialDensity p)) μ := by
    refine (memLp_one_iff_integrable.mp (Lp.memLp unitBallInitialDensity)).congr ?_
    filter_upwards [hg₀_pos, Lp.coeFn_smul (2 : ℝ) unitBallInitialDensity] with p hp hsmul
    have h2 : (((2 : ℝ) • unitBallInitialDensity : TransportL1 unitBall3 unitBall3) :
        PhaseSpace 3 → ℝ) p = 2 * unitBallInitialDensity p := by
      rw [hsmul, Pi.smul_apply, smul_eq_mul]
    rw [h2, mul_div_cancel_right₀ _ hp.ne']
    norm_num [H]
  refine ⟨H, hH, fun s _ ↦ sq_nonneg _, fun _ ht ↦ unitBall_isotropic_strict_pos ht,
    fun _ ht ↦ unitBall_isotropic_strict_mass_loss ht, ?_⟩
  exact transport_mul_entropy_antitoneOn unitBall3 unitBall3 isOpen_unitBall3
    unitBallIsotropicScattering unitBallIsotropicScattering_nonneg
    (fun g _ ↦ (unitBallIsotropicScattering_integral_eq g).le)
    zero_le_one hH (fun s _ ↦ sq_nonneg _)
    (smul_nonneg (by norm_num) unitBall_initial_pos.1) hg₀_pos
    (fun _ ht ↦ unitBall_isotropic_strict_pos ht) hint₀

/-- **Direct negation of Proposition 3.1 (`GREArXiv.tex:267-269`, see `README.md`,
`## Refuted Key Results`)**: there exist a bounded smooth domain `Ω = B₁(0) ⊂ ℝ³`,
velocity set `V = B₁(0)`, conservative positive velocity scattering `K`, convex `H` bounded below
by `-C` (`H(s) = s log s - s`, `C = 1`), distinct nonnegative initial densities `f₀ ≠ g₀` in
`L^p(Ω × V)` for all `p`, and mild solutions `f, g` of the neutron transport Cauchy problem
(`σ = 1`) with `g t > 0` a.e. for all `t ≥ 0` and integrable relative entropy for `t ≥ 0` such
that `t ↦ ∫ p, g t p * H (f t p / g t p) ∂phaseMeasure Ω V` is **not** antitone on `[0, ∞)`. -/
theorem transport_boltzmann_mul_entropy_not_antitoneOn :
    ∃ (Ω V : Set (EuclideanSpace ℝ (Fin 3))) (hΩ : IsOpen Ω)
      (K : Lp ℝ 1 (volume.restrict V) →L[ℝ] Lp ℝ 1 (volume.restrict V))
      (H : ℝ → ℝ) (_hH : ConvexOn ℝ (Set.Ici 0) H) (C : ℝ)
      (f₀ g₀ : TransportL1 Ω V) (f g : ℝ → TransportL1 Ω V),
      Bornology.IsBounded Ω ∧ frontier Ω = sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      (∀ g, 0 ≤ g → 0 ≤ K g) ∧
      (∀ g, ∫ v, K g v ∂volume.restrict V = ∫ v, g v ∂volume.restrict V) ∧
      0 ≤ f₀ ∧ 0 ≤ g₀ ∧ f₀ ≠ g₀ ∧
      (∀ p : ℝ≥0∞, MemLp (f₀ : PhaseSpace 3 → ℝ) p (phaseMeasure Ω V) ∧
        MemLp (g₀ : PhaseSpace 3 → ℝ) p (phaseMeasure Ω V)) ∧
      (∀ s : ℝ, 0 ≤ s → 0 ≤ H s + C) ∧
      TauCeti.Semigroups.IsMildSolution
        ((transportPerturbation Ω V K 1 : TransportL1 Ω V →ₗ[ℝ] TransportL1 Ω V) +ᵥ
          (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.generator)
        f₀ f ∧
      TauCeti.Semigroups.IsMildSolution
        ((transportPerturbation Ω V K 1 : TransportL1 Ω V →ₗ[ℝ] TransportL1 Ω V) +ᵥ
          (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.generator)
        g₀ g ∧
      (∀ t : ℝ, 0 ≤ t → ∀ᵐ p ∂phaseMeasure Ω V, 0 < g t p) ∧
      Integrable (fun p ↦ g₀ p * H (f₀ p / g₀ p)) (phaseMeasure Ω V) ∧
      (∀ {t : ℝ}, 0 < t →
        Integrable (fun p ↦ g t p * H (f t p / g t p)) (phaseMeasure Ω V)) ∧
      ¬ AntitoneOn
        (fun t : ℝ ↦ ∫ p, g t p * H (f t p / g t p) ∂phaseMeasure Ω V) (Set.Ici 0) := by
  obtain ⟨Ω, V, hΩ, K, H, hH, C, f₀, g₀, hbdd, hfront, hK_pos, hK_eq, hf₀, hg₀, hne, hmemLp,
    hC, hTg_pos, hint₀, hlt⟩ := transport_boltzmann_mul_entropy_strict_increase_counterexample
  let T := neutronTransportSemigroup Ω V hΩ K 1
  let f : ℝ → TransportL1 Ω V := fun t ↦ T.realOperator t f₀
  let g : ℝ → TransportL1 Ω V := fun t ↦ T.realOperator t g₀
  have hgen : T.generator =
      (transportPerturbation Ω V K 1 : TransportL1 Ω V →ₗ[ℝ] TransportL1 Ω V) +ᵥ
        (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.generator :=
    neutronTransportSemigroup_generator Ω V hΩ K zero_le_one
  have hf_mild : TauCeti.Semigroups.IsMildSolution
      ((transportPerturbation Ω V K 1 : TransportL1 Ω V →ₗ[ℝ] TransportL1 Ω V) +ᵥ
        (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.generator)
      f₀ f := by
    rw [← hgen]
    exact isMildSolution_neutronTransportSemigroup Ω V hΩ K 1 f₀
  have hg_mild : TauCeti.Semigroups.IsMildSolution
      ((transportPerturbation Ω V K 1 : TransportL1 Ω V →ₗ[ℝ] TransportL1 Ω V) +ᵥ
        (freeStreamSemigroup Ω V hΩ).toStronglyContinuousSemigroup.generator)
      g₀ g := by
    rw [← hgen]
    exact isMildSolution_neutronTransportSemigroup Ω V hΩ K 1 g₀
  refine ⟨Ω, V, hΩ, K, H, hH, C, f₀, g₀, f, g, hbdd, hfront, hK_pos, hK_eq, hf₀, hg₀, hne,
    hmemLp, hC, hf_mild, hg_mild, hTg_pos, hint₀, fun {t} ht ↦ (hlt ht).1, fun hanti ↦ ?_⟩
  have hle := hanti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
    (show (1 : ℝ) ∈ Set.Ici 0 from zero_le_one) zero_le_one
  dsimp only [f, g] at hle
  simp only [T.realOperator_zero_apply] at hle
  exact not_lt_of_ge hle (hlt zero_lt_one).2

end Concrete3DWitnesses

end Papers.arxiv_2206_12249
end
