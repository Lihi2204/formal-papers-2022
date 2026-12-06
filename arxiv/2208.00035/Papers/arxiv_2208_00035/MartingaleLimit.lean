module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Taylor Jones, "Box-counting
   dimension and differentiability of box-like statistically self-affine functions",
   arXiv:2208.00035v1, https://arxiv.org/abs/2208.00035v1, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126909. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Convergence
public import Papers.arxiv_2208_00035.ScaleApproximation

import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration

/-!
# Positive Martingale Limit and Almost-Sure Scale-Sum Sandwich

Building on `Papers.«arxiv-2208.00035».ScaleApproximation`, this module establishes uniform
integrability of `levelSum` from its uniform $L^2$ bound, $L^1$ and almost-sure convergence to
`martingaleLimit`, almost-sure strict positivity of `martingaleLimit` via boundary-branch
independence, and the almost-sure eventual positive sandwich $0 < M < X_n < N$ (`arXiv:2208.00035`).

## Main declarations

* `Papers.«arxiv-2208.00035».martingaleLimit`,
  `Papers.«arxiv-2208.00035».uniformIntegrable_levelSum`,
  `Papers.«arxiv-2208.00035».ae_tendsto_martingaleLimit`,
  `Papers.«arxiv-2208.00035».tendsto_eLpNorm_one_martingaleLimit`,
  `Papers.«arxiv-2208.00035».integral_martingaleLimit`,
  `Papers.«arxiv-2208.00035».ae_pos_martingaleLimit`: $L^1$/a.s. convergence and almost-sure
  positivity of the martingale limit.
* `Papers.«arxiv-2208.00035».ae_tendsto_scaleSum_sub_levelSum`,
  `Papers.«arxiv-2208.00035».ae_tendsto_scaleSum_sub_condScaleSum`,
  `Papers.«arxiv-2208.00035».ae_exists_pos_tendsto_scaleSum`,
  `Papers.«arxiv-2208.00035».ae_exists_pos_sandwich_scaleSum`: almost-sure convergence of $X_n$ to
  a positive limit and eventual positive two-sided sandwich $M < X_n < N$.

## Source correspondence

* `random-self-affine-functions.tex` (`arXiv:2208.00035`):
  - Proof of `\label{box thm}` and `\label{eq:Z-sandwich}` (lines 1045--1057):
    `martingaleLimit`, `uniformIntegrable_levelSum`, `ae_tendsto_martingaleLimit`,
    `integral_martingaleLimit`, `ae_pos_martingaleLimit`, `ae_tendsto_scaleSum_sub_levelSum`,
    `ae_tendsto_scaleSum_sub_condScaleSum`, `ae_exists_pos_tendsto_scaleSum`,
    `ae_exists_pos_sandwich_scaleSum`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped MeasureTheory ProbabilityTheory Topology ENNReal

namespace Papers.arxiv_2208_00035

open ProbabilityTheory

/-! ### Martingale convergence, almost-sure positivity, and positive sandwich -/

section MartingaleLimit

variable {m : ℕ} {Θ : Type*} [mΘ : MeasurableSpace Θ]

/-- Limiting random variable $Y = \lim_{n \to \infty} \sum_{w \in \mathcal{I}_n} t_w$ of the
level-sum martingale. -/
noncomputable def martingaleLimit (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) : Θ → ℝ :=
  (levelFiltration Y).limitProcess (levelSum P μ Y) μ

theorem martingaleLimit_def (P : UnitPartition m) (μ : Measure Θ)
    (Y : List (Fin m) → Θ → Fin (m - 1) → ℝ) :
    martingaleLimit P μ Y = (levelFiltration Y).limitProcess (levelSum P μ Y) μ := rfl

private lemma memLp_two_levelSum_bound (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    ∃ R : NNReal, ∀ n : ℕ, eLpNorm (levelSum P μ Y n) 2 μ ≤ R := by
  obtain ⟨B, hB⟩ := exists_bound_integral_sq_levelSum (μ := μ) (Y := Y) P
  let R : NNReal := Real.toNNReal (Real.sqrt B)
  refine ⟨R, fun n ↦ ?_⟩
  have hmem2 : MemLp (levelSum P μ Y n) 2 μ :=
    (memLp_two_iff_integrable_sq
      ((stronglyMeasurable_levelSum P μ (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))
        n).mono ((levelFiltration Y).le n)).aestronglyMeasurable).mpr (integrable_levelSum_sq P n)
  rw [hmem2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hsq_le : (∫ θ, levelSum P μ Y n θ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ ≤ (R : ℝ) := by
    have hsqrt : (∫ θ, levelSum P μ Y n θ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ =
        Real.sqrt (∫ θ, levelSum P μ Y n θ ^ 2 ∂μ) := by
      rw [Real.sqrt_eq_rpow]; congr 1; norm_num
    rw [hsqrt, Real.coe_toNNReal _ (Real.sqrt_nonneg B)]
    exact Real.sqrt_le_sqrt (hB n)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hsq_le

/-- Uniform integrability of `levelSum P μ Y` in $L^1(\mu)$, deduced from its uniform $L^2$ bound.
-/
theorem uniformIntegrable_levelSum (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    UniformIntegrable (levelSum P μ Y) 1 μ := by
  obtain ⟨R, hR⟩ := memLp_two_levelSum_bound (μ := μ) (Y := Y) P
  have hmeas_str : ∀ n : ℕ, StronglyMeasurable (levelSum P μ Y n) := fun n ↦
    (stronglyMeasurable_levelSum P μ (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))
      n).mono ((levelFiltration Y).le n)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (levelSum P μ Y n) μ := fun n ↦
    (hmeas_str n).aestronglyMeasurable
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top hmeas fun ε hε ↦ ?_
  by_cases hε_top : ε = ⊤
  · exact ⟨0, fun n ↦ by simp [hε_top]⟩
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  let c : ℝ := max (R : ℝ) 1 ^ 2 / ε.toReal + 1
  have hc_pos : 0 < c := by positivity
  let C : NNReal := Real.toNNReal c
  refine ⟨C, fun n ↦ ?_⟩
  let s : Set Θ := {θ | C ≤ ‖levelSum P μ Y n θ‖₊}
  have hs_meas : MeasurableSet s :=
    measurableSet_le (f := fun _ ↦ C) (g := fun θ ↦ ‖levelSum P μ Y n θ‖₊)
      measurable_const (hmeas_str n).measurable.nnNorm
  have hcs_ind : eLpNorm (s.indicator (levelSum P μ Y n)) 1 μ ≤
      eLpNorm (levelSum P μ Y n) 2 μ * μ s ^ (1 / 2 : ℝ) := by
    have h1 : eLpNorm (levelSum P μ Y n) 1 (μ.restrict s) ≤
        eLpNorm (levelSum P μ Y n) 2 (μ.restrict s) * (μ.restrict s Set.univ) ^ (1 / 2 : ℝ) := by
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := μ.restrict s) (f := levelSum P μ Y n) (p := 1) (q := 2) (by norm_num)
        (hmeas n).restrict
      have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
      rwa [hexp] at h
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs_meas.nullMeasurableSet,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure _ Measure.restrict_le_self)
      (by positivity))
  have hmarkov : μ s ≤ ENNReal.ofReal ((R : ℝ) ^ 2 / c ^ 2) := by
    have hs_eq : s = {θ | c ≤ ‖levelSum P μ Y n θ‖} := by
      ext θ
      change (C : ℝ) ≤ (‖levelSum P μ Y n θ‖₊ : ℝ) ↔ c ≤ ‖levelSum P μ Y n θ‖
      rw [Real.coe_toNNReal c hc_pos.le]; rfl
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun θ ↦ sq_nonneg (levelSum P μ Y n θ))
      (integrable_levelSum_sq P n) (c ^ 2)
    have hint_le : ∫ θ, levelSum P μ Y n θ ^ 2 ∂μ ≤ (R : ℝ) ^ 2 := by
      have hmem2 : MemLp (levelSum P μ Y n) 2 μ :=
        (memLp_two_iff_integrable_sq (hmeas n)).mpr (integrable_levelSum_sq P n)
      have h2 := hR n
      rw [hmem2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top] at h2
      simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs] at h2
      have hr : (∫ θ, levelSum P μ Y n θ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ ≤ (R : ℝ) := by
        have h2' : ENNReal.ofReal ((∫ θ, levelSum P μ Y n θ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹) ≤
            ENNReal.ofReal (R : ℝ) := by simpa [ENNReal.ofReal_coe_nnreal] using h2
        exact (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg R)).mp h2'
      have hsq := pow_le_pow_left₀ (by positivity) hr 2
      rwa [← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
        inv_mul_cancel₀ (by norm_num), Real.rpow_one] at hsq
    have hsub : s ⊆ {θ | c ^ 2 ≤ levelSum P μ Y n θ ^ 2} := by
      intro θ hθ
      rw [hs_eq, Set.mem_ofPred_eq, Real.norm_eq_abs] at hθ
      rw [Set.mem_ofPred_eq, ← sq_abs (levelSum P μ Y n θ)]
      exact pow_le_pow_left₀ hc_pos.le hθ 2
    have hμ_le : μ.real s ≤ (R : ℝ) ^ 2 / c ^ 2 :=
      (measureReal_mono hsub).trans ((le_div_iff₀' (sq_pos_of_pos hc_pos)).mpr (hmk.trans hint_le))
    rw [← ofReal_measureReal (measure_ne_top μ s)]
    exact ENNReal.ofReal_le_ofReal hμ_le
  have hfin : (R : ℝ≥0∞) * (ENNReal.ofReal ((R : ℝ) ^ 2 / c ^ 2)) ^ (1 / 2 : ℝ) ≤ ε := by
    have hle_ofReal :
        (R : ℝ≥0∞) * (ENNReal.ofReal ((R : ℝ) ^ 2 / c ^ 2)) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal ((R : ℝ) * Real.sqrt ((R : ℝ) ^ 2 / c ^ 2)) := by
      have hrpow : ENNReal.ofReal (((R : ℝ) ^ 2 / c ^ 2) ^ (1 / 2 : ℝ)) =
          (ENNReal.ofReal ((R : ℝ) ^ 2 / c ^ 2)) ^ (1 / 2 : ℝ) :=
        (ENNReal.ofReal_rpow_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)).symm
      rw [← hrpow, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg R),
        Real.sqrt_eq_rpow]
    rw [hle_ofReal, ← ENNReal.ofReal_toReal hε_top]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsqrt : Real.sqrt ((R : ℝ) ^ 2 / c ^ 2) = (R : ℝ) / c := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg _), Real.sqrt_sq hc_pos.le]
    rw [hsqrt, ← mul_div_assoc, ← sq]
    calc (R : ℝ) ^ 2 / c
        ≤ (R : ℝ) ^ 2 / (max (R : ℝ) 1 ^ 2 / ε.toReal + 1) := le_rfl
      _ ≤ max (R : ℝ) 1 ^ 2 / (max (R : ℝ) 1 ^ 2 / ε.toReal) := by
          have hm1 : 0 < max (R : ℝ) 1 ^ 2 := by positivity
          have hd1 : 0 < max (R : ℝ) 1 ^ 2 / ε.toReal := div_pos hm1 hε_pos
          have hnum : (R : ℝ) ^ 2 ≤ max (R : ℝ) 1 ^ 2 :=
            pow_le_pow_left₀ (NNReal.coe_nonneg R) (le_max_left _ _) 2
          exact div_le_div₀ (by positivity) hnum hd1 (by linarith)
      _ = ε.toReal := by field_simp [hε_pos.ne']
  exact hcs_ind.trans ((mul_le_mul' (hR n) (ENNReal.rpow_le_rpow hmarkov (by norm_num))).trans hfin)

/-- Almost-sure convergence of `levelSum P μ Y n` to `martingaleLimit P μ Y`. -/
theorem ae_tendsto_martingaleLimit (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    ∀ᵐ θ ∂μ, Tendsto (fun n ↦ levelSum P μ Y n θ) atTop (𝓝 (martingaleLimit P μ Y θ)) :=
  (martingale_levelSum P).submartingale.ae_tendsto_limitProcess_of_uniformIntegrable
    (uniformIntegrable_levelSum P)

/-- $L^1$ convergence of `levelSum P μ Y n` to `martingaleLimit P μ Y`. -/
theorem tendsto_eLpNorm_one_martingaleLimit (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    Tendsto (fun n ↦ eLpNorm (levelSum P μ Y n - martingaleLimit P μ Y) 1 μ) atTop (𝓝 0) :=
  (martingale_levelSum P).submartingale.tendsto_eLpNorm_one_limitProcess
    (uniformIntegrable_levelSum P)

/-- Integrability of `martingaleLimit P μ Y`. -/
theorem integrable_martingaleLimit (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    Integrable (martingaleLimit P μ Y) μ := by
  have hL1 := tendsto_eLpNorm_one_martingaleLimit (μ := μ) (Y := Y) P
  obtain ⟨n, hn⟩ := (hL1.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have hmeas_lim : AEStronglyMeasurable (martingaleLimit P μ Y) μ :=
    (Filtration.stronglyMeasurable_limitProcess.mono
      (iSup_le (levelFiltration Y).le)).aestronglyMeasurable
  have hsub_meas : AEStronglyMeasurable (levelSum P μ Y n - martingaleLimit P μ Y) μ :=
    (integrable_levelSum P n).aestronglyMeasurable.sub hmeas_lim
  rw [eLpNorm_one_eq_lintegral_eNorm hsub_meas] at hn
  have hsub_int : Integrable (levelSum P μ Y n - martingaleLimit P μ Y) μ :=
    ⟨hsub_meas, hn⟩
  exact ((integrable_levelSum (μ := μ) (Y := Y) P n).sub hsub_int).congr
    (ae_of_all μ fun θ ↦ by simp)

/-- Expectation $\mathbb{E}[\lim_n Y_n] = \mathbb{E}[Y_0] = 1$. -/
theorem integral_martingaleLimit (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    ∫ θ, martingaleLimit P μ Y θ ∂μ = 1 := by
  have hL1 := tendsto_eLpNorm_one_martingaleLimit (μ := μ) (Y := Y) P
  have hint_m : ∀ n, Integrable (levelSum P μ Y n) μ := fun n ↦ integrable_levelSum P n
  have hint_lim : Integrable (martingaleLimit P μ Y) μ := integrable_martingaleLimit P
  have hL1' : Tendsto (fun n ↦ ∫⁻ θ, ‖(levelSum P μ Y n - martingaleLimit P μ Y) θ‖ₑ ∂μ)
      atTop (𝓝 0) := by
    refine hL1.congr fun n ↦ eLpNorm_one_eq_lintegral_eNorm ?_
    exact (hint_m n).aestronglyMeasurable.sub hint_lim.aestronglyMeasurable
  have h_tendsto_int :
      Tendsto (fun n ↦ ∫ θ, levelSum P μ Y n θ ∂μ) atTop (𝓝 (∫ θ, martingaleLimit P μ Y θ ∂μ)) :=
    tendsto_integral_of_L1 (martingaleLimit P μ Y) hint_lim.aestronglyMeasurable
      (Eventually.of_forall hint_m) hL1'
  have hconst : ∀ n : ℕ, ∫ θ, levelSum P μ Y n θ ∂μ = 1 := fun n ↦ by
    have hmg := martingale_levelSum (μ := μ) (Y := Y) P
    have hset := hmg.setIntegral_eq (i := 0) (j := n) (Nat.zero_le n) MeasurableSet.univ
    simp only [setIntegral_univ, levelSum_zero, integral_const, smul_eq_mul] at hset
    rw [← hset]; simp [measureReal_def]
  have h1 : Tendsto (fun n : ℕ ↦ ∫ θ, levelSum P μ Y n θ ∂μ) atTop (𝓝 1) := by
    simp [hconst]
  exact tendsto_nhds_unique h_tendsto_int h1

/-- Almost-sure nonnegativity of `martingaleLimit P μ Y`. -/
theorem ae_nonneg_martingaleLimit (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    ∀ᵐ θ ∂μ, 0 ≤ martingaleLimit P μ Y θ := by
  filter_upwards [ae_tendsto_martingaleLimit (μ := μ) (Y := Y) P] with θ hθ
  exact ge_of_tendsto hθ (Eventually.of_forall fun n ↦
    Finset.sum_nonneg fun w _ ↦ wordWeight_nonneg P μ Y w θ)

private lemma isStatSelfAffineProcess_cons {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsStatSelfAffineProcess μ Y] (k : Fin m) :
    IsStatSelfAffineProcess μ (fun w θ ↦ Y (k :: w) θ) where
  measurable w := IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) (k :: w)
  mem_Icc w θ i := IsStatSelfAffineProcess.mem_Icc (μ := μ) (k :: w) θ i
  iIndepFun := IsStatSelfAffineProcess.iIndepFun.precomp fun a b hab ↦ (List.cons.inj hab).2
  identDistrib w := (IsStatSelfAffineProcess.identDistrib (μ := μ) (Y := Y) (k :: w)).trans
    (IsStatSelfAffineProcess.identDistrib (μ := μ) (Y := Y) [k]).symm
  ae_not_endpoint i := by
    have hid := IsStatSelfAffineProcess.identDistrib (μ := μ) (Y := Y) [k]
    have hmset : MeasurableSet {v : Fin (m - 1) → ℝ | v i = 0 ∨ v i = 1} :=
      ((measurable_pi_apply i) (measurableSet_singleton 0)).union
        ((measurable_pi_apply i) (measurableSet_singleton 1))
    have hpre1 : {θ | Y [k] θ i = 0 ∨ Y [k] θ i = 1} =
        Y [k] ⁻¹' {v : Fin (m - 1) → ℝ | v i = 0 ∨ v i = 1} := rfl
    have hpre2 : {θ | Y [] θ i = 0 ∨ Y [] θ i = 1} =
        Y [] ⁻¹' {v : Fin (m - 1) → ℝ | v i = 0 ∨ v i = 1} := rfl
    rw [hpre1, hid.measure_mem_eq hmset, ← hpre2]
    exact IsStatSelfAffineProcess.ae_not_endpoint i

private lemma dimPressure_cons (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ}
    [IsStatSelfAffineProcess μ Y] (k : Fin m) (s : ℝ) :
    dimPressure P μ (fun w θ ↦ Y (k :: w) θ) s = dimPressure P μ Y s := by
  let ψ : (Fin (m - 1) → ℝ) → ℝ := fun v ↦
    ∑ i : Fin m, stepRatio (fun _ (x : Fin (m - 1) → ℝ) j ↦ x j) [] i v * P.len i ^ (s - 1)
  have hψ : Measurable ψ :=
    Finset.measurable_fun_sum _ fun i _ ↦ (measurable_stepRatio [] i measurable_id).mul_const _
  have hid := (IsStatSelfAffineProcess.identDistrib (μ := μ) (Y := Y) [k]).comp hψ
  have hL : ψ ∘ Y [k] = fun θ ↦
      ∑ i : Fin m, baseRatio (fun w θ ↦ Y (k :: w) θ) i θ * P.len i ^ (s - 1) := by
    ext θ; simp only [Function.comp_apply, ψ, baseRatio_def, stepRatio_def, stepSignedRatio_def,
      extCoord_def]
  have hR : ψ ∘ Y [] = fun θ ↦ ∑ i : Fin m, baseRatio Y i θ * P.len i ^ (s - 1) := by
    ext θ; simp only [Function.comp_apply, ψ, baseRatio_def, stepRatio_def, stepSignedRatio_def,
      extCoord_def]
  rw [dimPressure_def, dimPressure_def, ← hL]
  change ∫ θ, (ψ ∘ Y [k]) θ ∂μ = _
  rw [hid.integral_eq, hR]

private lemma boxDimExp_cons (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (k : Fin m) :
    boxDimExp P μ (fun w θ ↦ Y (k :: w) θ) = boxDimExp P μ Y := by
  have hk := isStatSelfAffineProcess_cons (μ := μ) (Y := Y) k
  refine (@eq_boxDimExp_of_dimPressure_eq_one m Θ mΘ P μ (fun w θ ↦ Y (k :: w) θ) _ hk
    (boxDimExp P μ Y) ?_).symm
  rw [dimPressure_cons P k]
  exact boxDimExp_spec P

private lemma wordWeight_cons (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (k : Fin m) (w : List (Fin m)) (θ : Θ) :
    wordWeight P μ Y (k :: w) θ =
      (baseRatio Y k θ * P.len k ^ (boxDimExp P μ Y - 1)) *
        wordWeight P μ (fun u θ' ↦ Y (k :: u) θ') w θ := by
  have hsplit : wordWeight P μ Y (k :: w) θ =
      wordWeight P μ Y [k] θ * relWordWeight P μ Y [k] w θ := by
    simpa using wordWeight_append_eq_mul_relWordWeight P μ Y [k] w θ
  rw [hsplit]
  have hw_k : wordWeight P μ Y [k] θ = baseRatio Y k θ * P.len k ^ (boxDimExp P μ Y - 1) := by
    rw [wordWeight_def, wordHeight_singleton, P.wordLen_singleton]
  have hrel : relWordWeight P μ Y [k] w θ =
      wordWeight P μ (fun u θ' ↦ Y (k :: u) θ') w θ := by
    rw [relWordWeight_def, wordWeight_def, boxDimExp_cons P k, wordHeight_eq_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have htake : w.take (j.1 + 1) = w.take j.1 ++ [w[j.1]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem j.2, Option.toList_some]
    rw [htake, wordRatio_append_singleton]; rfl
  rw [hw_k, hrel]

private lemma identDistrib_levelSum_cons (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] (k : Fin m) :
    IdentDistrib (fun θ (n : ℕ) ↦ levelSum P μ (fun u θ' ↦ Y (k :: u) θ') n θ)
      (fun θ (n : ℕ) ↦ levelSum P μ Y n θ) μ μ := by
  let Y' : List (Fin m) → Θ → Fin (m - 1) → ℝ := fun u θ ↦ Y (k :: u) θ
  have hk := isStatSelfAffineProcess_cons (μ := μ) (Y := Y) k
  have hid_coord : ∀ u : List (Fin m),
      IdentDistrib (fun θ ↦ Y (k :: u) θ) (fun θ ↦ Y u θ) μ μ := fun u ↦
    (IsStatSelfAffineProcess.identDistrib (μ := μ) (Y := Y) (k :: u)).trans
      (IsStatSelfAffineProcess.identDistrib (μ := μ) (Y := Y) u).symm
  have hid_pi : IdentDistrib (fun θ (u : List (Fin m)) ↦ Y (k :: u) θ)
      (fun θ (u : List (Fin m)) ↦ Y u θ) μ μ :=
    IdentDistrib.pi hid_coord hk.iIndepFun (IsStatSelfAffineProcess.iIndepFun (μ := μ) (Y := Y))
  let ψ : (List (Fin m) → Fin (m - 1) → ℝ) → (ℕ → ℝ) := fun f n ↦
    ∑ w ∈ wordsOfLength m n,
      (∏ j : Fin w.length,
        stepRatio (fun _ (x : Fin (m - 1) → ℝ) i ↦ x i) [] w[j.1] (f (w.take j.1))) *
        P.wordLen w ^ (boxDimExp P μ Y - 1)
  have hψ : Measurable ψ :=
    measurable_pi_iff.mpr fun n ↦ Finset.measurable_fun_sum _ fun w _ ↦
      Measurable.mul_const (Finset.measurable_fun_prod _ fun j _ ↦
        (measurable_stepRatio [] w[j.1] measurable_id).comp (measurable_pi_apply _)) _
  have hcomp := hid_pi.comp hψ
  have hstep_eval : ∀ (Z : List (Fin m) → Θ → Fin (m - 1) → ℝ) (w : List (Fin m)) (θ : Θ),
      wordHeight Z w θ =
        ∏ j : Fin w.length,
          stepRatio (fun _ (x : Fin (m - 1) → ℝ) i ↦ x i) [] w[j.1] (Z (w.take j.1) θ) := by
    intro Z w θ
    rw [wordHeight_eq_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have htake : w.take (j.1 + 1) = w.take j.1 ++ [w[j.1]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem j.2, Option.toList_some]
    rw [htake, wordRatio_append_singleton]
    simp only [stepRatio_def, stepSignedRatio_def, extCoord_def]
  have hL : ψ ∘ (fun θ u ↦ Y (k :: u) θ) = fun θ n ↦ levelSum P μ Y' n θ := by
    ext θ n
    simp only [Function.comp_apply, ψ, levelSum_def, wordWeight_def, boxDimExp_cons P k, Y']
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hstep_eval]
  have hR : ψ ∘ (fun θ u ↦ Y u θ) = fun θ n ↦ levelSum P μ Y n θ := by
    ext θ n
    simp only [Function.comp_apply, ψ, levelSum_def, wordWeight_def]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hstep_eval]
  rwa [hL, hR] at hcomp

/-- Almost-sure strict positivity of the martingale limit: $Y(\theta) > 0$ almost surely. -/
theorem ae_pos_martingaleLimit (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    ∀ᵐ θ ∂μ, 0 < martingaleLimit P μ Y θ := by
  let i₀ : Fin m := ⟨0, P.pos⟩
  let iLast : Fin m := ⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩
  have hne : i₀ ≠ iLast := by
    have hm2 : 2 ≤ m := P.two_le
    intro h; have hv := congrArg Fin.val h; change 0 = m - 1 at hv; omega
  let Yk : Fin m → List (Fin m) → Θ → Fin (m - 1) → ℝ := fun k u θ ↦ Y (k :: u) θ
  have hproc : ∀ k : Fin m, IsStatSelfAffineProcess μ (Yk k) :=
    fun k ↦ isStatSelfAffineProcess_cons (μ := μ) (Y := Y) k
  let Zk : Fin m → Θ → ℝ := fun k ↦ martingaleLimit P μ (Yk k)
  have hZ_tendsto : ∀ k : Fin m, ∀ᵐ θ ∂μ,
      Tendsto (fun n ↦ levelSum P μ (Yk k) n θ) atTop (𝓝 (Zk k θ)) := fun k ↦
    @ae_tendsto_martingaleLimit m Θ mΘ P μ (Yk k) _ (hproc k)
  have hZ_lim : ∀ᵐ θ ∂μ, Tendsto (fun n ↦ levelSum P μ Y n θ) atTop (𝓝 (martingaleLimit P μ Y θ)) :=
    ae_tendsto_martingaleLimit (μ := μ) (Y := Y) P
  have hbranch_ge : ∀ (n : ℕ) (θ : Θ),
      (baseRatio Y i₀ θ * P.len i₀ ^ (boxDimExp P μ Y - 1)) * levelSum P μ (Yk i₀) n θ +
      (baseRatio Y iLast θ * P.len iLast ^ (boxDimExp P μ Y - 1)) * levelSum P μ (Yk iLast) n θ ≤
      levelSum P μ Y (n + 1) θ := by
    intro n θ
    rw [levelSum_def]
    change _ ≤ ∑ u ∈ wordsOfLength m (n + 1), wordWeight P μ Y u θ
    rw [sum_wordsOfLength_succ_cons]
    have hsplit : ∀ k : Fin m,
        ∑ w ∈ wordsOfLength m n, wordWeight P μ Y (k :: w) θ =
          (baseRatio Y k θ * P.len k ^ (boxDimExp P μ Y - 1)) * levelSum P μ (Yk k) n θ := by
      intro k
      have hterm : ∀ w : List (Fin m), wordWeight P μ Y (k :: w) θ =
          (baseRatio Y k θ * P.len k ^ (boxDimExp P μ Y - 1)) * wordWeight P μ (Yk k) w θ :=
        fun w ↦ wordWeight_cons (μ := μ) (Y := Y) P k w θ
      simp_rw [hterm, ← Finset.mul_sum, levelSum_def]
    simp_rw [hsplit]
    have hpair : ∑ k ∈ ({i₀, iLast} : Finset (Fin m)),
        (baseRatio Y k θ * P.len k ^ (boxDimExp P μ Y - 1)) * levelSum P μ (Yk k) n θ ≤
        ∑ k : Fin m,
          (baseRatio Y k θ * P.len k ^ (boxDimExp P μ Y - 1)) * levelSum P μ (Yk k) n θ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ ?_
      exact mul_nonneg (mul_nonneg (baseRatio_nonneg Y k θ) (Real.rpow_nonneg (P.len_nonneg k) _))
        (Finset.sum_nonneg fun w _ ↦ wordWeight_nonneg _ _ _ _ _)
    rwa [Finset.sum_pair hne] at hpair
  have hsub_ae : ∀ᵐ θ ∂μ, martingaleLimit P μ Y θ ≤ 0 → Zk i₀ θ ≤ 0 ∧ Zk iLast θ ≤ 0 := by
    filter_upwards [hZ_lim, hZ_tendsto i₀, hZ_tendsto iLast,
      ae_baseRatio_zero_pos (μ := μ) (Y := Y) P,
      ae_baseRatio_last_pos (μ := μ) (Y := Y) P] with θ hlim h0 hlast ha0 halast hle0
    have hlim_shift : Tendsto (fun n ↦ levelSum P μ Y (n + 1) θ) atTop
        (𝓝 (martingaleLimit P μ Y θ)) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hsum_tendsto :
        Tendsto (fun n ↦
          (baseRatio Y i₀ θ * P.len i₀ ^ (boxDimExp P μ Y - 1)) * levelSum P μ (Yk i₀) n θ +
          (baseRatio Y iLast θ * P.len iLast ^ (boxDimExp P μ Y - 1)) *
            levelSum P μ (Yk iLast) n θ) atTop
          (𝓝 ((baseRatio Y i₀ θ * P.len i₀ ^ (boxDimExp P μ Y - 1)) * Zk i₀ θ +
            (baseRatio Y iLast θ * P.len iLast ^ (boxDimExp P μ Y - 1)) * Zk iLast θ)) :=
      (h0.const_mul _).add (hlast.const_mul _)
    have hcomb_le :
        (baseRatio Y i₀ θ * P.len i₀ ^ (boxDimExp P μ Y - 1)) * Zk i₀ θ +
          (baseRatio Y iLast θ * P.len iLast ^ (boxDimExp P μ Y - 1)) * Zk iLast θ ≤
        martingaleLimit P μ Y θ :=
      le_of_tendsto_of_tendsto hsum_tendsto hlim_shift (Eventually.of_forall fun n ↦ hbranch_ge n θ)
    have hZ0_nonneg : 0 ≤ Zk i₀ θ := ge_of_tendsto h0 (Eventually.of_forall fun n ↦
      Finset.sum_nonneg fun w _ ↦ wordWeight_nonneg _ _ _ _ _)
    have hZl_nonneg : 0 ≤ Zk iLast θ := ge_of_tendsto hlast (Eventually.of_forall fun n ↦
      Finset.sum_nonneg fun w _ ↦ wordWeight_nonneg _ _ _ _ _)
    have hc0 : 0 < baseRatio Y i₀ θ * P.len i₀ ^ (boxDimExp P μ Y - 1) :=
      mul_pos ha0 (Real.rpow_pos_of_pos (P.len_pos _) _)
    have hcl : 0 < baseRatio Y iLast θ * P.len iLast ^ (boxDimExp P μ Y - 1) :=
      mul_pos halast (Real.rpow_pos_of_pos (P.len_pos _) _)
    have hsum0 : (baseRatio Y i₀ θ * P.len i₀ ^ (boxDimExp P μ Y - 1)) * Zk i₀ θ +
        (baseRatio Y iLast θ * P.len iLast ^ (boxDimExp P μ Y - 1)) * Zk iLast θ ≤ 0 :=
      hcomb_le.trans hle0
    constructor <;> nlinarith
  let L : Fin m → Θ → ℝ := fun k θ ↦
    (limsup (fun n ↦ (levelSum P μ (Yk k) n θ : EReal)) atTop).toReal
  have hL_meas_branch : ∀ k : Fin m,
      Measurable[⨆ u ∈ {u : List (Fin m) | [k] <+: u},
        MeasurableSpace.comap (Y u) inferInstance] (L k) := by
    intro k
    have hstep_meas : ∀ n : ℕ,
        Measurable[⨆ u ∈ {u : List (Fin m) | [k] <+: u},
          MeasurableSpace.comap (Y u) inferInstance]
          (fun θ ↦ (levelSum P μ (Yk k) n θ : EReal)) := by
      intro n
      refine measurable_coe_real_ereal.comp (Finset.measurable_fun_sum _ fun w _ ↦ ?_)
      refine Measurable.mul_const ?_ _
      have hw_prod : wordHeight (Yk k) w = fun θ ↦
          ∏ j : Fin w.length, stepRatio (Yk k) (w.take j.1) w[j.1] θ := by
        ext θ
        rw [wordHeight_eq_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have htake : w.take (j.1 + 1) = w.take j.1 ++ [w[j.1]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem j.2, Option.toList_some]
        rw [htake, wordRatio_append_singleton]
      rw [hw_prod]
      refine Finset.measurable_fun_prod _ fun j _ ↦ ?_
      have hm_u : Measurable[MeasurableSpace.comap (Y (k :: w.take j.1)) inferInstance]
          (stepRatio (Yk k) (w.take j.1) w[j.1]) :=
        @measurable_stepRatio m Θ
          (MeasurableSpace.comap (Y (k :: w.take j.1)) inferInstance) (Yk k) (w.take j.1) w[j.1]
          (Measurable.of_comap_le le_rfl)
      exact hm_u.mono (le_iSup_of_le (k :: w.take j.1)
        (le_iSup_of_le ⟨w.take j.1, rfl⟩ le_rfl)) le_rfl
    exact measurable_ereal_toReal.comp (Measurable.limsup hstep_meas)
  have hZk_ae_L : ∀ k : Fin m, Zk k =ᵐ[μ] L k := fun k ↦ by
    filter_upwards [hZ_tendsto k] with θ hθ
    have hlim_ereal : Tendsto (fun n ↦ (levelSum P μ (Yk k) n θ : EReal)) atTop
        (𝓝 (Zk k θ : EReal)) :=
      (continuous_coe_real_ereal.tendsto (Zk k θ)).comp hθ
    have hsup_eq : limsup (fun n ↦ (levelSum P μ (Yk k) n θ : EReal)) atTop = (Zk k θ : EReal) :=
      hlim_ereal.limsup_eq
    simp only [L, hsup_eq, EReal.toReal_coe]
  have hind_L : L i₀ ⟂ᵢ[μ] L iLast := by
    have hle_mΘ : ∀ z : List (Fin m), MeasurableSpace.comap (Y z) inferInstance ≤ mΘ :=
      fun z ↦ (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y) z).comap_le
    have hind_i := IsStatSelfAffineProcess.iIndepFun (μ := μ) (Y := Y).iIndep
    have hdisj : Disjoint {u : List (Fin m) | [i₀] <+: u}
        {u : List (Fin m) | [iLast] <+: u} := by
      rw [Set.disjoint_left]
      intro u ⟨a, ha⟩ ⟨b, hb⟩
      have heq : [i₀] ++ a = [iLast] ++ b := ha.trans hb.symm
      exact hne (List.cons.inj heq).1
    exact indep_of_indep_of_le (indep_iSup_of_disjoint hle_mΘ hind_i hdisj)
      (hL_meas_branch i₀).comap_le (hL_meas_branch iLast).comap_le
  have hind_Z : Zk i₀ ⟂ᵢ[μ] Zk iLast :=
    hind_L.congr (hZk_ae_L i₀).symm (hZk_ae_L iLast).symm
  have hm_lim : Measurable (martingaleLimit P μ Y) :=
    (Filtration.stronglyMeasurable_limitProcess.mono (iSup_le (levelFiltration Y).le)).measurable
  have hid_Z : ∀ k : Fin m, IdentDistrib (Zk k) (martingaleLimit P μ Y) μ μ := by
    intro k
    let φ : (ℕ → ℝ) → ℝ := fun seq ↦ (limsup (fun n ↦ (seq n : EReal)) atTop).toReal
    have hφ : Measurable φ :=
      measurable_ereal_toReal.comp (Measurable.limsup fun n ↦
        measurable_coe_real_ereal.comp (measurable_pi_apply n))
    have hcomp := (identDistrib_levelSum_cons (μ := μ) (Y := Y) P k).comp hφ
    have hLk : φ ∘ (fun θ n ↦ levelSum P μ (Yk k) n θ) = L k := rfl
    have hR0 : φ ∘ (fun θ n ↦ levelSum P μ Y n θ) =
        fun θ ↦ (limsup (fun n ↦ (levelSum P μ Y n θ : EReal)) atTop).toReal := rfl
    have hM_ae : (fun θ ↦ (limsup (fun n ↦ (levelSum P μ Y n θ : EReal)) atTop).toReal) =ᵐ[μ]
        martingaleLimit P μ Y := by
      filter_upwards [hZ_lim] with θ hθ
      have hlim_ereal : Tendsto (fun n ↦ (levelSum P μ Y n θ : EReal)) atTop
          (𝓝 (martingaleLimit P μ Y θ : EReal)) :=
        (continuous_coe_real_ereal.tendsto (martingaleLimit P μ Y θ)).comp hθ
      simp [hlim_ereal.limsup_eq]
    rw [hLk, hR0] at hcomp
    have hZk_meas : Measurable (Zk k) :=
      (Filtration.stronglyMeasurable_limitProcess.mono
        (iSup_le (levelFiltration (Yk k)).le)).measurable
    have hR0_meas :
        Measurable (fun θ ↦ (limsup (fun n ↦ (levelSum P μ Y n θ : EReal)) atTop).toReal) :=
      hφ.comp (measurable_pi_iff.mpr fun n ↦
        ((stronglyMeasurable_levelSum P μ (IsStatSelfAffineProcess.measurable (μ := μ) (Y := Y))
          n).mono ((levelFiltration Y).le n)).measurable)
    exact ((IdentDistrib.of_ae_eq hZk_meas.aemeasurable (hZk_ae_L k)).trans hcomp).trans
      (IdentDistrib.of_ae_eq hR0_meas.aemeasurable hM_ae)
  let E : Set Θ := {θ | martingaleLimit P μ Y θ ≤ 0}
  have hE_meas : MeasurableSet E := hm_lim measurableSet_Iic
  have hμE_le : μ E ≤ μ ({θ | Zk i₀ θ ≤ 0} ∩ {θ | Zk iLast θ ≤ 0}) := measure_mono_ae hsub_ae
  have hμE_inter : μ ({θ | Zk i₀ θ ≤ 0} ∩ {θ | Zk iLast θ ≤ 0}) =
      μ {θ | Zk i₀ θ ≤ 0} * μ {θ | Zk iLast θ ≤ 0} :=
    hind_Z.measure_inter_preimage_eq_mul (Iic (0 : ℝ)) (Iic (0 : ℝ))
      measurableSet_Iic measurableSet_Iic
  have hμE₀ : μ {θ | Zk i₀ θ ≤ 0} = μ E := (hid_Z i₀).measure_mem_eq measurableSet_Iic
  have hμE₁ : μ {θ | Zk iLast θ ≤ 0} = μ E := (hid_Z iLast).measure_mem_eq measurableSet_Iic
  have hp_le_sq : μ.real E ≤ μ.real E ^ 2 := by
    have h1 : μ E ≤ μ E * μ E := by rwa [hμE_inter, hμE₀, hμE₁] at hμE_le
    have h2 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (measure_ne_top μ E) (measure_ne_top μ E)) h1
    simpa [measureReal_def, ENNReal.toReal_mul, sq] using h2
  have hp_lt_one : μ.real E < 1 := by
    have hle1 : μ.real E ≤ 1 := measureReal_le_one
    refine lt_of_le_of_ne hle1 fun hp1 ↦ ?_
    have hμE1 : μ E = 1 := by
      have h := congrArg ENNReal.ofReal hp1
      rwa [ofReal_measureReal (measure_ne_top μ E), ENNReal.ofReal_one] at h
    have hμEc0 : μ Eᶜ = 0 := by
      rw [measure_compl hE_meas (measure_ne_top μ E), hμE1, measure_univ, tsub_self]
    have hae_le0 : martingaleLimit P μ Y ≤ᵐ[μ] 0 := ae_iff.mpr (by
      simpa [E, Set.compl_ofPred] using hμEc0)
    have hint_le0 : ∫ θ, martingaleLimit P μ Y θ ∂μ ≤ 0 := integral_nonpos_of_ae hae_le0
    linarith [integral_martingaleLimit (μ := μ) (Y := Y) P]
  have hp_nonneg : 0 ≤ μ.real E := measureReal_nonneg
  have hp0 : μ.real E = 0 := by nlinarith
  have hμE0 : μ E = 0 := by
    have h := congrArg ENNReal.ofReal hp0
    rwa [ofReal_measureReal (measure_ne_top μ E), ENNReal.ofReal_zero] at h
  rw [ae_iff]
  convert hμE0 using 2
  ext θ; simp [E]

/-- Almost-sure convergence of `scaleSum P μ Y n - levelSum P μ Y n` to `0`. -/
theorem ae_tendsto_scaleSum_sub_levelSum (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    ∀ᵐ θ ∂μ, Tendsto (fun n ↦ scaleSum P μ Y n θ - levelSum P μ Y n θ) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_pos_integral_scaleSum_sub_levelSum_sq_le (μ := μ) (Y := Y) P
  let α : ℝ := l2DecayFactor P μ Y
  have hα0 : 0 ≤ α := l2DecayFactor_nonneg P
  have hα1 : α < 1 := l2DecayFactor_lt_one (μ := μ) (Y := Y) P
  have hae_eps : ∀ k : ℕ, ∀ᵐ θ ∂μ, ∃ N : ℕ, ∀ n ≥ N,
      |scaleSum P μ Y n θ - levelSum P μ Y n θ| < 1 / ((k : ℝ) + 1) := by
    intro k
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let s : ℕ → Set Θ := fun n ↦ {θ | ε ≤ |scaleSum P μ Y n θ - levelSum P μ Y n θ|}
    have hmarkov : ∀ n : ℕ, μ (s n) ≤ ENNReal.ofReal ((C / ε ^ 2) * α ^ n) := by
      intro n
      have hint_sq : Integrable (fun θ ↦ (scaleSum P μ Y n θ - levelSum P μ Y n θ) ^ 2) μ := by
        have hdom : Integrable (fun θ ↦ 2 * scaleSum P μ Y n θ ^ 2 + 2 * levelSum P μ Y n θ ^ 2)
            μ :=
          ((integrable_scaleSum_sq P n).const_mul 2).add ((integrable_levelSum_sq P n).const_mul 2)
        refine hdom.mono'
          (((integrable_scaleSum P n).sub (integrable_levelSum P n)).aestronglyMeasurable.pow 2)
          (ae_of_all μ fun θ ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (scaleSum P μ Y n θ + levelSum P μ Y n θ)]
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all μ fun θ ↦ sq_nonneg (scaleSum P μ Y n θ - levelSum P μ Y n θ))
        hint_sq (ε ^ 2)
      have hsub : s n ⊆ {θ | ε ^ 2 ≤ (scaleSum P μ Y n θ - levelSum P μ Y n θ) ^ 2} := by
        intro θ hθ
        rw [Set.mem_ofPred_eq] at hθ ⊢
        rw [← sq_abs (scaleSum P μ Y n θ - levelSum P μ Y n θ)]
        exact pow_le_pow_left₀ hε.le hθ 2
      have hμ_le : μ.real (s n) ≤ (C / ε ^ 2) * α ^ n := by
        have hmono : μ.real (s n) ≤
            μ.real {θ | ε ^ 2 ≤ (scaleSum P μ Y n θ - levelSum P μ Y n θ) ^ 2} :=
          measureReal_mono hsub
        have hdiv := (le_div_iff₀' (sq_pos_of_pos hε)).mpr (hmk.trans (hbound n))
        exact hmono.trans (hdiv.trans_eq (by ring))
      rw [← ofReal_measureReal (measure_ne_top μ (s n))]
      exact ENNReal.ofReal_le_ofReal hμ_le
    have htsum_ne_top : (∑' n, μ (s n)) ≠ ∞ := by
      have hsr : Summable fun n : ℕ ↦ (C / ε ^ 2) * α ^ n :=
        (summable_geometric_of_lt_one hα0 hα1).mul_left _
      have hgeo_ne_top : (∑' n, ENNReal.ofReal ((C / ε ^ 2) * α ^ n)) ≠ ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun n ↦ mul_nonneg (div_nonneg hC_pos.le (sq_nonneg _)) (pow_nonneg hα0 n)) hsr]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hgeo_ne_top (tsum_le_tsum hmarkov)
    filter_upwards [ae_eventually_notMem htsum_ne_top] with θ hθ
    rw [eventually_atTop] at hθ
    obtain ⟨N, hN⟩ := hθ
    exact ⟨N, fun n hn ↦ by simpa [s, ε] using hN n hn⟩
  filter_upwards [ae_all_iff.mpr hae_eps] with θ hθ
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ := hθ k
  refine ⟨N, fun n hn ↦ ?_⟩
  simpa [Real.dist_eq] using (hN n hn).trans hk

/-- Almost-sure convergence of `scaleSum P μ Y n - condScaleSum P μ Y n` to `0`. -/
theorem ae_tendsto_scaleSum_sub_condScaleSum (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    ∀ᵐ θ ∂μ, Tendsto (fun n ↦ scaleSum P μ Y n θ - condScaleSum P μ Y n θ) atTop (𝓝 0) := by
  have hae_eq : ∀ᵐ θ ∂μ, ∀ n : ℕ, condScaleSum P μ Y n θ = levelSum P μ Y n θ :=
    ae_all_iff.mpr fun n ↦ condScaleSum_ae_eq_levelSum (μ := μ) (Y := Y) P n
  filter_upwards [ae_tendsto_scaleSum_sub_levelSum (μ := μ) (Y := Y) P, hae_eq] with θ hlim heq
  refine hlim.congr fun n ↦ ?_
  rw [heq n]

/-- Almost surely, `scaleSum P μ Y n` converges to a strictly positive limit $Z > 0$. -/
theorem ae_exists_pos_tendsto_scaleSum (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    ∀ᵐ θ ∂μ, ∃ Z : ℝ, 0 < Z ∧ Tendsto (fun n ↦ scaleSum P μ Y n θ) atTop (𝓝 Z) := by
  filter_upwards [ae_pos_martingaleLimit (μ := μ) (Y := Y) P,
    ae_tendsto_martingaleLimit (μ := μ) (Y := Y) P,
    ae_tendsto_scaleSum_sub_levelSum (μ := μ) (Y := Y) P] with θ hpos hlim hdiff
  refine ⟨martingaleLimit P μ Y θ, hpos, ?_⟩
  simpa using hlim.add hdiff

/-- Almost-sure positive two-sided sandwich (`\label{eq:Z-sandwich}`):
almost surely, there exist $0 < M < N$ such that $M < X_n(\theta) < N$ for all sufficiently large
$n$. -/
theorem ae_exists_pos_sandwich_scaleSum (P : UnitPartition m) {μ : Measure Θ}
    {Y : List (Fin m) → Θ → Fin (m - 1) → ℝ} [IsProbabilityMeasure μ]
    [IsStatSelfAffineProcess μ Y] :
    ∀ᵐ θ ∂μ, ∃ M N : ℝ, 0 < M ∧ M < N ∧
      ∀ᶠ n : ℕ in atTop, M < scaleSum P μ Y n θ ∧ scaleSum P μ Y n θ < N := by
  filter_upwards [ae_exists_pos_tendsto_scaleSum (μ := μ) (Y := Y) P] with θ ⟨Z, hZ, hlim⟩
  refine ⟨Z / 2, 2 * Z, by linarith, by linarith, ?_⟩
  exact (hlim.eventually (Ioo_mem_nhds (by linarith) (by linarith)))

end MartingaleLimit

end Papers.arxiv_2208_00035

