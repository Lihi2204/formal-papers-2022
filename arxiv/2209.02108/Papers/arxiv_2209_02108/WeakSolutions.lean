module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno S. V. Araújo, Reginaldo Demarque,
   Luiz Viana, "Regularity results for degenerate wave equations in a neighborhood of the
   boundary", arXiv:2209.02108, https://arxiv.org/abs/2209.02108. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Duhamel
public import Papers.arxiv_2209_02108.WaveSemigroup
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Weak Solutions and Well-Posedness for the 1D Degenerate Wave Equation

This module formalizes Definition 2 (weak solutions), the energy functional, the backward weak
solution via time-reversal, classical-data approximation, uniqueness, and Proposition 2.1
(well-posedness and energy estimate) for the 1D degenerate wave equation
`u_{tt} - (x^\alpha u_x)_x = f` on `(0, T) × (0, 1)` with `α ∈ (0, 2)` (`arXiv:2209.02108`,
Section 1 Definition 2 and Section 2 Proposition 2.1).

## Main definitions

- `IsWeakTestFun`: admissible test-function pairs `(φ, φ_t)` satisfying `φ ∈ L^2(0, T; H^1_\alpha)`,
  `φ_t ∈ L^2(Q)`, and `φ(t) = -∫_t^T φ_t(s) ds` on `[0, T]`.
- `IsWeakSolution`: weak solutions in `C([0, T]; H^1_\alpha) ∩ C^1([0, T]; L^2(0, 1))`
  (Definition 2).
- `waveEnergy`: the energy functional `E(t) = (1/2)(‖u_t(t)‖^2 + ‖x^{\alpha/2} u_x(t)‖^2)`.
- `weakSol`, `weakSolDeriv`: canonical weak solution extracted from `waveDuhamel`.
- `backwardWeakSol`, `backwardWeakSolDeriv`: backward weak solution with vanishing terminal data
  at `t = T` via time reversal.
- `ClassicalWaveData`: smooth-in-time, domain-valued approximation data.

## Main results

- `classicalWaveData_isClassicalSolution`: Duhamel trajectories for `ClassicalWaveData` are
  classical solutions of the abstract Cauchy problem.
- `exists_classicalWaveData_approx`: density of `ClassicalWaveData` in
  `L^1(0, T; L^2(0, 1)) × H^1_\alpha × L^2(0, 1)`.
- `weakSol_isWeakSolution`: existence of weak solutions via Duhamel's formula and density.
- `isWeakSolution_unique`: uniqueness of weak solutions on `[0, T]`.
- `waveEnergy_le`: quantitative energy bound `E(t) ≤ 2 (‖f‖^2 + E(0))`.
- `prop_well_pos`: Proposition 2.1 (existence, uniqueness, and continuous dependence).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02108

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

/-! ### Private Measure, Continuity, and Projection Helpers -/

private lemma isFiniteMeasure_timeIoo (T : ℝ) : IsFiniteMeasure (volume.restrict (timeIoo T)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma continuousOn_val {α : ℝ} {s : Set ℝ} {u : ℝ → WeightedH1 α}
    (hu : ContinuousOn u s) : ContinuousOn (fun t => (u t).val) s :=
  (WeightedH1.valL.continuous.comp_continuousOn hu).congr fun _ _ => (WeightedH1.valL_apply _).symm

private lemma continuousOn_wDeriv {α : ℝ} {s : Set ℝ} {u : ℝ → WeightedH1 α}
    (hu : ContinuousOn u s) : ContinuousOn (fun t => (u t).wDeriv) s :=
  (WeightedH1.wDerivL.continuous.comp_continuousOn hu).congr
    fun _ _ => (WeightedH1.wDerivL_apply _).symm

private lemma memLp_wDeriv_of_memLp {α : ℝ} {μ : Measure ℝ} {φ : ℝ → WeightedH1 α}
    (hφ : MemLp φ 2 μ) : MemLp (fun t => (φ t).wDeriv) 2 μ := by
  simpa only [WeightedH1.wDerivL_apply] using hφ.continuousLinearMap_comp WeightedH1.wDerivL

private lemma intervalIntegral_val {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {w : ℝ → WeightedH1 α}
    {a b : ℝ} (hw : IntervalIntegrable w volume a b) :
    (∫ τ in a..b, w τ).val = ∫ τ in a..b, (w τ).val := by
  let _ : CompleteSpace (WeightedH1 α) := WeightedH1.completeSpace hα0 hα2
  simpa only [WeightedH1.valL_apply] using (WeightedH1.valL.intervalIntegral_comp_comm hw).symm

private lemma intervalIntegral_wDeriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {w : ℝ → WeightedH1 α}
    {a b : ℝ} (hw : IntervalIntegrable w volume a b) :
    (∫ τ in a..b, w τ).wDeriv = ∫ τ in a..b, (w τ).wDeriv := by
  let _ : CompleteSpace (WeightedH1 α) := WeightedH1.completeSpace hα0 hα2
  simpa only [WeightedH1.wDerivL_apply] using
    (WeightedH1.wDerivL.intervalIntegral_comp_comm hw).symm

private lemma continuous_toH1_fst {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    Continuous (fun X : WaveState α hα0 hα2 => (WithLp.fst X).toH1) := by
  have h : Continuous (fun X : WaveState α hα0 hα2 =>
      EnergyH1.toWeightedH1CLE (WithLp.fstL 2 ℝ (EnergyH1 α hα0 hα2) L2Unit X)) :=
    EnergyH1.toWeightedH1CLE.continuous.comp
      (WithLp.fstL 2 ℝ (EnergyH1 α hα0 hα2) L2Unit).continuous
  exact h.congr fun X => by simp [EnergyH1.toWeightedH1CLE_apply]

private lemma continuous_mk_waveState {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    Continuous (fun p : WeightedH1 α × L2Unit =>
      (WithLp.toLp 2 (⟨p.1⟩, p.2) : WaveState α hα0 hα2)) := by
  have h : Continuous (fun p : WeightedH1 α × L2Unit =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EnergyH1 α hα0 hα2) L2Unit).symm
        ((EnergyH1.toWeightedH1CLE (hα0 := hα0) (hα2 := hα2)).symm p.1, p.2)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EnergyH1 α hα0 hα2) L2Unit).symm.continuous.comp
      ((EnergyH1.toWeightedH1CLE.symm.continuous.comp continuous_fst).prodMk continuous_snd)
  exact h.congr fun p => by simp [EnergyH1.toWeightedH1CLE_symm_apply]

private lemma continuous_sum_finset {ι E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi => hf i (by simp [hi]))

private lemma integrable_sum_finset {ι : Type*} {μ : Measure ℝ} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun t => ∑ i ∈ s, f i t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi => hf i (by simp [hi]))

private lemma integral_sum_finset {ι : Type*} {μ : Measure ℝ} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : ∫ t, (∑ i ∈ s, f i t) ∂μ = ∑ i ∈ s, ∫ t, f i t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma intervalIntegrable_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {g : ℝ → E} (hg : MemLp g 2 (volume.restrict (timeIoo T)))
    {a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) :
    IntervalIntegrable g volume a b := by
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo T
  have hint : IntegrableOn g (timeIoo T) volume := hg.integrable one_le_two
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2
      (hint.mono_set (Set.Ioo_subset_Ioo ha.1 hb.2))
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hba).2
      (hint.mono_set (Set.Ioo_subset_Ioo hb.1 ha.2))).symm

private lemma memLp_two_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {g : ℝ → E} (hg : ContinuousOn g (Set.Icc 0 T)) :
    MemLp g 2 (volume.restrict (timeIoo T)) := by
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo T
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine MemLp.of_bound
    ((hg.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Set.Ioo_subset_Icc_self ht)

private lemma integrableOn_inner_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : ℝ} {g h : ℝ → E}
    (hg : MemLp g 2 (volume.restrict (timeIoo T)))
    (hh : MemLp h 2 (volume.restrict (timeIoo T))) :
    IntegrableOn (fun t => ⟪g t, h t⟫_ℝ) (timeIoo T) volume :=
  (hg.norm.integrable_mul hh.norm).mono'
    (hg.aestronglyMeasurable.inner hh.aestronglyMeasurable)
    (ae_of_all _ fun t => abs_real_inner_le_norm (g t) (h t))

private lemma integrableOn_inner_L1_continuousOn {T : ℝ} (f : L1L2Space T) {g : ℝ → L2Unit}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    IntegrableOn (fun t => ⟪f t, g t⟫_ℝ) (timeIoo T) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hf : IntegrableOn (f : ℝ → L2Unit) (timeIoo T) volume := (Lp.memLp f).integrable le_rfl
  refine (hf.norm.mul_const M).mono'
    (hf.aestronglyMeasurable.inner
      ((hg.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact le_trans (abs_real_inner_le_norm (f t) (g t))
    (mul_le_mul_of_nonneg_left (hM t (Set.Ioo_subset_Icc_self ht)) (norm_nonneg _))

private lemma measurePreserving_sub_left_timeIoo (T : ℝ) :
    MeasurePreserving (fun t : ℝ => T - t)
      (volume.restrict (timeIoo T)) (volume.restrict (timeIoo T)) := by
  have hpre : (fun t : ℝ => T - t) ⁻¹' timeIoo T = timeIoo T := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hres := (Measure.measurePreserving_sub_left volume T).restrict_preimage_emb
    (MeasurableEquiv.subLeft T).measurableEmbedding (timeIoo T)
  simpa [hpre] using hres

private lemma hasDerivWithinAt_integral_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} {g : ℝ → E} (hg : ContinuousOn g (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun x => ∫ s in (0 : ℝ)..x, g s) (g t) (Set.Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp (hg t ht) (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds t hδ] with x hx_ball hx_mem
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (norm_nonneg _))]
  by_cases hxt : x = t
  · subst hxt; simp [hε]
  · have hpos : 0 < ‖x - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxt)
    have h0t : IntervalIntegrable g volume 0 t :=
      (hg.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have htx : IntervalIntegrable g volume t x := by
      rcases le_total t x with hle | hle
      · exact (hg.mono (Set.Icc_subset_Icc ht.1 hx_mem.2)).intervalIntegrable_of_Icc hle
      · exact ((hg.mono (Set.Icc_subset_Icc hx_mem.1 ht.2)).intervalIntegrable_of_Icc hle).symm
    have hsub : (∫ s in (0 : ℝ)..x, g s) - (∫ s in (0 : ℝ)..t, g s) = ∫ s in t..x, g s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals h0t htx, add_sub_cancel_left]
    have hconst : (x - t) • g t = ∫ _ in t..x, g t := by
      rw [intervalIntegral.integral_const]
    have hdiff : (∫ s in (0 : ℝ)..x, g s) - (∫ s in (0 : ℝ)..t, g s) - (x - t) • g t =
        ∫ s in t..x, (g s - g t) := by
      rw [hsub, hconst, intervalIntegral.integral_sub htx intervalIntegrable_const]
    have hbound : ‖∫ s in t..x, (g s - g t)‖ ≤ (ε / 2) * |x - t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      have hs_Icc : s ∈ Set.Icc 0 T := by
        rcases le_total t x with hle | hle
        · rw [Set.uIoc_of_le hle] at hs; exact ⟨ht.1.trans hs.1.le, hs.2.trans hx_mem.2⟩
        · rw [Set.uIoc_of_ge hle] at hs; exact ⟨hx_mem.1.trans hs.1.le, hs.2.trans ht.2⟩
      have hs_dist : dist s t < δ := by
        rw [Metric.mem_ball, Real.dist_eq] at hx_ball
        rw [Real.dist_eq]
        rcases le_total t x with hle | hle
        · rw [Set.uIoc_of_le hle] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hx_ball
          linarith [hs.2]
        · rw [Set.uIoc_of_ge hle] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
          rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hx_ball
          linarith [hs.1]
      exact (dist_eq_norm (g s) (g t) ▸ hδ_ball hs_Icc hs_dist).le
    rw [hdiff]
    calc ‖x - t‖⁻¹ * ‖∫ s in t..x, (g s - g t)‖
        ≤ ‖x - t‖⁻¹ * ((ε / 2) * |x - t|) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos.le)
      _ = ε / 2 := by rw [Real.norm_eq_abs]; field_simp [hpos.ne']
      _ < ε := half_lt_self hε

/-! ### Definition 2: Test Functions, Weak Solutions, and Energy Functional -/

/-- Test-function predicate for Definition 2(b) (`arXiv:2209.02108`, lines 394-407):
`φ ∈ L^2(0, T; H^1_\alpha)`, `φ_t ∈ L^2(Q)`, and `φ(t) = -∫_t^T φ_t(s) ds` on `[0, T]`. -/
def IsWeakTestFun (α T : ℝ) (φ : ℝ → WeightedH1 α) (φ_t : ℝ → L2Unit) : Prop :=
  MemLp φ 2 (volume.restrict (timeIoo T)) ∧
  MemLp φ_t 2 (volume.restrict (timeIoo T)) ∧
  ∀ t ∈ Set.Icc 0 T, (φ t).val = -(∫ s in t..T, φ_t s)

theorem isWeakTestFun_def (α T : ℝ) (φ : ℝ → WeightedH1 α) (φ_t : ℝ → L2Unit) :
    IsWeakTestFun α T φ φ_t =
      (MemLp φ 2 (volume.restrict (timeIoo T)) ∧ MemLp φ_t 2 (volume.restrict (timeIoo T)) ∧
        ∀ t ∈ Set.Icc 0 T, (φ t).val = -(∫ s in t..T, φ_t s)) := by rw [IsWeakTestFun]

@[simp]
theorem isWeakTestFun_iff {α T : ℝ} {φ : ℝ → WeightedH1 α} {φ_t : ℝ → L2Unit} :
    IsWeakTestFun α T φ φ_t ↔
      MemLp φ 2 (volume.restrict (timeIoo T)) ∧ MemLp φ_t 2 (volume.restrict (timeIoo T)) ∧
      ∀ t ∈ Set.Icc 0 T, (φ t).val = -(∫ s in t..T, φ_t s) := Iff.rfl

theorem IsWeakTestFun.val_T {α T : ℝ} {φ : ℝ → WeightedH1 α} {φ_t : ℝ → L2Unit}
    (hφ : IsWeakTestFun α T φ φ_t) (hT : 0 ≤ T) : (φ T).val = 0 := by
  rw [hφ.2.2 T ⟨hT, le_rfl⟩, intervalIntegral.integral_same, neg_zero]

theorem IsWeakTestFun.at_T {α T : ℝ} {φ : ℝ → WeightedH1 α} {φ_t : ℝ → L2Unit}
    (hφ : IsWeakTestFun α T φ φ_t) (hT : 0 ≤ T) : φ T = 0 :=
  weightedH1_val_injective ((hφ.val_T hT).trans WeightedH1.val_zero.symm)

theorem IsWeakTestFun.continuousOn_val {α T : ℝ} {φ : ℝ → WeightedH1 α} {φ_t : ℝ → L2Unit}
    (hφ : IsWeakTestFun α T φ φ_t) (hT : 0 ≤ T) :
    ContinuousOn (fun t => (φ t).val) (Set.Icc 0 T) := by
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo T
  have hint : IntegrableOn φ_t (Set.uIcc 0 T) volume := by
    rw [Set.uIcc_of_le hT, integrableOn_Icc_iff_integrableOn_Ioo]
    exact hφ.2.1.integrable one_le_two
  have hc := (intervalIntegral.continuousOn_primitive_interval_left hint).neg
  rw [Set.uIcc_of_le hT] at hc
  exact hc.congr fun t ht => hφ.2.2 t ht

/-- Weak solution of the 1D degenerate wave equation `u_{tt} - (x^\alpha u_x)_x = f` on
`(0, T) × (0, 1)` (Definition 2, `arXiv:2209.02108`, lines 394-407). -/
def IsWeakSolution {α : ℝ} (_hα0 : 0 < α) (_hα2 : α < 2) {T : ℝ}
    (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit)
    (u : ℝ → WeightedH1 α) (u_t : ℝ → L2Unit) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧ ContinuousOn u_t (Set.Icc 0 T) ∧
  (∀ t ∈ Set.Icc 0 T, (u t).val = u₀.val + ∫ s in (0 : ℝ)..t, u_t s) ∧ u 0 = u₀ ∧
  ∀ φ : ℝ → WeightedH1 α, ∀ φ_t : ℝ → L2Unit, IsWeakTestFun α T φ φ_t →
    (∫ t in timeIoo T, (-⟪u_t t, φ_t t⟫_ℝ + energyBilin α (u t) (φ t))) -
      ⟪u₁, (φ 0).val⟫_ℝ = ∫ t in timeIoo T, ⟪f t, (φ t).val⟫_ℝ

theorem isWeakSolution_def {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit)
    (u : ℝ → WeightedH1 α) (u_t : ℝ → L2Unit) :
    IsWeakSolution hα0 hα2 f u₀ u₁ u u_t =
      (ContinuousOn u (Set.Icc 0 T) ∧ ContinuousOn u_t (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, (u t).val = u₀.val + ∫ s in (0 : ℝ)..t, u_t s) ∧ u 0 = u₀ ∧
        ∀ φ : ℝ → WeightedH1 α, ∀ φ_t : ℝ → L2Unit, IsWeakTestFun α T φ φ_t →
          (∫ t in timeIoo T, (-⟪u_t t, φ_t t⟫_ℝ + energyBilin α (u t) (φ t))) -
            ⟪u₁, (φ 0).val⟫_ℝ = ∫ t in timeIoo T, ⟪f t, (φ t).val⟫_ℝ) := by rw [IsWeakSolution]

@[simp]
theorem isWeakSolution_iff {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} {T : ℝ}
    {f : L1L2Space T} {u₀ : WeightedH1 α} {u₁ : L2Unit}
    {u : ℝ → WeightedH1 α} {u_t : ℝ → L2Unit} :
    IsWeakSolution hα0 hα2 f u₀ u₁ u u_t ↔
      ContinuousOn u (Set.Icc 0 T) ∧ ContinuousOn u_t (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, (u t).val = u₀.val + ∫ s in (0 : ℝ)..t, u_t s) ∧ u 0 = u₀ ∧
      ∀ φ : ℝ → WeightedH1 α, ∀ φ_t : ℝ → L2Unit, IsWeakTestFun α T φ φ_t →
        (∫ t in timeIoo T, (-⟪u_t t, φ_t t⟫_ℝ + energyBilin α (u t) (φ t))) -
          ⟪u₁, (φ 0).val⟫_ℝ = ∫ t in timeIoo T, ⟪f t, (φ t).val⟫_ℝ := Iff.rfl

/-- Every weak solution belongs to `C^1([0, T]; L^2(0, 1))` with derivative `u_t`. -/
theorem IsWeakSolution.hasDerivWithinAt_val {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} {T : ℝ}
    {f : L1L2Space T} {u₀ : WeightedH1 α} {u₁ : L2Unit}
    {u : ℝ → WeightedH1 α} {u_t : ℝ → L2Unit}
    (hu : IsWeakSolution hα0 hα2 f u₀ u₁ u u_t) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s => (u s).val) (u_t t) (Set.Icc 0 T) t := by
  have hd := (hasDerivWithinAt_const t (Set.Icc 0 T) u₀.val).add
    (hasDerivWithinAt_integral_Icc hu.2.1 ht)
  rw [zero_add] at hd
  exact hd.congr (fun s hs => hu.2.2.1 s hs) (hu.2.2.1 t ht)

/-- Difference of two weak solutions is a weak solution for the difference of data. -/
theorem IsWeakSolution.sub {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} {T : ℝ} (hT : 0 ≤ T)
    {f g : L1L2Space T} {u₀ v₀ : WeightedH1 α} {u₁ v₁ : L2Unit}
    {u v : ℝ → WeightedH1 α} {u_t v_t : ℝ → L2Unit}
    (hu : IsWeakSolution hα0 hα2 f u₀ u₁ u u_t)
    (hv : IsWeakSolution hα0 hα2 g v₀ v₁ v v_t) :
    IsWeakSolution hα0 hα2 (f - g) (u₀ - v₀) (u₁ - v₁) (u - v) (u_t - v_t) := by
  refine ⟨hu.1.sub hv.1, hu.2.1.sub hv.2.1, ?_, ?_, ?_⟩
  · intro t ht
    have hiu : IntervalIntegrable u_t volume 0 t :=
      (hu.2.1.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hiv : IntervalIntegrable v_t volume 0 t :=
      (hv.2.1.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    simp only [Pi.sub_apply, WeightedH1.val_sub]
    rw [hu.2.2.1 t ht, hv.2.2.1 t ht, intervalIntegral.integral_sub hiu hiv]; abel
  · simp [hu.2.2.2.1, hv.2.2.2.1]
  · intro φ φ_t hφ
    have hφw := memLp_wDeriv_of_memLp hφ.1
    have hint_lu : IntegrableOn
        (fun t => -⟪u_t t, φ_t t⟫_ℝ + energyBilin α (u t) (φ t)) (timeIoo T) volume := by
      simp_rw [energyBilin_apply]
      exact (integrableOn_inner_of_memLp_two (memLp_two_of_continuousOn hu.2.1) hφ.2.1).neg.add
        (integrableOn_inner_of_memLp_two (memLp_two_of_continuousOn (continuousOn_wDeriv hu.1)) hφw)
    have hint_lv : IntegrableOn
        (fun t => -⟪v_t t, φ_t t⟫_ℝ + energyBilin α (v t) (φ t)) (timeIoo T) volume := by
      simp_rw [energyBilin_apply]
      exact (integrableOn_inner_of_memLp_two (memLp_two_of_continuousOn hv.2.1) hφ.2.1).neg.add
        (integrableOn_inner_of_memLp_two (memLp_two_of_continuousOn (continuousOn_wDeriv hv.1)) hφw)
    have hlhs : ∫ t in timeIoo T,
        (-⟪(u_t - v_t) t, φ_t t⟫_ℝ + energyBilin α ((u - v) t) (φ t)) =
        (∫ t in timeIoo T, (-⟪u_t t, φ_t t⟫_ℝ + energyBilin α (u t) (φ t))) -
          ∫ t in timeIoo T, (-⟪v_t t, φ_t t⟫_ℝ + energyBilin α (v t) (φ t)) := by
      rw [← integral_sub hint_lu hint_lv]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [Pi.sub_apply, inner_sub_left, map_sub, sub_apply]; ring
    have hrhs : ∫ t in timeIoo T, ⟪(f - g) t, (φ t).val⟫_ℝ =
        (∫ t in timeIoo T, ⟪f t, (φ t).val⟫_ℝ) - ∫ t in timeIoo T, ⟪g t, (φ t).val⟫_ℝ := by
      rw [← integral_sub (integrableOn_inner_L1_continuousOn f (hφ.continuousOn_val hT))
        (integrableOn_inner_L1_continuousOn g (hφ.continuousOn_val hT))]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f g] with t ht; rw [ht, Pi.sub_apply, inner_sub_left]
    rw [hlhs, hrhs, inner_sub_left]
    linarith [hu.2.2.2.2 φ φ_t hφ, hv.2.2.2.2 φ φ_t hφ]

/-- The wave energy functional `E(t) = (1 / 2) * (‖u_t(t)‖_{L^2}^2 + ‖x^{\alpha/2} u_x(t)‖_{L^2}^2)`
(`arXiv:2209.02108`, line 545). -/
def waveEnergy {α : ℝ} (u : ℝ → WeightedH1 α) (u_t : ℝ → L2Unit) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (‖u_t t‖ ^ 2 + ‖(u t).wDeriv‖ ^ 2)

theorem waveEnergy_eq_half_norm_sq {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (u : ℝ → WeightedH1 α) (u_t : ℝ → L2Unit) (t : ℝ) :
    waveEnergy u u_t t =
      (1 / 2 : ℝ) * ‖(WithLp.toLp 2 (⟨u t⟩, u_t t) : WaveState α hα0 hα2)‖ ^ 2 := by
  rw [waveEnergy, WithLp.prod_norm_sq_eq_of_L2]
  have h1 : ‖(WithLp.toLp 2 (⟨u t⟩, u_t t) : WaveState α hα0 hα2).fst‖ = ‖(u t).wDeriv‖ := by
    rw [EnergyH1.norm_eq]; rfl
  have h2 : ‖(WithLp.toLp 2 (⟨u t⟩, u_t t) : WaveState α hα0 hα2).snd‖ = ‖u_t t‖ := rfl
  rw [h1, h2]; ring

theorem waveEnergy_nonneg {α : ℝ} (u : ℝ → WeightedH1 α) (u_t : ℝ → L2Unit) (t : ℝ) :
    0 ≤ waveEnergy u u_t t := by unfold waveEnergy; positivity

/-! ### Canonical Weak Solution from Duhamel's Formula -/

/-- Canonical weak solution `u(t)` extracted from `waveDuhamel`. -/
def weakSol {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) (t : ℝ) : WeightedH1 α :=
  (WithLp.fst (waveDuhamel hα0 hα2 f u₀ u₁ t)).toH1

/-- Canonical time derivative `u_t(t)` extracted from `waveDuhamel`. -/
def weakSolDeriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) (t : ℝ) : L2Unit :=
  WithLp.snd (waveDuhamel hα0 hα2 f u₀ u₁ t)

@[simp]
theorem weakSol_zero_time {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) :
    weakSol hα0 hα2 f u₀ u₁ 0 = u₀ := by simp [weakSol, waveDuhamel_zero]

@[simp]
theorem weakSolDeriv_zero_time {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) :
    weakSolDeriv hα0 hα2 f u₀ u₁ 0 = u₁ := by simp [weakSolDeriv, waveDuhamel_zero]

theorem waveDuhamel_eq_mk_weakSol {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) (t : ℝ) :
    waveDuhamel hα0 hα2 f u₀ u₁ t =
      WithLp.toLp 2 (⟨weakSol hα0 hα2 f u₀ u₁ t⟩, weakSolDeriv hα0 hα2 f u₀ u₁ t) :=
  (WithLp.ofLp_injective 2) (Prod.ext (EnergyH1.ext rfl) rfl)

theorem continuousOn_weakSol {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) :
    ContinuousOn (weakSol hα0 hα2 f u₀ u₁) (Set.Icc 0 T) :=
  (continuous_toH1_fst hα0 hα2).comp_continuousOn (continuousOn_waveDuhamel hα0 hα2 hT f u₀ u₁)

theorem continuousOn_weakSolDeriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) :
    ContinuousOn (weakSolDeriv hα0 hα2 f u₀ u₁) (Set.Icc 0 T) :=
  (WithLp.sndL 2 ℝ (EnergyH1 α hα0 hα2) L2Unit).continuous.comp_continuousOn
    (continuousOn_waveDuhamel hα0 hα2 hT f u₀ u₁)

theorem waveDuhamel_zero_data {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    {t : ℝ} (htT : t ≤ T) :
    waveDuhamel hα0 hα2 (0 : L1L2Space T) (0 : WeightedH1 α) (0 : L2Unit) t = 0 := by
  let S := (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup
  rw [waveDuhamel_apply]
  have h1 : S.realOperator t (WithLp.toLp 2 (⟨0⟩, 0)) = 0 := map_zero _
  have h2 : ∫ s in Set.Ioc 0 t, S.realOperator (t - s)
      (WithLp.toLp 2 (0, (0 : L1L2Space T) s)) = 0 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hae : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 t),
        S.realOperator (t - s) (WithLp.toLp 2 (0, (0 : L1L2Space T) s)) = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right htT)
        (Lp.coeFn_zero L2Unit 1 (volume.restrict (timeIoo T)))] with s hs
      rw [hs, Pi.zero_apply]; exact map_zero _
    rw [integral_congr_ae hae, integral_zero]
  rw [h1, h2, add_zero]

theorem waveDuhamel_add {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (f g : L1L2Space T) (u₀ v₀ : WeightedH1 α) (u₁ v₁ : L2Unit) {t : ℝ} (htT : t ≤ T) :
    waveDuhamel hα0 hα2 (f + g) (u₀ + v₀) (u₁ + v₁) t =
      waveDuhamel hα0 hα2 f u₀ u₁ t + waveDuhamel hα0 hα2 g v₀ v₁ t := by
  let S := (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup
  rw [waveDuhamel_apply, waveDuhamel_apply, waveDuhamel_apply]
  have h1 : S.realOperator t (WithLp.toLp 2 (⟨u₀ + v₀⟩, u₁ + v₁)) =
      S.realOperator t (WithLp.toLp 2 (⟨u₀⟩, u₁)) +
        S.realOperator t (WithLp.toLp 2 (⟨v₀⟩, v₁)) := by rw [← map_add]; rfl
  have h2 : ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (WithLp.toLp 2 (0, (f + g) s)) =
      (∫ s in Set.Ioc 0 t, S.realOperator (t - s) (WithLp.toLp 2 (0, f s))) +
        ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (WithLp.toLp 2 (0, g s)) := by
    rw [← integral_add (waveDuhamel_integrand_integrableOn hα0 hα2 f htT)
      (waveDuhamel_integrand_integrableOn hα0 hα2 g htT),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right htT)
      (Lp.coeFn_add f g)] with s hs
    rw [hs, Pi.add_apply, ← map_add]
    congr 1; exact (WithLp.ofLp_injective 2) (Prod.ext (by simp) rfl)
  rw [h1, h2]; abel

theorem waveDuhamel_smul {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (c : ℝ) (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) {t : ℝ} (htT : t ≤ T) :
    waveDuhamel hα0 hα2 (c • f) (c • u₀) (c • u₁) t =
      c • waveDuhamel hα0 hα2 f u₀ u₁ t := by
  let S := (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup
  rw [waveDuhamel_apply, waveDuhamel_apply]
  have h1 : S.realOperator t (WithLp.toLp 2 (⟨c • u₀⟩, c • u₁)) =
      c • S.realOperator t (WithLp.toLp 2 (⟨u₀⟩, u₁)) := by rw [← map_smul]; rfl
  have h2 : ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (WithLp.toLp 2 (0, (c • f) s)) =
      c • ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (WithLp.toLp 2 (0, f s)) := by
    rw [← integral_smul, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right htT)
      (Lp.coeFn_smul c f)] with s hs
    rw [hs, Pi.smul_apply, ← map_smul]
    congr 1; exact (WithLp.ofLp_injective 2) (Prod.ext (by simp) rfl)
  rw [h1, h2, smul_add]

theorem waveDuhamel_sub {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (f g : L1L2Space T) (u₀ v₀ : WeightedH1 α) (u₁ v₁ : L2Unit) {t : ℝ} (htT : t ≤ T) :
    waveDuhamel hα0 hα2 (f - g) (u₀ - v₀) (u₁ - v₁) t =
      waveDuhamel hα0 hα2 f u₀ u₁ t - waveDuhamel hα0 hα2 g v₀ v₁ t := by
  have hneg := waveDuhamel_smul hα0 hα2 (-1 : ℝ) g v₀ v₁ htT
  simp only [neg_one_smul] at hneg
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, waveDuhamel_add hα0 hα2 _ _ _ _ _ _ htT,
    hneg, sub_eq_add_neg]

theorem weakSol_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} {t : ℝ} (htT : t ≤ T) :
    weakSol hα0 hα2 (0 : L1L2Space T) 0 0 t = 0 := by
  simp [weakSol, waveDuhamel_zero_data hα0 hα2 htT]

theorem weakSolDeriv_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} {t : ℝ} (htT : t ≤ T) :
    weakSolDeriv hα0 hα2 (0 : L1L2Space T) 0 0 t = 0 := by
  simp [weakSolDeriv, waveDuhamel_zero_data hα0 hα2 htT]

theorem weakSol_add {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (f g : L1L2Space T) (u₀ v₀ : WeightedH1 α) (u₁ v₁ : L2Unit) {t : ℝ} (htT : t ≤ T) :
    weakSol hα0 hα2 (f + g) (u₀ + v₀) (u₁ + v₁) t =
      weakSol hα0 hα2 f u₀ u₁ t + weakSol hα0 hα2 g v₀ v₁ t := by
  simp [weakSol, waveDuhamel_add hα0 hα2 f g u₀ v₀ u₁ v₁ htT]

theorem weakSolDeriv_add {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (f g : L1L2Space T) (u₀ v₀ : WeightedH1 α) (u₁ v₁ : L2Unit) {t : ℝ} (htT : t ≤ T) :
    weakSolDeriv hα0 hα2 (f + g) (u₀ + v₀) (u₁ + v₁) t =
      weakSolDeriv hα0 hα2 f u₀ u₁ t + weakSolDeriv hα0 hα2 g v₀ v₁ t := by
  simp [weakSolDeriv, waveDuhamel_add hα0 hα2 f g u₀ v₀ u₁ v₁ htT]

theorem weakSol_smul {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (c : ℝ) (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) {t : ℝ} (htT : t ≤ T) :
    weakSol hα0 hα2 (c • f) (c • u₀) (c • u₁) t = c • weakSol hα0 hα2 f u₀ u₁ t := by
  simp [weakSol, waveDuhamel_smul hα0 hα2 c f u₀ u₁ htT]

theorem weakSolDeriv_smul {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (c : ℝ) (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) {t : ℝ} (htT : t ≤ T) :
    weakSolDeriv hα0 hα2 (c • f) (c • u₀) (c • u₁) t = c • weakSolDeriv hα0 hα2 f u₀ u₁ t := by
  simp [weakSolDeriv, waveDuhamel_smul hα0 hα2 c f u₀ u₁ htT]

theorem weakSol_sub {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (f g : L1L2Space T) (u₀ v₀ : WeightedH1 α) (u₁ v₁ : L2Unit) {t : ℝ} (htT : t ≤ T) :
    weakSol hα0 hα2 (f - g) (u₀ - v₀) (u₁ - v₁) t =
      weakSol hα0 hα2 f u₀ u₁ t - weakSol hα0 hα2 g v₀ v₁ t := by
  simp [weakSol, waveDuhamel_sub hα0 hα2 f g u₀ v₀ u₁ v₁ htT]

theorem weakSolDeriv_sub {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (f g : L1L2Space T) (u₀ v₀ : WeightedH1 α) (u₁ v₁ : L2Unit) {t : ℝ} (htT : t ≤ T) :
    weakSolDeriv hα0 hα2 (f - g) (u₀ - v₀) (u₁ - v₁) t =
      weakSolDeriv hα0 hα2 f u₀ u₁ t - weakSolDeriv hα0 hα2 g v₀ v₁ t := by
  simp [weakSolDeriv, waveDuhamel_sub hα0 hα2 f g u₀ v₀ u₁ v₁ htT]

/-- Quantitative energy bound `E(t) ≤ 2 (‖f‖^2 + E(0))` (`arXiv:2209.02108`, line 547). -/
theorem waveEnergy_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    waveEnergy (weakSol hα0 hα2 f u₀ u₁) (weakSolDeriv hα0 hα2 f u₀ u₁) t ≤
      2 * (‖f‖ ^ 2 + waveEnergy (weakSol hα0 hα2 f u₀ u₁) (weakSolDeriv hα0 hα2 f u₀ u₁) 0) := by
  rw [waveEnergy_eq_half_norm_sq hα0 hα2, waveEnergy_eq_half_norm_sq hα0 hα2,
    ← waveDuhamel_eq_mk_weakSol, ← waveDuhamel_eq_mk_weakSol, waveDuhamel_zero]
  have hle := norm_waveDuhamel_le hα0 hα2 f u₀ u₁ ht.1 ht.2
  have hsq : ‖waveDuhamel hα0 hα2 f u₀ u₁ t‖ ^ 2 ≤
      (‖(WithLp.toLp 2 (⟨u₀⟩, u₁) : WaveState α hα0 hα2)‖ + ‖f‖) ^ 2 := by
    nlinarith [norm_nonneg (waveDuhamel hα0 hα2 f u₀ u₁ t),
      norm_nonneg (WithLp.toLp 2 (⟨u₀⟩, u₁) : WaveState α hα0 hα2), norm_nonneg f]
  nlinarith [sq_nonneg (‖(WithLp.toLp 2 (⟨u₀⟩, u₁) : WaveState α hα0 hα2)‖ - ‖f‖),
    sq_nonneg ‖f‖]

/-! ### Backward Weak Solution via Time Reversal -/

/-- Time reversal `s ↦ F (T - s)` on `L^1(0, T; L^2(0, 1))`. -/
def timeReverseL1 (T : ℝ) (F : L1L2Space T) : L1L2Space T :=
  ((Lp.memLp F).comp_measurePreserving (measurePreserving_sub_left_timeIoo T)).toLp
    (fun s => F (T - s))

theorem timeReverseL1_ae (T : ℝ) (F : L1L2Space T) :
    ∀ᵐ s ∂volume.restrict (timeIoo T), timeReverseL1 T F s = F (T - s) :=
  MemLp.coeFn_toLp _

theorem norm_timeReverseL1 (T : ℝ) (F : L1L2Space T) : ‖timeReverseL1 T F‖ = ‖F‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  have h1 : ∫ s in timeIoo T, ‖timeReverseL1 T F s‖ = ∫ s in timeIoo T, ‖F (T - s)‖ := by
    refine integral_congr_ae ?_
    filter_upwards [timeReverseL1_ae T F] with s hs; rw [hs]
  rw [h1]
  exact (measurePreserving_sub_left_timeIoo T).integral_comp
    (MeasurableEquiv.subLeft T).measurableEmbedding (fun s => ‖F s‖)

/-- Backward weak solution `θ(t)` solving `θ_{tt} - (x^\alpha θ_x)_x = F` with terminal data
`θ(T) = 0, θ_t(T) = 0` (`arXiv:2209.02108`, Definition 3, lines 455-467). -/
def backwardWeakSol {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (F : L1L2Space T) (t : ℝ) : WeightedH1 α :=
  weakSol hα0 hα2 (timeReverseL1 T F) 0 0 (T - t)

/-- Time derivative `θ_t(t)` of the backward weak solution `backwardWeakSol`. -/
def backwardWeakSolDeriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (F : L1L2Space T) (t : ℝ) : L2Unit :=
  -weakSolDeriv hα0 hα2 (timeReverseL1 T F) 0 0 (T - t)

@[simp]
theorem backwardWeakSol_T {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (F : L1L2Space T) :
    backwardWeakSol hα0 hα2 F T = 0 := by simp [backwardWeakSol]

@[simp]
theorem backwardWeakSolDeriv_T {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (F : L1L2Space T) :
    backwardWeakSolDeriv hα0 hα2 F T = 0 := by simp [backwardWeakSolDeriv]

theorem continuousOn_backwardWeakSol {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (F : L1L2Space T) :
    ContinuousOn (backwardWeakSol hα0 hα2 F) (Set.Icc 0 T) :=
  (continuousOn_weakSol hα0 hα2 hT (timeReverseL1 T F) 0 0).comp
    (continuous_const.sub continuous_id).continuousOn
    (fun _ (ht : _ ∈ Set.Icc 0 T) => ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩)

theorem continuousOn_backwardWeakSolDeriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (hT : 0 < T) (F : L1L2Space T) :
    ContinuousOn (backwardWeakSolDeriv hα0 hα2 F) (Set.Icc 0 T) :=
  ((continuousOn_weakSolDeriv hα0 hα2 hT (timeReverseL1 T F) 0 0).comp
    (continuous_const.sub continuous_id).continuousOn
    (fun _ (ht : _ ∈ Set.Icc 0 T) => ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩)).neg

/-! ### Classical Wave Data, Duhamel Classical Solutions, and Density Approximation -/

/-- Classical approximation data `(u₀, u₁, f)` with `(u₀, u₁) ∈ D(𝒜)` and `f` represented a.e.
on `(0, T)` by a continuous `H^1_\alpha`-valued curve `fw`. -/
structure ClassicalWaveData (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) (T : ℝ) where
  /-- Initial displacement `u₀ ∈ D(A)`. -/
  u₀ : WeightedH1 α
  /-- Initial velocity `u₁ ∈ H^1_\alpha ↪ L^2(0, 1)`. -/
  u₁ : L2Unit
  /-- Domain membership `(u₀, u₁) ∈ D(𝒜)`. -/
  hinit : WithLp.toLp 2 (⟨u₀⟩, u₁) ∈ (waveGenerator α hα0 hα2).domain
  /-- Continuous `H^1_\alpha`-valued representative of the forcing. -/
  fw : ℝ → WeightedH1 α
  /-- Continuity of `fw`. -/
  hfw_cont : Continuous fw
  /-- The forcing viewed in `L^1(0, T; L^2(0, 1))`. -/
  f : L1L2Space T
  /-- Almost-everywhere identification of `f` with `fw.val` on `(0, T)`. -/
  hf_ae : ∀ᵐ t ∂volume.restrict (timeIoo T), f t = (fw t).val

/-- For classical data `d`, the semigroup Duhamel formula produces an inhomogeneous classical
solution of `U'(t) = 𝒜 U(t) + (0, fw(t))`. -/
theorem classicalWaveData_isClassicalSolution {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (d : ClassicalWaveData α hα0 hα2 T) :
    TauCeti.Semigroups.IsInhomogeneousClassicalSolution (waveGenerator α hα0 hα2)
      (fun s => WithLp.toLp 2 (0, (d.fw s).val)) (WithLp.toLp 2 (⟨d.u₀⟩, d.u₁))
      ((waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.duhamel
        (fun s => WithLp.toLp 2 (0, (d.fw s).val)) (WithLp.toLp 2 (⟨d.u₀⟩, d.u₁))) := by
  let S := (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup
  have hgen : S.generator = waveGenerator α hα0 hα2 := waveSemigroup_generator α hα0 hα2
  have hdom : S.domain = (waveGenerator α hα0 hα2).domain := by rw [← S.generator_domain, hgen]
  let F : ℝ → WaveState α hα0 hα2 := fun s => WithLp.toLp 2 (0, (d.fw s).val)
  have hF_cont : ContinuousOn F (Set.Ici 0) :=
    ((continuous_mk_waveState hα0 hα2).comp
      (continuous_const.prodMk
        (by simpa only [Function.comp_def, WeightedH1.valL_apply] using
          WeightedH1.valL.continuous.comp d.hfw_cont))).continuousOn
  let g : ℝ → WaveState α hα0 hα2 := fun s => WithLp.toLp 2 (⟨d.fw s⟩, 0)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    ((continuous_mk_waveState hα0 hα2).comp (d.hfw_cont.prodMk continuous_const)).continuousOn
  have hAF : ∀ s : ℝ, 0 ≤ s → ∃ hs : F s ∈ S.domain,
      S.generator ⟨F s, by rw [S.generator_domain]; exact hs⟩ = g s := fun s _ => by
    have hs_gen : F s ∈ (waveGenerator α hα0 hα2).domain :=
      mem_waveGenerator_domain_iff.mpr ⟨(opDomain α).zero_mem, ⟨d.fw s, rfl⟩⟩
    refine ⟨hdom ▸ hs_gen, ?_⟩
    rw [LinearPMap.congr_fun hgen _ hs_gen, waveGenerator_apply ⟨F s, hs_gen⟩ (v := d.fw s) rfl]
    exact (WithLp.ofLp_injective 2)
      (Prod.ext rfl (by change -opApply hα0 (0 : opDomain α) = 0; simp))
  have hsol := S.isInhomogeneousClassicalSolution_duhamel (hdom ▸ d.hinit) hF_cont ⟨g, hg_cont, hAF⟩
  rwa [hgen] at hsol

/-- On `[0, T]`, `waveDuhamel` for `ClassicalWaveData` coincides with the continuous-forcing
semigroup Duhamel trajectory. -/
theorem waveDuhamel_eq_duhamel_of_classicalWaveData {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (d : ClassicalWaveData α hα0 hα2 T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    waveDuhamel hα0 hα2 d.f d.u₀ d.u₁ t =
      (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.duhamel
        (fun s => WithLp.toLp 2 (0, (d.fw s).val)) (WithLp.toLp 2 (⟨d.u₀⟩, d.u₁)) t := by
  rw [waveDuhamel_apply, TauCeti.Semigroups.StronglyContinuousSemigroup.duhamel_apply]
  congr 1
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2) d.hf_ae]
    with s hs
  rw [hs]

/-- Fubini-based integration by parts in time for `g : C^1([0, T]; L^2(0, 1))` against a test
pair `(φ, φ_t)` with `φ(t) = -∫_t^T φ_t(s) ds`. -/
private lemma integral_inner_ibp_time {T : ℝ} (hT : 0 < T)
    {g g' φ_t : ℝ → L2Unit} (hg : ContinuousOn g (Set.Icc 0 T))
    (hg' : ContinuousOn g' (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt g (g' t) t)
    (hφ_t : MemLp φ_t 2 (volume.restrict (timeIoo T))) :
    ∫ t in timeIoo T, ⟪g' t, -(∫ s in t..T, φ_t s)⟫_ℝ =
      -(∫ s in timeIoo T, ⟪g s, φ_t s⟫_ℝ) - ⟪g 0, -(∫ s in (0 : ℝ)..T, φ_t s)⟫_ℝ := by
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo T
  have hφ_int : IntegrableOn φ_t (timeIoo T) volume := hφ_t.integrable one_le_two
  have hg'_int : IntegrableOn g' (timeIoo T) volume :=
    (hg'.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  let K : ℝ → ℝ → ℝ := fun t s => if t < s then ⟪g' t, φ_t s⟫_ℝ else 0
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (timeIoo T)).prod (volume.restrict (timeIoo T))) := by
    have hprod : Integrable (fun p : ℝ × ℝ => ⟪g' p.1, φ_t p.2⟫_ℝ)
        ((volume.restrict (timeIoo T)).prod (volume.restrict (timeIoo T))) :=
      (hg'_int.norm.mul_prod hφ_int.norm).mono'
        ((hg'_int.aestronglyMeasurable.comp_fst).inner (hφ_int.aestronglyMeasurable.comp_snd))
        (ae_of_all _ fun p => abs_real_inner_le_norm _ _)
    have heq : Function.uncurry K =
        {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => ⟪g' p.1, φ_t p.2⟫_ℝ) := by
      ext ⟨t, s⟩; simp [K, Set.indicator_apply]
    rw [heq]; exact hprod.indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
  have h1 : ∫ t in timeIoo T, ⟪g' t, -(∫ s in t..T, φ_t s)⟫_ℝ =
      -(∫ t in timeIoo T, ∫ s in timeIoo T, K t s) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [inner_neg_right]; congr 1
    have hL := (innerSL ℝ (g' t)).intervalIntegral_comp_comm
      (intervalIntegrable_of_memLp_two hφ_t (Set.Ioo_subset_Icc_self ht) ⟨hT.le, le_rfl⟩)
    simp only [innerSL_apply_apply] at hL
    rw [← hL, intervalIntegral.integral_of_le ht.2.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hind : (fun s => K t s) = (Set.Ioi t).indicator (fun s => ⟪g' t, φ_t s⟫_ℝ) := by
      ext s; simp [K, Set.indicator_apply]
    have hinter : timeIoo T ∩ Set.Ioi t = Set.Ioo t T := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
      exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_trans ht.1 h1, h2⟩, h1⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Ioi, hinter]
  have h2 : ∫ s in timeIoo T, ∫ t in timeIoo T, K t s =
      ∫ s in timeIoo T, ⟪g s - g 0, φ_t s⟫_ℝ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hind : (fun t => K t s) = (Set.Iio s).indicator (fun t => ⟪g' t, φ_t s⟫_ℝ) := by
      ext t; simp [K, Set.indicator_apply]
    have hinter : timeIoo T ∩ Set.Iio s = Set.Ioo 0 s := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, lt_trans h2 hs.2⟩, h2⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Iio, hinter,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hs.1.le]
    have hint_g' : IntervalIntegrable g' volume 0 s :=
      (hg'.mono (Set.Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    have hcomm : ∫ t in (0 : ℝ)..s, ⟪g' t, φ_t s⟫_ℝ = ⟪∫ t in (0 : ℝ)..s, g' t, φ_t s⟫_ℝ := by
      have hL := (innerSL ℝ (φ_t s)).intervalIntegral_comp_comm hint_g'
      simp only [innerSL_apply_apply] at hL
      rw [real_inner_comm (φ_t s), ← hL]
      exact intervalIntegral.integral_congr fun t _ => real_inner_comm _ _
    rw [hcomm]; congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le
      (hg.mono (Set.Icc_subset_Icc_right hs.2.le))
      (fun t ht => hderiv t ⟨ht.1, lt_trans ht.2 hs.2⟩) hint_g'
  have h3 : ∫ s in timeIoo T, ⟪g s - g 0, φ_t s⟫_ℝ =
      (∫ s in timeIoo T, ⟪g s, φ_t s⟫_ℝ) - ⟪g 0, ∫ s in (0 : ℝ)..T, φ_t s⟫_ℝ := by
    have hsub : ∫ s in timeIoo T, ⟪g s - g 0, φ_t s⟫_ℝ =
        (∫ s in timeIoo T, ⟪g s, φ_t s⟫_ℝ) - ∫ s in timeIoo T, ⟪g 0, φ_t s⟫_ℝ := by
      rw [← integral_sub (integrableOn_inner_of_memLp_two (memLp_two_of_continuousOn hg) hφ_t)
        (integrableOn_inner_of_memLp_two (memLp_const (g 0)) hφ_t)]
      exact integral_congr_ae (ae_of_all _ fun s => inner_sub_left _ _ _)
    rw [hsub]; congr 1
    have hL := (innerSL ℝ (g 0)).intervalIntegral_comp_comm
      (intervalIntegrable_of_memLp_two hφ_t ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩)
    simp only [innerSL_apply_apply] at hL
    rw [← hL, intervalIntegral.integral_of_le hT.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  rw [h1, integral_integral_swap hK_int, h2, h3, inner_neg_right]; ring

/-- For classical data `d`, `(weakSol, weakSolDeriv)` is a weak solution (Definition 2). -/
theorem classicalWaveData_isWeakSolution {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (hT : 0 < T) (d : ClassicalWaveData α hα0 hα2 T) :
    IsWeakSolution hα0 hα2 d.f d.u₀ d.u₁
      (weakSol hα0 hα2 d.f d.u₀ d.u₁) (weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁) := by
  let S := (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup
  let F : ℝ → WaveState α hα0 hα2 := fun s => WithLp.toLp 2 (0, (d.fw s).val)
  let U : ℝ → WaveState α hα0 hα2 := S.duhamel F (WithLp.toLp 2 (⟨d.u₀⟩, d.u₁))
  have hU : TauCeti.Semigroups.IsInhomogeneousClassicalSolution (waveGenerator α hα0 hα2) F
      (WithLp.toLp 2 (⟨d.u₀⟩, d.u₁)) U := classicalWaveData_isClassicalSolution hα0 hα2 d
  rw [TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff] at hU
  obtain ⟨_, U', hU'_cont, hU_deriv⟩ := hU
  have heqU : Set.EqOn (waveDuhamel hα0 hα2 d.f d.u₀ d.u₁) U (Set.Icc 0 T) :=
    fun t ht => waveDuhamel_eq_duhamel_of_classicalWaveData hα0 hα2 d ht
  let L₁ : WaveState α hα0 hα2 →L[ℝ] L2Unit :=
    WeightedH1.valL.comp (EnergyH1.toWeightedH1CLE.toContinuousLinearMap.comp
      (WithLp.fstL 2 ℝ (EnergyH1 α hα0 hα2) L2Unit))
  let L₂ : WaveState α hα0 hα2 →L[ℝ] L2Unit := WithLp.sndL 2 ℝ (EnergyH1 α hα0 hα2) L2Unit
  have hL₁_eq : ∀ t ∈ Set.Icc 0 T, L₁ (U t) = (weakSol hα0 hα2 d.f d.u₀ d.u₁ t).val :=
    fun t ht => by simp [L₁, weakSol, heqU ht]
  have hL₂_eq : ∀ t ∈ Set.Icc 0 T, L₂ (U t) = weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ t :=
    fun t ht => by simp [L₂, weakSolDeriv, heqU ht]
  refine ⟨continuousOn_weakSol hα0 hα2 hT d.f d.u₀ d.u₁,
    continuousOn_weakSolDeriv hα0 hα2 hT d.f d.u₀ d.u₁, ?_,
    weakSol_zero_time hα0 hα2 d.f d.u₀ d.u₁, ?_⟩
  · intro t ht
    have hd₁ : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun r => L₁ (U r)) (L₂ (U s)) s := fun s hs => by
      obtain ⟨hus, hd, hU's⟩ := hU_deriv s hs.1.le
      have hL1d := L₁.hasFDerivAt.comp_hasDerivAt s (hd.hasDerivAt (Ici_mem_nhds hs.1))
      obtain ⟨_, v, hv⟩ := mem_waveGenerator_domain_iff.mp hus
      have hL1_val : L₁ (U' s) = L₂ (U s) := by
        rw [hU's, map_add, waveGenerator_apply ⟨U s, hus⟩ hv]
        simp [L₁, L₂, F, hv]
      rwa [hL1_val] at hL1d
    have hcont₁ : ContinuousOn (fun r => L₁ (U r)) (Set.Icc 0 t) :=
      (continuousOn_val ((continuousOn_weakSol hα0 hα2 hT d.f d.u₀ d.u₁).mono
        (Set.Icc_subset_Icc_right ht.2))).congr (fun r hr => hL₁_eq r ⟨hr.1, hr.2.trans ht.2⟩)
    have hcont₂ : ContinuousOn (fun r => L₂ (U r)) (Set.Icc 0 t) :=
      ((continuousOn_weakSolDeriv hα0 hα2 hT d.f d.u₀ d.u₁).mono
        (Set.Icc_subset_Icc_right ht.2)).congr (fun r hr => hL₂_eq r ⟨hr.1, hr.2.trans ht.2⟩)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont₁ hd₁
      (hcont₂.intervalIntegrable_of_Icc ht.1)
    have hint_eq : ∫ s in (0 : ℝ)..t, weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ s =
        ∫ s in (0 : ℝ)..t, L₂ (U s) := intervalIntegral.integral_congr fun s hs => by
      rw [Set.uIcc_of_le ht.1] at hs; exact (hL₂_eq s ⟨hs.1, hs.2.trans ht.2⟩).symm
    rw [hint_eq, hftc, hL₁_eq t ht, hL₁_eq 0 ⟨le_rfl, hT.le⟩,
      weakSol_zero_time hα0 hα2 d.f d.u₀ d.u₁]
    abel
  · intro φ φ_t hφ
    have hg_cont : ContinuousOn (fun s => L₂ (U s)) (Set.Icc 0 T) :=
      (continuousOn_weakSolDeriv hα0 hα2 hT d.f d.u₀ d.u₁).congr (fun s hs => hL₂_eq s hs)
    have hg'_cont : ContinuousOn (fun s => L₂ (U' s)) (Set.Icc 0 T) :=
      L₂.continuous.comp_continuousOn (hU'_cont.mono (fun _ hs => hs.1))
    have hg_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s => L₂ (U s)) (L₂ (U' t)) t :=
      fun t ht => by
        obtain ⟨_, hd, _⟩ := hU_deriv t ht.1.le
        exact L₂.hasFDerivAt.comp_hasDerivAt t (hd.hasDerivAt (Ici_mem_nhds ht.1))
    have hibp := integral_inner_ibp_time hT hg_cont hg'_cont hg_deriv hφ.2.1
    have hLHS_eq : ∫ t in timeIoo T, ⟪L₂ (U' t), -(∫ s in t..T, φ_t s)⟫_ℝ =
        ∫ t in timeIoo T, (-energyBilin α (weakSol hα0 hα2 d.f d.u₀ d.u₁ t) (φ t) +
          ⟪(d.fw t).val, (φ t).val⟫_ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      rw [← hφ.2.2 t (Set.Ioo_subset_Icc_self ht)]
      obtain ⟨hut, _, hU't⟩ := hU_deriv t ht.1.le
      obtain ⟨hu_dom, v, hv⟩ := mem_waveGenerator_domain_iff.mp hut
      have hg't : L₂ (U' t) = -opApply hα0 ⟨(WithLp.fst (U t)).toH1, hu_dom⟩ + (d.fw t).val := by
        rw [hU't, map_add, waveGenerator_apply ⟨U t, hut⟩ hv]; rfl
      rw [hg't, inner_add_left, inner_neg_left, ← opApply_spec hα0]
      have hu_eq : (WithLp.fst (U t)).toH1 = weakSol hα0 hα2 d.f d.u₀ d.u₁ t := by
        simp [weakSol, heqU (Set.Ioo_subset_Icc_self ht)]
      exact congrArg (fun x => -energyBilin α x (φ t) + ⟪(d.fw t).val, (φ t).val⟫_ℝ) hu_eq
    have hint_eb : IntegrableOn
        (fun t => energyBilin α (weakSol hα0 hα2 d.f d.u₀ d.u₁ t) (φ t)) (timeIoo T) volume := by
      simp_rw [energyBilin_apply]
      exact integrableOn_inner_of_memLp_two
        (memLp_two_of_continuousOn
          (continuousOn_wDeriv (continuousOn_weakSol hα0 hα2 hT d.f d.u₀ d.u₁)))
        (memLp_wDeriv_of_memLp hφ.1)
    have hint_fw : IntegrableOn (fun t => ⟪(d.fw t).val, (φ t).val⟫_ℝ) (timeIoo T) volume :=
      integrableOn_inner_of_memLp_two
        (memLp_two_of_continuousOn (continuousOn_val d.hfw_cont.continuousOn))
        (memLp_two_of_continuousOn (hφ.continuousOn_val hT.le))
    have hint_ut_neg : IntegrableOn
        (fun t => -⟪weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ t, φ_t t⟫_ℝ) (timeIoo T) volume :=
      (integrableOn_inner_of_memLp_two
        (memLp_two_of_continuousOn (continuousOn_weakSolDeriv hα0 hα2 hT d.f d.u₀ d.u₁))
        hφ.2.1).neg
    have hfw_f : ∫ t in timeIoo T, ⟪(d.fw t).val, (φ t).val⟫_ℝ =
        ∫ t in timeIoo T, ⟪d.f t, (φ t).val⟫_ℝ := by
      refine integral_congr_ae ?_; filter_upwards [d.hf_ae] with t ht; rw [ht]
    have h_ut_eq : ∫ s in timeIoo T, ⟪L₂ (U s), φ_t s⟫_ℝ =
        ∫ s in timeIoo T, ⟪weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ s, φ_t s⟫_ℝ :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs => by
        rw [hL₂_eq s (Set.Ioo_subset_Icc_self hs)]
    have hint_eb_neg : IntegrableOn
        (fun t => -energyBilin α (weakSol hα0 hα2 d.f d.u₀ d.u₁ t) (φ t)) (timeIoo T) volume :=
      hint_eb.neg
    rw [hLHS_eq, integral_add hint_eb_neg hint_fw, integral_neg, hfw_f, h_ut_eq,
      hL₂_eq 0 ⟨le_rfl, hT.le⟩, weakSolDeriv_zero_time, ← hφ.2.2 0 ⟨le_rfl, hT.le⟩] at hibp
    rw [integral_add hint_ut_neg hint_eb, integral_neg]
    linarith

private lemma exists_continuous_weightedH1_approx_L1 {α : ℝ} (hα0 : 0 < α) {T : ℝ} (hT : 0 < T)
    (f : L1L2Space T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (fw : ℝ → WeightedH1 α) (_ : Continuous fw) (fLp : L1L2Space T),
      (∀ᵐ t ∂volume.restrict (timeIoo T), fLp t = (fw t).val) ∧ ‖f - fLp‖ < ε := by
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo T
  have hε3 : (ENNReal.ofReal (ε / 3)) ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  obtain ⟨s, hs_lt, hs_mem⟩ := (Lp.memLp f).exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top hε3
  let sLp : L1L2Space T := hs_mem.toLp s
  have hdist1 : ‖f - sLp‖ < ε / 3 := by
    have hcoe : ((f - sLp : L1L2Space T) : ℝ → L2Unit) =ᵐ[volume.restrict (timeIoo T)]
        ((f : ℝ → L2Unit) - (s : ℝ → L2Unit)) := by
      filter_upwards [Lp.coeFn_sub f sLp, hs_mem.coeFn_toLp] with t h1 h2
      rw [h1, Pi.sub_apply, h2]; rfl
    rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
    have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hs_lt
    rwa [ENNReal.toReal_ofReal (by linarith)] at hlt
  let N : ℝ := (s.range.card : ℝ) + 1
  have hN : 0 < N := by positivity
  have hw_ex : ∀ c : L2Unit, ∃ w : WeightedH1 α, ‖c - w.val‖ < ε / (3 * N * T) := fun c => by
    obtain ⟨y, ⟨w, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (weightedH1_val_dense hα0 c)
      (ε / (3 * N * T)) (by positivity)
    exact ⟨w, by rwa [dist_eq_norm] at hy⟩
  let wOf : L2Unit → WeightedH1 α := fun c => (hw_ex c).choose
  let A : L2Unit → Set ℝ := fun c => (s ⁻¹' {c}) ∩ timeIoo T
  have hA_meas : ∀ c, MeasurableSet (A c) :=
    fun c => (s.measurableSet_fiber c).inter measurableSet_Ioo
  have hA_int : ∀ c, Integrable ((A c).indicator (fun _ : ℝ => (1 : ℝ))) volume := fun c =>
    (integrableOn_const (lt_of_le_of_lt (measure_mono Set.inter_subset_right)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne).integrable_indicator (hA_meas c)
  have hφ_ex : ∀ c : L2Unit, ∃ φ : ℝ → ℝ, Continuous φ ∧ Integrable φ volume ∧
      (∫ t, ‖(A c).indicator (fun _ => (1 : ℝ)) t - φ t‖) ≤
        ε / (6 * N * (‖(wOf c).val‖ + 1)) := fun c => by
    obtain ⟨φ, _, hle, hcont, hint⟩ := (hA_int c).exists_hasCompactSupport_integral_sub_le
      (by positivity : 0 < ε / (6 * N * (‖(wOf c).val‖ + 1)))
    exact ⟨φ, hcont, hint, hle⟩
  let φOf : L2Unit → ℝ → ℝ := fun c => (hφ_ex c).choose
  let fw : ℝ → WeightedH1 α := fun t => ∑ c ∈ s.range, φOf c t • wOf c
  have hfw_cont : Continuous fw :=
    continuous_sum_finset _ fun c _ => (hφ_ex c).choose_spec.1.smul continuous_const
  have hfw_mem : MemLp (fun t => (fw t).val) 1 (volume.restrict (timeIoo T)) :=
    (memLp_two_of_continuousOn (continuousOn_val hfw_cont.continuousOn)).mono_exponent one_le_two
  let fLp : L1L2Space T := hfw_mem.toLp (fun t => (fw t).val)
  have hdist2 : ‖sLp - fLp‖ < 2 * ε / 3 := by
    rw [L1.norm_eq_integral_norm]
    have hae : ∀ᵐ t ∂volume.restrict (timeIoo T),
        ‖(sLp - fLp : L1L2Space T) t‖ = ‖s t - (fw t).val‖ := by
      filter_upwards [Lp.coeFn_sub sLp fLp, hs_mem.coeFn_toLp, hfw_mem.coeFn_toLp]
        with t h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [integral_congr_ae hae]
    have hpt : ∀ t ∈ timeIoo T, ‖s t - (fw t).val‖ ≤ ∑ c ∈ s.range,
        ((A c).indicator (fun _ => (1 : ℝ)) t * ‖c - (wOf c).val‖ +
          |(A c).indicator (fun _ => (1 : ℝ)) t - φOf c t| * ‖(wOf c).val‖) := fun t ht => by
      have hs_eq : s t = ∑ c ∈ s.range, ((A c).indicator (fun _ => (1 : ℝ)) t) • c := by
        rw [Finset.sum_eq_single (s t)]
        · have hmem : t ∈ A (s t) := ⟨rfl, ht⟩
          simp [Set.indicator_of_mem hmem]
        · intro c _ hne
          have hnot : t ∉ A c := fun h => hne h.1.symm
          simp [Set.indicator_of_notMem hnot]
        · intro hnot; exact absurd (s.mem_range_self t) hnot
      have hfw_val : (fw t).val = ∑ c ∈ s.range, φOf c t • (wOf c).val := by
        have h := map_sum WeightedH1.valL (fun c => φOf c t • wOf c) s.range
        simpa only [WeightedH1.valL_apply, map_smul] using h
      rw [hs_eq, hfw_val, ← Finset.sum_sub_distrib]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun c _ => ?_)
      set a := (A c).indicator (fun _ => (1 : ℝ)) t
      have hdec : a • c - φOf c t • (wOf c).val =
          a • (c - (wOf c).val) + (a - φOf c t) • (wOf c).val := by rw [smul_sub, sub_smul]; abel
      rw [hdec]
      refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
      · rw [norm_smul, Real.norm_eq_abs]
    have hA_on : ∀ c, IntegrableOn ((A c).indicator (fun _ => (1 : ℝ))) (timeIoo T) volume :=
      fun c => (hA_int c).integrableOn
    have hφ_on : ∀ c, IntegrableOn (φOf c) (timeIoo T) volume :=
      fun c => (hφ_ex c).choose_spec.2.1.integrableOn
    have hint_term : ∀ c ∈ s.range, IntegrableOn
        (fun t => (A c).indicator (fun _ => (1 : ℝ)) t * ‖c - (wOf c).val‖ +
          |(A c).indicator (fun _ => (1 : ℝ)) t - φOf c t| * ‖(wOf c).val‖) (timeIoo T) volume :=
      fun c _ => ((hA_on c).mul_const _).add (((hA_on c).sub (hφ_on c)).norm.mul_const _)
    have hle_sum : ∫ t in timeIoo T, ‖s t - (fw t).val‖ ≤ ∑ c ∈ s.range,
        ((∫ t in timeIoo T, (A c).indicator (fun _ => (1 : ℝ)) t * ‖c - (wOf c).val‖) +
          ∫ t in timeIoo T, |(A c).indicator (fun _ => (1 : ℝ)) t - φOf c t| * ‖(wOf c).val‖) := by
      refine le_trans (integral_mono_ae
        ((hs_mem.integrable le_rfl).sub (hfw_mem.integrable le_rfl)).norm
        (integrable_sum_finset _ hint_term)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact hpt t ht)) ?_
      rw [integral_sum_finset _ hint_term]
      exact le_of_eq (Finset.sum_congr rfl fun c _ =>
        integral_add ((hA_on c).mul_const _) (((hA_on c).sub (hφ_on c)).norm.mul_const _))
    have hterm : ∀ c ∈ s.range,
        (∫ t in timeIoo T, (A c).indicator (fun _ => (1 : ℝ)) t * ‖c - (wOf c).val‖) +
          (∫ t in timeIoo T, |(A c).indicator (fun _ => (1 : ℝ)) t - φOf c t| * ‖(wOf c).val‖) ≤
          ε / (3 * N) + ε / (6 * N) := fun c _ => by
      have hb1 : ∫ t in timeIoo T, (A c).indicator (fun _ => (1 : ℝ)) t * ‖c - (wOf c).val‖ ≤
          ε / (3 * N) := by
        rw [integral_mul_const]
        have hind_le : ∫ t in timeIoo T, (A c).indicator (fun _ => (1 : ℝ)) t ≤ T := by
          have h1 := integral_mono_ae (hA_on c)
            (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
            (ae_of_all _ fun t => Set.indicator_le_self' (fun _ _ => zero_le_one) t)
          refine le_trans h1 ?_
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hT.le]
        calc (∫ t in timeIoo T, (A c).indicator (fun _ => (1 : ℝ)) t) * ‖c - (wOf c).val‖
            ≤ T * (ε / (3 * N * T)) :=
              mul_le_mul hind_le (hw_ex c).choose_spec.le (norm_nonneg _) hT.le
          _ = ε / (3 * N) := by field_simp [hT.ne', hN.ne']
      have hb2 : ∫ t in timeIoo T,
          |(A c).indicator (fun _ => (1 : ℝ)) t - φOf c t| * ‖(wOf c).val‖ ≤ ε / (6 * N) := by
        rw [integral_mul_const]
        have hsub_int : ∫ t in timeIoo T, |(A c).indicator (fun _ => (1 : ℝ)) t - φOf c t| ≤
            ∫ t, ‖(A c).indicator (fun _ => (1 : ℝ)) t - φOf c t‖ := by
          have hle := setIntegral_le_integral (s := timeIoo T)
            ((hA_int c).sub (hφ_ex c).choose_spec.2.1).norm (ae_of_all _ fun _ => norm_nonneg _)
          simpa only [Pi.sub_apply, Real.norm_eq_abs] using hle
        have hpos : 0 < ‖(wOf c).val‖ + 1 := by positivity
        calc (∫ t in timeIoo T, |(A c).indicator (fun _ => (1 : ℝ)) t - φOf c t|) * ‖(wOf c).val‖
            ≤ (ε / (6 * N * (‖(wOf c).val‖ + 1))) * (‖(wOf c).val‖ + 1) :=
              mul_le_mul (le_trans hsub_int (hφ_ex c).choose_spec.2.2) (by linarith)
                (norm_nonneg _) (by positivity)
          _ = ε / (6 * N) := by field_simp [hpos.ne', hN.ne']
      linarith
    have hsum_eq : ε / (3 * N) + ε / (6 * N) = ε / (2 * N) := by field_simp [hN.ne']; ring
    calc ∫ t in timeIoo T, ‖s t - (fw t).val‖
        ≤ ∑ c ∈ s.range, (ε / (3 * N) + ε / (6 * N)) := le_trans hle_sum (Finset.sum_le_sum hterm)
      _ = (s.range.card : ℝ) * (ε / (2 * N)) := by
          rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]
      _ < N * (ε / (2 * N)) := mul_lt_mul_of_pos_right (by simp only [N]; linarith) (by positivity)
      _ = ε / 2 := by field_simp [hN.ne']
      _ < 2 * ε / 3 := by linarith
  refine ⟨fw, hfw_cont, fLp, hfw_mem.coeFn_toLp, ?_⟩
  have htri : ‖f - fLp‖ ≤ ‖f - sLp‖ + ‖sLp - fLp‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (f - sLp) (sLp - fLp)
  linarith

/-- Density of `ClassicalWaveData` in `L^1(0, T; L^2(0, 1)) × H^1_\alpha × L^2(0, 1)`. -/
theorem exists_classicalWaveData_approx {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (hT : 0 < T) (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) :
    ∃ d : ℕ → ClassicalWaveData α hα0 hα2 T,
      Tendsto (fun n => (d n).f) atTop (𝓝 f) ∧
      Tendsto (fun n => (d n).u₀) atTop (𝓝 u₀) ∧
      Tendsto (fun n => (d n).u₁) atTop (𝓝 u₁) := by
  obtain ⟨U, hU_mem, hU_lim⟩ :=
    mem_closure_iff_seq_limit.mp (dense_domain_waveGenerator α hα0 hα2 (WithLp.toLp 2 (⟨u₀⟩, u₁)))
  have hf_ex : ∀ n : ℕ, ∃ (fw : ℝ → WeightedH1 α) (_ : Continuous fw) (fLp : L1L2Space T),
      (∀ᵐ t ∂volume.restrict (timeIoo T), fLp t = (fw t).val) ∧
        ‖f - fLp‖ < 1 / ((n : ℝ) + 1) := fun n =>
    exists_continuous_weightedH1_approx_L1 hα0 hT f (by positivity)
  let d : ℕ → ClassicalWaveData α hα0 hα2 T := fun n =>
    { u₀ := (WithLp.fst (U n)).toH1
      u₁ := WithLp.snd (U n)
      hinit := by
        have heq : (WithLp.toLp 2 (⟨(WithLp.fst (U n)).toH1⟩, WithLp.snd (U n)) :
            WaveState α hα0 hα2) = U n :=
          (WithLp.ofLp_injective 2) (Prod.ext (EnergyH1.ext rfl) rfl)
        rw [heq]; exact hU_mem n
      fw := (hf_ex n).choose
      hfw_cont := (hf_ex n).choose_spec.choose
      f := (hf_ex n).choose_spec.choose_spec.choose
      hf_ae := (hf_ex n).choose_spec.choose_spec.choose_spec.1 }
  refine ⟨d, ?_, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact lt_trans (lt_of_lt_of_le (hf_ex n).choose_spec.choose_spec.choose_spec.2 hle) hN
  · exact ((continuous_toH1_fst hα0 hα2).continuousAt.tendsto.comp hU_lim : _)
  · exact ((WithLp.sndL 2 ℝ (EnergyH1 α hα0 hα2) L2Unit).continuous.continuousAt.tendsto.comp
      hU_lim : _)

/-- Existence of weak solutions: for all `(f, u₀, u₁)`, `(weakSol, weakSolDeriv)` is a weak
solution of the 1D degenerate wave equation on `[0, T]`. -/
theorem weakSol_isWeakSolution {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit) :
    IsWeakSolution hα0 hα2 f u₀ u₁
      (weakSol hα0 hα2 f u₀ u₁) (weakSolDeriv hα0 hα2 f u₀ u₁) := by
  obtain ⟨d, hfd, hu₀d, hu₁d⟩ := exists_classicalWaveData_approx hα0 hα2 hT f u₀ u₁
  let u := weakSol hα0 hα2 f u₀ u₁
  let u_t := weakSolDeriv hα0 hα2 f u₀ u₁
  let un := fun n => weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁
  let u_tn := fun n => weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁
  let δ : ℕ → ℝ := fun n =>
    ‖(WithLp.toLp 2 (⟨(d n).u₀ - u₀⟩, (d n).u₁ - u₁) : WaveState α hα0 hα2)‖ + ‖(d n).f - f‖
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (d n).u₀ - u₀) atTop (𝓝 0) := by
      simpa [sub_self] using hu₀d.sub (tendsto_const_nhds (x := u₀))
    have h2 : Tendsto (fun n => (d n).u₁ - u₁) atTop (𝓝 0) := by
      simpa [sub_self] using hu₁d.sub (tendsto_const_nhds (x := u₁))
    have h3 : Tendsto (fun n => (d n).f - f) atTop (𝓝 0) := by
      simpa [sub_self] using hfd.sub (tendsto_const_nhds (x := f))
    have hstate : Tendsto
        (fun n => (WithLp.toLp 2 (⟨(d n).u₀ - u₀⟩, (d n).u₁ - u₁) : WaveState α hα0 hα2))
        atTop (𝓝 0) := by
      have h0 : (WithLp.toLp 2 (⟨(0 : WeightedH1 α)⟩, (0 : L2Unit)) : WaveState α hα0 hα2) = 0 :=
        rfl
      have hc := (continuous_mk_waveState hα0 hα2).continuousAt.tendsto.comp (h1.prodMk_nhds h2)
      simpa only [Function.comp_def, h0] using hc
    simpa [δ] using hstate.norm.add h3.norm
  have hdiff_bound : ∀ n, ∀ t ∈ Set.Icc 0 T,
      ‖u_tn n t - u_t t‖ ≤ δ n ∧ ‖(un n t - u t).wDeriv‖ ≤ δ n := fun n t ht => by
    set dU := waveDuhamel hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t - waveDuhamel hα0 hα2 f u₀ u₁ t
    have hle : ‖dU‖ ≤ δ n := by
      have h := norm_waveDuhamel_le hα0 hα2 ((d n).f - f) ((d n).u₀ - u₀) ((d n).u₁ - u₁) ht.1 ht.2
      rwa [waveDuhamel_sub hα0 hα2 (d n).f f (d n).u₀ u₀ (d n).u₁ u₁ ht.2] at h
    have hsq : ‖(un n t - u t).wDeriv‖ ^ 2 + ‖u_tn n t - u_t t‖ ^ 2 = ‖dU‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have h1 : ‖WithLp.fst dU‖ = ‖(un n t - u t).wDeriv‖ := by rw [EnergyH1.norm_eq]; rfl
      rw [h1]; rfl
    have hδ0 : 0 ≤ δ n := add_nonneg (norm_nonneg _) (norm_nonneg _)
    exact ⟨le_of_sq_le_sq (by nlinarith [sq_nonneg ‖(un n t - u t).wDeriv‖, norm_nonneg dU]) hδ0,
      le_of_sq_le_sq (by nlinarith [sq_nonneg ‖u_tn n t - u_t t‖, norm_nonneg dU]) hδ0⟩
  refine ⟨continuousOn_weakSol hα0 hα2 hT f u₀ u₁,
    continuousOn_weakSolDeriv hα0 hα2 hT f u₀ u₁, ?_,
    weakSol_zero_time hα0 hα2 f u₀ u₁, ?_⟩
  · intro t ht
    have hlim_lhs : Tendsto (fun n => (un n t).val) atTop (𝓝 (u t).val) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      let K : ℝ := Real.sqrt ((2 - α)⁻¹)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hδ.const_mul K)
      have hhp := (un n t - u t).hardy_poincare hα0 hα2
      have hw := (hdiff_bound n t ht).2
      have hδ0 : 0 ≤ δ n := add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsq : ‖(un n t).val - (u t).val‖ ^ 2 ≤ (K * δ n) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← WeightedH1.val_sub]
        calc ‖(un n t - u t).val‖ ^ 2 ≤ (2 - α)⁻¹ * ‖(un n t - u t).wDeriv‖ ^ 2 := hhp
          _ ≤ (2 - α)⁻¹ * (δ n) ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (un n t - u t).wDeriv])
                (by positivity)
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hδ0)
    have hlim_u₀ : Tendsto (fun n => (d n).u₀.val) atTop (𝓝 u₀.val) := by
      simpa only [Function.comp_def, WeightedH1.valL_apply] using
        WeightedH1.valL.continuous.continuousAt.tendsto.comp hu₀d
    have hlim_int : Tendsto (fun n => ∫ s in (0 : ℝ)..t, u_tn n s) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, u_t s)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hδ.const_mul t)
      have hn : IntervalIntegrable (u_tn n) volume 0 t :=
        ((continuousOn_weakSolDeriv hα0 hα2 hT (d n).f (d n).u₀ (d n).u₁).mono
          (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hu : IntervalIntegrable u_t volume 0 t :=
        ((continuousOn_weakSolDeriv hα0 hα2 hT f u₀ u₁).mono
          (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      rw [← intervalIntegral.integral_sub hn hu]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := δ n)
        (f := fun s => u_tn n s - u_t s) (a := 0) (b := t) fun s hs => by
          rw [Set.uIoc_of_le ht.1] at hs
          exact (hdiff_bound n s ⟨hs.1.le, hs.2.trans ht.2⟩).1
      simpa [abs_of_nonneg ht.1, mul_comm] using hle
    have heq_n : ∀ n, (un n t).val = (d n).u₀.val + ∫ s in (0 : ℝ)..t, u_tn n s :=
      fun n => (classicalWaveData_isWeakSolution hα0 hα2 hT (d n)).2.2.1 t ht
    simp_rw [heq_n] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs (hlim_u₀.add hlim_int)
  · intro φ φ_t hφ
    have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo T
    have hφw := memLp_wDeriv_of_memLp hφ.1
    have hφt_int : IntegrableOn (fun t => ‖φ_t t‖) (timeIoo T) volume :=
      (hφ.2.1.integrable one_le_two).norm
    have hφw_int : IntegrableOn (fun t => ‖(φ t).wDeriv‖) (timeIoo T) volume :=
      (hφw.integrable one_le_two).norm
    have hlim_L : Tendsto
        (fun n => (∫ t in timeIoo T, (-⟪u_tn n t, φ_t t⟫_ℝ + energyBilin α (un n t) (φ t))) -
          ⟪(d n).u₁, (φ 0).val⟫_ℝ)
        atTop
        (𝓝 ((∫ t in timeIoo T, (-⟪u_t t, φ_t t⟫_ℝ + energyBilin α (u t) (φ t))) -
          ⟪u₁, (φ 0).val⟫_ℝ)) := by
      refine Tendsto.sub ?_ ?_
      · rw [tendsto_iff_norm_sub_tendsto_zero]
        let Cφ : ℝ := ∫ t in timeIoo T, (‖φ_t t‖ + ‖(φ t).wDeriv‖)
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hδ.mul_const Cφ)
        have hint_pair : ∀ (v : ℝ → WeightedH1 α) (v_t : ℝ → L2Unit),
            ContinuousOn v (Set.Icc 0 T) → ContinuousOn v_t (Set.Icc 0 T) →
            IntegrableOn (fun t => -⟪v_t t, φ_t t⟫_ℝ + energyBilin α (v t) (φ t))
              (timeIoo T) volume := fun v v_t hv hvt => by
          simp_rw [energyBilin_apply]
          exact (integrableOn_inner_of_memLp_two (memLp_two_of_continuousOn hvt) hφ.2.1).neg.add
            (integrableOn_inner_of_memLp_two (memLp_two_of_continuousOn (continuousOn_wDeriv hv))
              hφw)
        have hint_n := hint_pair (un n) (u_tn n)
          (continuousOn_weakSol hα0 hα2 hT (d n).f (d n).u₀ (d n).u₁)
          (continuousOn_weakSolDeriv hα0 hα2 hT (d n).f (d n).u₀ (d n).u₁)
        have hint_u := hint_pair u u_t (continuousOn_weakSol hα0 hα2 hT f u₀ u₁)
          (continuousOn_weakSolDeriv hα0 hα2 hT f u₀ u₁)
        rw [← integral_sub hint_n hint_u]
        calc ‖∫ t in timeIoo T,
              ((-⟪u_tn n t, φ_t t⟫_ℝ + energyBilin α (un n t) (φ t)) -
                (-⟪u_t t, φ_t t⟫_ℝ + energyBilin α (u t) (φ t)))‖
            ≤ ∫ t in timeIoo T,
              ‖(-⟪u_tn n t, φ_t t⟫_ℝ + energyBilin α (un n t) (φ t)) -
                (-⟪u_t t, φ_t t⟫_ℝ + energyBilin α (u t) (φ t))‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ t in timeIoo T, δ n * (‖φ_t t‖ + ‖(φ t).wDeriv‖) := by
              refine integral_mono_ae (hint_n.sub hint_u).norm
                ((hφt_int.add hφw_int).const_mul _) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              have hsimp : (-⟪u_tn n t, φ_t t⟫_ℝ + energyBilin α (un n t) (φ t)) -
                  (-⟪u_t t, φ_t t⟫_ℝ + energyBilin α (u t) (φ t)) =
                  -⟪u_tn n t - u_t t, φ_t t⟫_ℝ + ⟪(un n t - u t).wDeriv, (φ t).wDeriv⟫_ℝ := by
                simp only [energyBilin_apply, inner_sub_left, WeightedH1.wDeriv_sub]; ring
              rw [hsimp]
              have hb := hdiff_bound n t (Set.Ioo_subset_Icc_self ht)
              calc ‖-⟪u_tn n t - u_t t, φ_t t⟫_ℝ + ⟪(un n t - u t).wDeriv, (φ t).wDeriv⟫_ℝ‖
                  ≤ ‖-⟪u_tn n t - u_t t, φ_t t⟫_ℝ‖ + ‖⟪(un n t - u t).wDeriv, (φ t).wDeriv⟫_ℝ‖ :=
                    norm_add_le _ _
                _ ≤ ‖u_tn n t - u_t t‖ * ‖φ_t t‖ + ‖(un n t - u t).wDeriv‖ * ‖(φ t).wDeriv‖ := by
                    rw [norm_neg]
                    exact add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
                _ ≤ δ n * ‖φ_t t‖ + δ n * ‖(φ t).wDeriv‖ :=
                    add_le_add (mul_le_mul_of_nonneg_right hb.1 (norm_nonneg _))
                      (mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _))
                _ = δ n * (‖φ_t t‖ + ‖(φ t).wDeriv‖) := by ring
          _ = δ n * Cφ := integral_const_mul _ _
      · have hc : Continuous (fun v : L2Unit => ⟪v, (φ 0).val⟫_ℝ) :=
          (innerSL ℝ (φ 0).val).continuous.congr fun v => by
            rw [innerSL_apply_apply, real_inner_comm]
        exact hc.continuousAt.tendsto.comp hu₁d
    have hlim_R : Tendsto (fun n => ∫ t in timeIoo T, ⟪(d n).f t, (φ t).val⟫_ℝ) atTop
        (𝓝 (∫ t in timeIoo T, ⟪f t, (φ t).val⟫_ℝ)) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ.continuousOn_val hT.le)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hfn0 : Tendsto (fun n => ‖(d n).f - f‖ * M) atTop (𝓝 0) := by
        simpa [sub_self] using ((hfd.sub (tendsto_const_nhds (x := f))).norm).mul_const M
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hfn0
      rw [← integral_sub (integrableOn_inner_L1_continuousOn (d n).f (hφ.continuousOn_val hT.le))
        (integrableOn_inner_L1_continuousOn f (hφ.continuousOn_val hT.le))]
      have hae : ∀ᵐ t ∂volume.restrict (timeIoo T),
          ⟪(d n).f t, (φ t).val⟫_ℝ - ⟪f t, (φ t).val⟫_ℝ = ⟪((d n).f - f) t, (φ t).val⟫_ℝ := by
        filter_upwards [Lp.coeFn_sub (d n).f f] with t ht; rw [ht, Pi.sub_apply, inner_sub_left]
      rw [integral_congr_ae hae]
      calc ‖∫ t in timeIoo T, ⟪((d n).f - f) t, (φ t).val⟫_ℝ‖
          ≤ ∫ t in timeIoo T, ‖⟪((d n).f - f) t, (φ t).val⟫_ℝ‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in timeIoo T, ‖((d n).f - f) t‖ * M := by
            refine integral_mono_ae
              (integrableOn_inner_L1_continuousOn ((d n).f - f) (hφ.continuousOn_val hT.le)).norm
              (((Lp.memLp ((d n).f - f)).integrable le_rfl).norm.mul_const M) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            exact le_trans (abs_real_inner_le_norm _ _)
              (mul_le_mul_of_nonneg_left (hM t (Set.Ioo_subset_Icc_self ht)) (norm_nonneg _))
        _ = ‖(d n).f - f‖ * M := by rw [integral_mul_const, ← L1.norm_eq_integral_norm]
    have heq_n : ∀ n,
        (∫ t in timeIoo T, (-⟪u_tn n t, φ_t t⟫_ℝ + energyBilin α (un n t) (φ t))) -
          ⟪(d n).u₁, (φ 0).val⟫_ℝ = ∫ t in timeIoo T, ⟪(d n).f t, (φ t).val⟫_ℝ :=
      fun n => (classicalWaveData_isWeakSolution hα0 hα2 hT (d n)).2.2.2.2 φ φ_t hφ
    simp_rw [heq_n] at hlim_L
    exact tendsto_nhds_unique hlim_L hlim_R

/-- The backward weak solution `(backwardWeakSol, backwardWeakSolDeriv)` is an admissible
weak test pair on `(0, T)`. -/
theorem backwardWeakSol_isWeakTestFun {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ}
    (hT : 0 < T) (F : L1L2Space T) :
    IsWeakTestFun α T (backwardWeakSol hα0 hα2 F) (backwardWeakSolDeriv hα0 hα2 F) := by
  refine ⟨memLp_two_of_continuousOn (continuousOn_backwardWeakSol hα0 hα2 hT F),
    memLp_two_of_continuousOn (continuousOn_backwardWeakSolDeriv hα0 hα2 hT F), ?_⟩
  intro t ht
  have hw := (weakSol_isWeakSolution hα0 hα2 hT (timeReverseL1 T F) 0 0).2.2.1 (T - t)
    ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  simp only [backwardWeakSol, backwardWeakSolDeriv, WeightedH1.val_zero, zero_add] at hw ⊢
  rw [hw, intervalIntegral.integral_neg, neg_neg,
    intervalIntegral.integral_comp_sub_left
      (fun s => weakSolDeriv hα0 hα2 (timeReverseL1 T F) 0 0 s) T]
  simp

/-! ### Uniqueness of Weak Solutions and Proposition 2.1 -/

/-- Uniqueness of weak solutions (Definition 2) on `[0, T]` for `T > 0`. -/
theorem isWeakSolution_unique {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    {f : L1L2Space T} {u₀ : WeightedH1 α} {u₁ : L2Unit}
    {u v : ℝ → WeightedH1 α} {u_t v_t : ℝ → L2Unit}
    (hu : IsWeakSolution hα0 hα2 f u₀ u₁ u u_t)
    (hv : IsWeakSolution hα0 hα2 f u₀ u₁ v v_t) :
    Set.EqOn u v (Set.Icc 0 T) ∧ Set.EqOn u_t v_t (Set.Icc 0 T) := by
  let _ : CompleteSpace (WeightedH1 α) := WeightedH1.completeSpace hα0 hα2
  have hw := hu.sub hT.le hv
  rw [sub_self, sub_self, sub_self] at hw
  let w : ℝ → WeightedH1 α := u - v
  let w_t : ℝ → L2Unit := u_t - v_t
  have hw_Ioo : ∀ s ∈ Set.Ioo 0 T, w s = 0 := fun s hs => by
    let φ : ℝ → WeightedH1 α := fun t => if t ≤ s then ∫ τ in t..s, w τ else 0
    let φ_t : ℝ → L2Unit := fun t => if t ≤ s then -(w t).val else 0
    have hws : ContinuousOn w (Set.Icc 0 s) := hw.1.mono (Set.Icc_subset_Icc_right hs.2.le)
    have hwts : ContinuousOn w_t (Set.Icc 0 s) := hw.2.1.mono (Set.Icc_subset_Icc_right hs.2.le)
    have hcont_l : ContinuousOn (fun t => ∫ τ in t..s, w τ) (Set.Icc 0 s) := by
      have hint : IntegrableOn w (Set.uIcc 0 s) volume := by
        rw [Set.uIcc_of_le hs.1.le]; exact hws.integrableOn_compact isCompact_Icc
      have h := intervalIntegral.continuousOn_primitive_interval_left hint
      rwa [Set.uIcc_of_le hs.1.le] at h
    have hφ_test : IsWeakTestFun α T φ φ_t := by
      have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo T
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_l
        have hind : φ = (Set.Iic s).indicator (fun t => ∫ τ in t..s, w τ) := by
          funext t; by_cases hts : t ≤ s <;> simp [φ, hts]
        have hmeas : AEStronglyMeasurable φ (volume.restrict (timeIoo T)) := by
          rw [hind, aestronglyMeasurable_indicator_iff measurableSet_Iic,
            Measure.restrict_restrict measurableSet_Iic]
          have hinter : Set.Iic s ∩ timeIoo T = Set.Ioc 0 s := by
            ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
            exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, lt_of_le_of_lt h2 hs.2⟩⟩
          rw [hinter, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact (hcont_l.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
        refine MemLp.of_bound hmeas (max C 0) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases hts : t ≤ s
        · simp only [φ, hts, ↓reduceIte]; exact le_trans (hC t ⟨ht.1.le, hts⟩) (le_max_left _ _)
        · simp [φ, hts]
      · have hcont_v : ContinuousOn (fun t => -(w t).val) (Set.Icc 0 T) :=
          (continuousOn_val hw.1).neg
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_v
        have hind : φ_t = (Set.Iic s).indicator (fun t => -(w t).val) := by
          funext t; by_cases hts : t ≤ s <;> simp [φ_t, hts]
        have hmeas : AEStronglyMeasurable φ_t (volume.restrict (timeIoo T)) := by
          rw [hind]
          exact ((hcont_v.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioo).indicator measurableSet_Iic
        refine MemLp.of_bound hmeas (max C 0) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases hts : t ≤ s
        · simp only [φ_t, hts, ↓reduceIte]
          exact le_trans (hC t (Set.Ioo_subset_Icc_self ht)) (le_max_left _ _)
        · simp [φ_t, hts]
      · intro t ht
        by_cases hts : t ≤ s
        · simp only [φ, hts, ↓reduceIte]
          have hts_int : IntervalIntegrable w volume t s :=
            (hw.1.mono (Set.Icc_subset_Icc ht.1 hs.2.le)).intervalIntegrable_of_Icc hts
          have hval := intervalIntegral_val hα0 hα2 hts_int
          have h1 : ∫ τ in t..s, φ_t τ = -(∫ τ in t..s, (w τ).val) := by
            rw [intervalIntegral.integral_of_le hts, intervalIntegral.integral_of_le hts,
              ← integral_neg]
            exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by simp [φ_t, hτ.2]
          have h2 : ∫ τ in s..T, φ_t τ = 0 := by
            rw [intervalIntegral.integral_of_le hs.2.le, setIntegral_congr_fun measurableSet_Ioc
              (g := fun _ => (0 : L2Unit)) (fun τ hτ => by simp [φ_t, not_le.mpr hτ.1]),
              integral_zero]
          have hint1 : IntervalIntegrable φ_t volume t s := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hts]
            exact (((continuousOn_val (hw.1.mono (Set.Icc_subset_Icc ht.1 hs.2.le))).neg
              |>.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self).congr_fun
              (fun τ hτ => by simp only [φ_t, hτ.2, ↓reduceIte]; rfl) measurableSet_Ioc
          have hint2 : IntervalIntegrable φ_t volume s T := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2.le]
            exact (integrableOn_zero (s := Set.Ioc s T) (μ := volume)).congr_fun
              (fun τ hτ => by simp [φ_t, not_le.mpr hτ.1]) measurableSet_Ioc
          rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2, add_zero,
            neg_neg, hval]
        · simp only [φ, hts, ↓reduceIte, WeightedH1.val_zero]
          have hlt : s < t := lt_of_not_ge hts
          rw [intervalIntegral.integral_of_le ht.2, setIntegral_congr_fun measurableSet_Ioc
            (g := fun _ => (0 : L2Unit))
            (fun τ hτ => by simp [φ_t, not_le.mpr (lt_trans hlt hτ.1)]), integral_zero, neg_zero]
    have hid := hw.2.2.2.2 φ φ_t hφ_test
    have hrhs0 : ∫ t in timeIoo T, ⟪(0 : L1L2Space T) t, (φ t).val⟫_ℝ = 0 := by
      have hae : ∀ᵐ t ∂volume.restrict (timeIoo T), ⟪(0 : L1L2Space T) t, (φ t).val⟫_ℝ = 0 := by
        filter_upwards [Lp.coeFn_zero L2Unit 1 (volume.restrict (timeIoo T))] with t ht
        rw [ht, Pi.zero_apply, inner_zero_left]
      rw [integral_congr_ae hae, integral_zero]
    rw [inner_zero_left, sub_zero, hrhs0] at hid
    have hsplit : ∫ t in timeIoo T, (-⟪w_t t, φ_t t⟫_ℝ + energyBilin α (w t) (φ t)) =
        (∫ t in (0 : ℝ)..s, ⟪w_t t, (w t).val⟫_ℝ) +
          ∫ t in (0 : ℝ)..s, energyBilin α (w t) (φ t) := by
      have hint_tot : IntegrableOn
          (fun t => -⟪w_t t, φ_t t⟫_ℝ + energyBilin α (w t) (φ t)) (timeIoo T) volume := by
        simp_rw [energyBilin_apply]
        exact (integrableOn_inner_of_memLp_two (memLp_two_of_continuousOn hw.2.1)
          hφ_test.2.1).neg.add
          (integrableOn_inner_of_memLp_two (memLp_two_of_continuousOn (continuousOn_wDeriv hw.1))
            (memLp_wDeriv_of_memLp hφ_test.1))
      have hunion : timeIoo T = Set.Ioo 0 s ∪ Set.Ico s T := by
        ext t; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
        refine ⟨fun ⟨h1, h2⟩ => (lt_or_ge t s).imp (fun h => ⟨h1, h⟩) (fun h => ⟨h, h2⟩), ?_⟩
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, lt_trans h2 hs.2⟩
        · exact ⟨lt_of_lt_of_le hs.1 h1, h2⟩
      have hdisj : Disjoint (Set.Ioo 0 s) (Set.Ico s T) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1 h1.2
      rw [hunion, setIntegral_union hdisj measurableSet_Ico
        (hint_tot.mono_set (hunion.symm ▸ Set.subset_union_left))
        (hint_tot.mono_set (hunion.symm ▸ Set.subset_union_right))]
      have hzero_right :
          ∫ t in Set.Ico s T, (-⟪w_t t, φ_t t⟫_ℝ + energyBilin α (w t) (φ t)) = 0 := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm, setIntegral_congr_fun measurableSet_Ioo
          (g := fun _ => (0 : ℝ)) (fun t ht => by simp [φ, φ_t, not_le.mpr ht.1]), integral_zero]
      rw [hzero_right, add_zero]
      have hcont_1 : ContinuousOn (fun t => ⟪w_t t, (w t).val⟫_ℝ) (Set.Icc 0 s) :=
        hwts.inner (continuousOn_val hws)
      have hcont_2 : ContinuousOn (fun t => energyBilin α (w t) (φ t)) (Set.Icc 0 s) :=
        ((continuousOn_wDeriv hws).inner (continuousOn_wDeriv hcont_l)).congr
          fun t ht => by simp only [φ, ht.2, ↓reduceIte, energyBilin_apply]
      rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hs.1.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
        ← integral_add
          ((hcont_1.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)
          ((hcont_2.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by simp [φ_t, ht.2.le]
    have hI1 : ∫ t in (0 : ℝ)..s, ⟪w_t t, (w t).val⟫_ℝ = (1 / 2 : ℝ) * ‖(w s).val‖ ^ 2 := by
      let F₁ : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ⟪(w t).val, (w t).val⟫_ℝ
      have hF₁_cont : ContinuousOn F₁ (Set.Icc 0 s) :=
        continuousOn_const.mul ((continuousOn_val hws).inner (continuousOn_val hws))
      have hF₁_deriv : ∀ t ∈ Set.Ioo 0 s, HasDerivAt F₁ (⟪w_t t, (w t).val⟫_ℝ) t := fun t ht => by
        have hd_w : HasDerivAt (fun r => (w r).val) (w_t t) t :=
          (hw.hasDerivWithinAt_val ⟨ht.1.le, ht.2.le.trans hs.2.le⟩).hasDerivAt
            (Icc_mem_nhds ht.1 (lt_trans ht.2 hs.2))
        have hd := (HasDerivAt.inner ℝ hd_w hd_w).const_mul (1 / 2 : ℝ)
        have hval : (1 / 2 : ℝ) * (⟪(w t).val, w_t t⟫_ℝ + ⟪w_t t, (w t).val⟫_ℝ) =
            ⟪w_t t, (w t).val⟫_ℝ := by rw [real_inner_comm (w t).val (w_t t)]; ring
        rwa [hval] at hd
      have hint1 : IntervalIntegrable (fun t => ⟪w_t t, (w t).val⟫_ℝ) volume 0 s :=
        (hwts.inner (continuousOn_val hws)).intervalIntegrable_of_Icc hs.1.le
      have hw0 : w 0 = 0 := hw.2.2.2.1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hF₁_cont hF₁_deriv hint1]
      simp [F₁, hw0]
    have hI2 : ∫ t in (0 : ℝ)..s, energyBilin α (w t) (φ t) = (1 / 2 : ℝ) * ‖(φ 0).wDeriv‖ ^ 2 := by
      let ψ : ℝ → L2Unit := fun t => ∫ τ in t..s, (w τ).wDeriv
      have hψ_eq : ∀ t ∈ Set.Icc 0 s, (φ t).wDeriv = ψ t := fun t ht => by
        simp only [φ, ht.2, ↓reduceIte, ψ]
        exact intervalIntegral_wDeriv hα0 hα2
          ((hw.1.mono (Set.Icc_subset_Icc ht.1 hs.2.le)).intervalIntegrable_of_Icc ht.2)
      have hψ_cont : ContinuousOn ψ (Set.Icc 0 s) := by
        have hint : IntegrableOn (fun τ => (w τ).wDeriv) (Set.uIcc 0 s) volume := by
          rw [Set.uIcc_of_le hs.1.le]
          exact (continuousOn_wDeriv hws).integrableOn_compact isCompact_Icc
        have h := intervalIntegral.continuousOn_primitive_interval_left hint
        rwa [Set.uIcc_of_le hs.1.le] at h
      let F₂ : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ⟪ψ t, ψ t⟫_ℝ
      have hF₂_cont : ContinuousOn F₂ (Set.Icc 0 s) :=
        continuousOn_const.mul (hψ_cont.inner hψ_cont)
      have hF₂_deriv : ∀ t ∈ Set.Ioo 0 s, HasDerivAt F₂ (-energyBilin α (w t) (φ t)) t :=
        fun t ht => by
          have hd_right := (hasDerivWithinAt_integral_Icc (continuousOn_wDeriv hw.1)
            ⟨ht.1.le, ht.2.le.trans hs.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 (lt_trans ht.2 hs.2))
          have hEq : ψ =ᶠ[𝓝 t] fun r => (∫ τ in (0 : ℝ)..s, (w τ).wDeriv) -
              ∫ τ in (0 : ℝ)..r, (w τ).wDeriv := by
            filter_upwards [Icc_mem_nhds ht.1 (lt_trans ht.2 hs.2)] with r hr
            have h0r : IntervalIntegrable (fun τ => (w τ).wDeriv) volume 0 r :=
              (continuousOn_wDeriv
                (hw.1.mono (Set.Icc_subset_Icc_right hr.2))).intervalIntegrable_of_Icc hr.1
            have hrs : IntervalIntegrable (fun τ => (w τ).wDeriv) volume r s := by
              rcases le_total r s with hle | hle
              · exact (continuousOn_wDeriv
                  (hw.1.mono (Set.Icc_subset_Icc hr.1 hs.2.le))).intervalIntegrable_of_Icc hle
              · exact ((continuousOn_wDeriv
                  (hw.1.mono (Set.Icc_subset_Icc hs.1.le hr.2))).intervalIntegrable_of_Icc hle).symm
            exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h0r hrs)
          have hd_ψ : HasDerivAt ψ (-(w t).wDeriv) t := by
            have h := ((hasDerivAt_const t (∫ τ in (0 : ℝ)..s, (w τ).wDeriv)).sub
              hd_right).congr_of_eventuallyEq hEq
            rwa [zero_sub] at h
          have hd := (HasDerivAt.inner ℝ hd_ψ hd_ψ).const_mul (1 / 2 : ℝ)
          have hval : (1 / 2 : ℝ) * (⟪ψ t, -(w t).wDeriv⟫_ℝ + ⟪-(w t).wDeriv, ψ t⟫_ℝ) =
              -energyBilin α (w t) (φ t) := by
            rw [energyBilin_apply, hψ_eq t ⟨ht.1.le, ht.2.le⟩, inner_neg_right, inner_neg_left,
              real_inner_comm (ψ t) (w t).wDeriv]; ring
          rwa [hval] at hd
      have hint2 : IntervalIntegrable (fun t => -energyBilin α (w t) (φ t)) volume 0 s := by
        have hc : ContinuousOn (fun t => -⟪(w t).wDeriv, ψ t⟫_ℝ) (Set.Icc 0 s) :=
          ((continuousOn_wDeriv hws).inner hψ_cont).neg
        exact (hc.congr fun t ht => by
          simp [energyBilin_apply, hψ_eq t ht]).intervalIntegrable_of_Icc hs.1.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hF₂_cont
        hF₂_deriv hint2
      rw [intervalIntegral.integral_neg] at hftc
      have hψs : ψ s = 0 := intervalIntegral.integral_same
      simp only [F₂, hψs, real_inner_self_eq_norm_sq, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_sub,
        ← hψ_eq 0 ⟨le_rfl, hs.1.le⟩] at hftc
      linarith
    rw [hsplit, hI1, hI2] at hid
    have hval0 : (w s).val = 0 := by
      rw [← norm_eq_zero]; nlinarith [norm_nonneg (w s).val, sq_nonneg ‖(φ 0).wDeriv‖]
    exact weightedH1_val_injective (hval0.trans WeightedH1.val_zero.symm)
  have hw_Icc : Set.EqOn w 0 (Set.Icc 0 T) := by
    intro t ht
    by_cases h0 : t = 0
    · rw [h0]; exact hw.2.2.2.1
    · by_cases hT' : t = T
      · rw [hT']
        have hT_cl : T ∈ closure (Set.Ioo (0 : ℝ) T) := by
          rw [closure_Ioo hT.ne]; exact ⟨hT.le, le_rfl⟩
        have hlim : Tendsto w (𝓝[Set.Ioo 0 T] T) (𝓝 (w T)) :=
          (hw.1 T ⟨hT.le, le_rfl⟩).mono_left (nhdsWithin_mono T Set.Ioo_subset_Icc_self)
        have hlim0 : Tendsto w (𝓝[Set.Ioo 0 T] T) (𝓝 0) :=
          tendsto_const_nhds.congr'
            (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hw_Ioo s hs).symm)
        have _ : (𝓝[Set.Ioo (0 : ℝ) T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hT_cl
        exact tendsto_nhds_unique hlim hlim0
      · exact hw_Ioo t ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 hT'⟩
  have hwt_Icc : Set.EqOn w_t 0 (Set.Icc 0 T) := fun t ht => by
    have hd1 := hw.hasDerivWithinAt_val ht
    have hd0 : HasDerivWithinAt (fun s => (w s).val) (0 : L2Unit) (Set.Icc 0 T) t :=
      (hasDerivWithinAt_const t (Set.Icc 0 T) (0 : L2Unit)).congr
        (fun s hs => by rw [hw_Icc hs, Pi.zero_apply, WeightedH1.val_zero])
        (by rw [hw_Icc ht, Pi.zero_apply, WeightedH1.val_zero])
    exact (hd1.derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
      (hd0.derivWithin (uniqueDiffOn_Icc hT t ht))
  exact ⟨fun t ht => sub_eq_zero.mp (hw_Icc ht), fun t ht => sub_eq_zero.mp (hwt_Icc ht)⟩

/-- Proposition 2.1 (`\label{well-pos}`, `\eqref{ineq1}`, `arXiv:2209.02108`, lines 533-539):
existence, uniqueness, and uniform-in-time energy bound for weak solutions. -/
theorem prop_well_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit),
        IsWeakSolution hα0 hα2 f u₀ u₁ (weakSol hα0 hα2 f u₀ u₁)
          (weakSolDeriv hα0 hα2 f u₀ u₁) ∧
        (∀ u u_t, IsWeakSolution hα0 hα2 f u₀ u₁ u u_t →
          Set.EqOn u (weakSol hα0 hα2 f u₀ u₁) (Set.Icc 0 T) ∧
          Set.EqOn u_t (weakSolDeriv hα0 hα2 f u₀ u₁) (Set.Icc 0 T)) ∧
        (∀ t ∈ Set.Icc 0 T,
          ‖weakSolDeriv hα0 hα2 f u₀ u₁ t‖ ^ 2 + ‖weakSol hα0 hα2 f u₀ u₁ t‖ ^ 2 ≤
            C * (‖f‖ ^ 2 + ‖u₀‖ ^ 2 + ‖u₁‖ ^ 2)) := by
  have h2α : 0 < 2 - α := by linarith
  refine ⟨4 * (1 + (2 - α)⁻¹), by positivity, fun f u₀ u₁ => ?_⟩
  have hsol := weakSol_isWeakSolution hα0 hα2 hT f u₀ u₁
  refine ⟨hsol, fun u u_t hu => isWeakSolution_unique hα0 hα2 hT hu hsol, fun t ht => ?_⟩
  have hE := waveEnergy_le hα0 hα2 f u₀ u₁ ht
  simp only [waveEnergy, weakSol_zero_time, weakSolDeriv_zero_time] at hE
  have hhp := (weakSol hα0 hα2 f u₀ u₁ t).norm_sq_le_wDeriv_sq hα0 hα2
  have hw0 : ‖u₀.wDeriv‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by
    have := u₀.norm_wDeriv_le; nlinarith [norm_nonneg u₀.wDeriv, norm_nonneg u₀]
  have hK1 : 1 ≤ 1 + (2 - α)⁻¹ := by linarith [inv_pos.mpr h2α]
  have hsum : ‖weakSolDeriv hα0 hα2 f u₀ u₁ t‖ ^ 2 + ‖weakSol hα0 hα2 f u₀ u₁ t‖ ^ 2 ≤
      (1 + (2 - α)⁻¹) *
        (‖weakSolDeriv hα0 hα2 f u₀ u₁ t‖ ^ 2 + ‖(weakSol hα0 hα2 f u₀ u₁ t).wDeriv‖ ^ 2) := by
    nlinarith [sq_nonneg ‖weakSolDeriv hα0 hα2 f u₀ u₁ t‖]
  nlinarith [sq_nonneg ‖f‖, sq_nonneg ‖u₀‖, sq_nonneg ‖u₁‖]

end Papers.arxiv_2209_02108
