module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

/-!
# Problem Definitions: Interval Sobolev Curves, Factored Lagrangians, and Lavrentiev Gap

This module formalizes the core definitions and foundational equivalences from Sections 2.1–2.6
of Carlo Mariconda, *Avoidance of the Lavrentiev gap for one-dimensional non autonomous
functionals with state constraints* (`arXiv:2201.07222v1`), proved under standard Lean axioms.

We work on Euclidean trajectories `y : ℝ → EuclideanSpace ℝ (Fin n)` over a closed bounded
interval `I = [t, T]` with Borel integrands of factored form `L(s, y, v) = Λ(s, y, v) Ψ(s, y)`
valued in `ℝ≥0∞`.

## Main declarations

* `Papers.«arxiv-2201.07222».MemW1pInterval`,
  `Papers.«arxiv-2201.07222».IsLipschitzCurveOn`,
  `Papers.«arxiv-2201.07222».TendstoInW1pInterval`,
  `Papers.«arxiv-2201.07222».memW1pInterval_iff_forall_coord_existsUnique_w1p`:
  interval Sobolev and Lipschitz trajectory predicates on `[t, T]` and their coordinatewise
  characterization via `TauCeti.W1p` and `TauCeti.W1p.intervalRepresentativeL`.
* `Papers.«arxiv-2201.07222».factoredEnergy`,
  `Papers.«arxiv-2201.07222».effectiveDom`,
  `Papers.«arxiv-2201.07222».ambientDomCompl`,
  `Papers.«arxiv-2201.07222».IsFactoredLagrangianOn`,
  `Papers.«arxiv-2201.07222».exists_stateVelDom_iff`:
  the `[0, +∞]`-valued factored energy functional, effective domain `Dom(Λ)`, relative complement
  in `[t, T] × ℝⁿ × ℝⁿ`, and Basic Assumptions including time-invariance of `Dom(Λ)`.
* `Papers.«arxiv-2201.07222».HasConditionSOn`,
  `Papers.«arxiv-2201.07222».hasConditionSOn_of_autonomous`,
  `Papers.«arxiv-2201.07222».HasStarShapedVelDom`,
  `Papers.«arxiv-2201.07222».IsRadiallyConvexVelOn`,
  `Papers.«arxiv-2201.07222».HasStructurePropsOn`:
  Mariconda's local Lipschitz Condition (S) in the time variable and Structure Assumptions on `Λ`.
* `Papers.«arxiv-2201.07222».oneEndpointTraj`,
  `Papers.«arxiv-2201.07222».rightEndpointTraj`,
  `Papers.«arxiv-2201.07222».twoEndpointTraj`,
  `Papers.«arxiv-2201.07222».NoLavrentievGapAt`,
  `Papers.«arxiv-2201.07222».NoLavrentievPhenomenon`,
  `Papers.«arxiv-2201.07222».noLavrentievPhenomenon_of_forall_noLavrentievGapAt`:
  state-constrained trajectory classes, absence of the Lavrentiev gap at `y`, absence of the
  Lavrentiev phenomenon, and the implication from trajectory-level gap avoidance to phenomenon
  avoidance.

## Source correspondence

* Section 2.1 (Basic Assumptions): `factoredEnergy`, `effectiveDom`, `ambientDomCompl`,
  `IsFactoredLagrangianOn`, `exists_stateVelDom_iff`.
* Section 2.2 (Notation, `W^{1,p}(I; ℝⁿ)` and `Lip(I; ℝⁿ)`): `MemW1pInterval`,
  `memW1pInterval_iff_forall_coord_existsUnique_w1p`, `IsLipschitzCurveOn`,
  `TendstoInW1pInterval`.
* Sections 2.3–2.4 (`\label{defi:Lav}`, `\eqref{tag:Lavrentievdefi}`, Remark 2.2):
  `oneEndpointTraj`, `rightEndpointTraj`, `twoEndpointTraj`, `NoLavrentievGapAt`,
  `NoLavrentievPhenomenon`, `noLavrentievPhenomenon_of_forall_noLavrentievGapAt`.
* Section 2.5 (Condition (S), `\eqref{tag:H3}`, Remark 2.4):
  `HasConditionSOn`, `hasConditionSOn_of_autonomous`.
* Section 2.6 (Structure Assumptions, `\eqref{tag:starshaped}`, `\eqref{tag:R}`):
  `HasStarShapedVelDom`, `IsRadiallyConvexVelOn`, `HasStructurePropsOn`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Interval Sobolev and Lipschitz Curves -/

section SobolevAndLipschitz

/-- Membership of a Euclidean curve `y : ℝ → EuclideanSpace ℝ (Fin n)` in the interval Sobolev
class `W^{1,p}([t, T]; ℝⁿ)`: `y` is absolutely continuous on `[t, T]` and its classical
derivative belongs to `Lᵖ([t, T])`. -/
def MemW1pInterval (p t T : ℝ) {n : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  AbsolutelyContinuousOnInterval y t T ∧
    MemLp (deriv y) (ENNReal.ofReal p) (volume.restrict (Icc t T))

theorem memW1pInterval_def (p t T : ℝ) {n : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    MemW1pInterval p t T y =
      (AbsolutelyContinuousOnInterval y t T ∧
        MemLp (deriv y) (ENNReal.ofReal p) (volume.restrict (Icc t T))) := by
  rfl

@[simp, grind =]
theorem memW1pInterval_iff {p t T : ℝ} {n : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin n)} :
    MemW1pInterval p t T y ↔
      AbsolutelyContinuousOnInterval y t T ∧
        MemLp (deriv y) (ENNReal.ofReal p) (volume.restrict (Icc t T)) := by
  rfl

/-- Every curve in `MemW1pInterval p t T` (`t ≤ T`) is continuous on `Icc t T`. -/
theorem MemW1pInterval.continuousOn {p t T : ℝ} {n : ℕ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : MemW1pInterval p t T y) (htT : t ≤ T) :
    ContinuousOn y (Icc t T) :=
  uIcc_of_le htT ▸ (memW1pInterval_iff.mp hy).1.continuousOn

/-- Every curve in `MemW1pInterval p t T` (`t ≤ T`) belongs to `Lᵖ([t, T])`. -/
theorem MemW1pInterval.memLp {p t T : ℝ} {n : ℕ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : MemW1pInterval p t T y) (htT : t ≤ T) :
    MemLp y (ENNReal.ofReal p) (volume.restrict (Icc t T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hy.continuousOn htT)
  have hfin : IsFiniteMeasure (volume.restrict (Icc t T)) :=
    ⟨(Measure.restrict_apply_univ _).trans_lt measure_Icc_lt_top⟩
  exact MemLp.of_bound ((hy.continuousOn htT).aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hC))

/-- For `1 ≤ p` and `t ≤ T`, every curve in `MemW1pInterval p t T` has integrable derivative on
`Icc t T`. -/
theorem MemW1pInterval.integrableOn_deriv {p t T : ℝ} {n : ℕ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : MemW1pInterval p t T y) (hp : 1 ≤ p)
    (htT : t ≤ T) : IntegrableOn (deriv y) (Icc t T) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc t T)) :=
    ⟨by rw [Measure.restrict_apply_univ, ← uIcc_of_le htT]; exact isCompact_uIcc.measure_lt_top⟩
  exact (memW1pInterval_iff.mp hy).2.integrable (ENNReal.one_le_ofReal.mpr hp)

private def coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ)

private lemma ae_deriv_coord_eq {t T : ℝ} {n : ℕ} (htT : t ≤ T)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : AbsolutelyContinuousOnInterval y t T) (i : Fin n) :
    deriv (fun s ↦ y s i) =ᵐ[volume.restrict (Ioo t T)] fun s ↦ deriv y s i := by
  have hdiff : ∀ᵐ s, s ∈ Icc t T → DifferentiableAt ℝ y s := by
    simpa [uIcc_of_le htT] using hy.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hdiff] with s hs hsIoo
  have hproj : HasDerivAt ((coordCLM i) ∘ y) ((coordCLM i) (deriv y s)) s :=
    (coordCLM i).hasFDerivAt.comp_hasDerivAt s (hs (Ioo_subset_Icc_self hsIoo)).hasDerivAt
  exact hproj.deriv

/-- Coordinatewise characterization of `MemW1pInterval p t T y` (`t < T`, `1 ≤ p`) via
`TauCeti.W1p` classes on `(t, T)` and their continuous representatives
`TauCeti.W1p.intervalRepresentativeL`. -/
theorem memW1pInterval_iff_forall_coord_existsUnique_w1p {p t T : ℝ} {n : ℕ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (htT : t < T) (hp : 1 ≤ p) :
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    MemW1pInterval p t T y ↔
      AbsolutelyContinuousOnInterval y t T ∧
        ∀ i : Fin n, ∃! u : TauCeti.W1p volume ⟨Ioo t T, isOpen_Ioo⟩ (ENNReal.ofReal p),
          ∀ s : Icc t T, TauCeti.W1p.intervalRepresentativeL htT u s = y s i := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [memW1pInterval_iff]
  constructor
  · rintro ⟨hy_ac, hy_lp⟩
    refine ⟨hy_ac, fun i ↦ ?_⟩
    have hf_ac : AbsolutelyContinuousOnInterval (fun s ↦ y s i) t T :=
      (coordCLM i).lipschitzWith.comp_absolutelyContinuousOnInterval hy_ac
    have hproj_lp :
        MemLp (fun s ↦ deriv y s i) (ENNReal.ofReal p) (volume.restrict (Ioo t T)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact (coordCLM i).comp_memLp' hy_lp
    have hdf_lp :
        MemLp (deriv (fun s ↦ y s i)) (ENNReal.ofReal p) (volume.restrict (Ioo t T)) :=
      hproj_lp.ae_eq (ae_deriv_coord_eq htT.le hy_ac i).symm
    exact TauCeti.W1p.existsUnique_intervalRepresentativeL_eq htT hf_ac hdf_lp
  · rintro ⟨hy_ac, hcoord⟩
    refine ⟨hy_ac, ?_⟩
    have hcoord_lp : ∀ i : Fin n,
        MemLp (fun s ↦ deriv y s i) (ENNReal.ofReal p) (volume.restrict (Icc t T)) := by
      intro i
      obtain ⟨u, hu, -⟩ := hcoord i
      let w : C(Icc t T, ℝ) := ⟨fun s ↦ y s i,
        ((coordCLM i).continuous.comp_continuousOn
          (uIcc_of_le htT.le ▸ hy_ac.continuousOn)).domRestrict⟩
      have hw_eq : TauCeti.W1p.intervalRepresentativeL htT u = w := by
        ext s; exact hu s
      have hw_mem :
          w ∈ range (TauCeti.W1p.intervalRepresentativeL (p := ENNReal.ofReal p) htT) :=
        ⟨u, hw_eq⟩
      obtain ⟨-, hdw_lp⟩ := (TauCeti.W1p.mem_range_intervalRepresentativeL_iff htT w).mp hw_mem
      have hderiv_eq : deriv (fun s ↦ w (projIcc t T htT.le s)) =ᵐ[volume.restrict (Ioo t T)]
          deriv (fun s ↦ y s i) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        refine Filter.Eventually.of_forall fun s hs ↦ Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        change w (projIcc t T htT.le r) = y r i
        rw [projIcc_of_mem htT.le (Ioo_subset_Icc_self hr)]
        rfl
      have hfi_lp :
          MemLp (fun s ↦ deriv y s i) (ENNReal.ofReal p) (volume.restrict (Ioo t T)) :=
        (hdw_lp.ae_eq hderiv_eq).ae_eq (ae_deriv_coord_eq htT.le hy_ac i)
      rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hfi_lp
    have hsum_lp :
        MemLp (fun s ↦ ∑ i ∈ Finset.univ, deriv y s i • EuclideanSpace.single i (1 : ℝ))
          (ENNReal.ofReal p) (volume.restrict (Icc t T)) := by
      refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
      let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (EuclideanSpace.single i (1 : ℝ))
      exact L.comp_memLp' (hcoord_lp i)
    refine hsum_lp.ae_eq (Filter.Eventually.of_forall fun s ↦ ?_)
    ext j
    simp [Pi.single_apply]

/-- A curve `y : ℝ → EuclideanSpace ℝ (Fin n)` is Lipschitz on the closed interval `[t, T]`. -/
def IsLipschitzCurveOn (t T : ℝ) {n : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ K : ℝ≥0, LipschitzOnWith K y (Icc t T)

theorem isLipschitzCurveOn_def (t T : ℝ) {n : ℕ} (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsLipschitzCurveOn t T y = ∃ K : ℝ≥0, LipschitzOnWith K y (Icc t T) := by
  rfl

@[simp, grind =]
theorem isLipschitzCurveOn_iff {t T : ℝ} {n : ℕ} {y : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsLipschitzCurveOn t T y ↔ ∃ K : ℝ≥0, LipschitzOnWith K y (Icc t T) := by
  rfl

/-- Every Lipschitz curve on `[t, T]` (`t ≤ T`) belongs to `MemW1pInterval p t T` for every
`p`. -/
theorem IsLipschitzCurveOn.memW1pInterval {p t T : ℝ} {n : ℕ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} (hy : IsLipschitzCurveOn t T y) (htT : t ≤ T) :
    MemW1pInterval p t T y := by
  obtain ⟨K, hK⟩ := isLipschitzCurveOn_iff.mp hy
  rw [memW1pInterval_iff]
  refine ⟨(uIcc_of_le htT ▸ hK).absolutelyContinuousOnInterval, ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict (Icc t T)) :=
    ⟨(Measure.restrict_apply_univ _).trans_lt measure_Icc_lt_top⟩
  refine MemLp.of_bound (aestronglyMeasurable_deriv y _) (K : ℝ) ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
  exact Filter.Eventually.of_forall fun s hs ↦
    norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hs.1 hs.2) hK

/-- Convergence `ySeq → y` in `W^{1,p}([t, T]; ℝⁿ)`, meaning `Lᵖ([t, T])` convergence of both
the trajectories and their classical derivatives. -/
def TendstoInW1pInterval (p t T : ℝ) {n : ℕ} (ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  Tendsto (fun h ↦ eLpNorm (ySeq h - y) (ENNReal.ofReal p) (volume.restrict (Icc t T)))
      atTop (𝓝 0) ∧
    Tendsto
      (fun h ↦ eLpNorm (deriv (ySeq h) - deriv y) (ENNReal.ofReal p) (volume.restrict (Icc t T)))
      atTop (𝓝 0)

theorem tendstoInW1pInterval_def (p t T : ℝ) {n : ℕ} (ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    TendstoInW1pInterval p t T ySeq y =
      (Tendsto (fun h ↦ eLpNorm (ySeq h - y) (ENNReal.ofReal p) (volume.restrict (Icc t T)))
          atTop (𝓝 0) ∧
        Tendsto (fun h ↦
          eLpNorm (deriv (ySeq h) - deriv y) (ENNReal.ofReal p) (volume.restrict (Icc t T)))
          atTop (𝓝 0)) := by
  rfl

@[simp, grind =]
theorem tendstoInW1pInterval_iff {p t T : ℝ} {n : ℕ}
    {ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)} {y : ℝ → EuclideanSpace ℝ (Fin n)} :
    TendstoInW1pInterval p t T ySeq y ↔
      Tendsto (fun h ↦ eLpNorm (ySeq h - y) (ENNReal.ofReal p) (volume.restrict (Icc t T)))
          atTop (𝓝 0) ∧
        Tendsto (fun h ↦
          eLpNorm (deriv (ySeq h) - deriv y) (ENNReal.ofReal p) (volume.restrict (Icc t T)))
          atTop (𝓝 0) := by
  rfl

/-- Uniform convergence on `[t, T]` (`t ≤ T`) together with convergence of
`∫_{[t, T]} ‖ySeq' - y'‖ᵖ` to `0` (`1 ≤ p`) implies convergence in `W^{1,p}([t, T]; ℝⁿ)`. -/
theorem tendstoInW1pInterval_of_tendstoUniformlyOn_of_integral_rpow {p t T : ℝ} {n : ℕ}
    {ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hp : 1 ≤ p) (htT : t ≤ T)
    (hySeq_cont : ∀ h, ContinuousOn (ySeq h) (Icc t T))
    (hy_cont : ContinuousOn y (Icc t T))
    (hySeq_lp : ∀ h, MemLp (deriv (ySeq h)) (ENNReal.ofReal p) (volume.restrict (Icc t T)))
    (hy_lp : MemLp (deriv y) (ENNReal.ofReal p) (volume.restrict (Icc t T)))
    (hunif : TendstoUniformlyOn ySeq y atTop (Icc t T))
    (hderiv : Tendsto (fun h ↦ ∫ s in Icc t T, ‖deriv (ySeq h) s - deriv y s‖ ^ p) atTop (𝓝 0)) :
    TendstoInW1pInterval p t T ySeq y := by
  rw [tendstoInW1pInterval_iff]
  have hp0 : 0 < p := by linarith
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  refine ⟨?_, ?_⟩
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    set C : ℝ≥0∞ := volume (Icc t T) ^ p⁻¹
    have hC_ne_top : C ≠ ⊤ := by
      dsimp [C]
      rw [← uIcc_of_le htT]
      exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hp0.le) isCompact_uIcc.measure_lt_top.ne
    have h_zero_tend : Tendsto (fun n : ℕ ↦ C * ENNReal.ofReal (1 / ((n : ℝ) + 1)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h1) (.inr hC_ne_top)
    obtain ⟨N, hN⟩ := (h_zero_tend.eventually (gt_mem_nhds hε)).exists
    have hδ_pos : 0 < (1 : ℝ) / ((N : ℝ) + 1) := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif _ hδ_pos] with h hh
    have hmeas : AEStronglyMeasurable (ySeq h - y) (volume.restrict (Icc t T)) :=
      ((hySeq_cont h).sub hy_cont).aestronglyMeasurable measurableSet_Icc
    have hae : ∀ᵐ s ∂volume.restrict (Icc t T), ‖(ySeq h - y) s‖ ≤ 1 / ((N : ℝ) + 1) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      simpa [Pi.sub_apply, dist_comm, dist_eq_norm] using (hh s hs).le
    have hbound : eLpNorm (ySeq h - y) (ENNReal.ofReal p) (volume.restrict (Icc t T)) ≤
        C * ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
      simpa [C, Measure.restrict_apply_univ, hpr] using
        eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p) hmeas hae
    exact hbound.trans hN.le
  · have h_eq : ∀ h,
        eLpNorm (deriv (ySeq h) - deriv y) (ENNReal.ofReal p) (volume.restrict (Icc t T)) =
          ENNReal.ofReal ((∫ s in Icc t T, ‖deriv (ySeq h) s - deriv y s‖ ^ p) ^ (1 / p)) := by
      intro h
      have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
      simpa [Pi.sub_apply, hpr, one_div] using
        ((hySeq_lp h).sub hy_lp).eLpNorm_eq_integral_rpow_norm hp_ne ENNReal.ofReal_ne_top
    simp_rw [h_eq]
    have hp_inv : 0 < p⁻¹ := inv_pos.mpr hp0
    have hrpow :
        Tendsto (fun h ↦ (∫ s in Icc t T, ‖deriv (ySeq h) s - deriv y s‖ ^ p) ^ (1 / p))
          atTop (𝓝 0) := by
      simpa [one_div, Real.zero_rpow hp_inv.ne'] using hderiv.rpow_const (Or.inr hp_inv.le)
    simpa using ENNReal.tendsto_ofReal hrpow

end SobolevAndLipschitz

/-! ### 2. Factored Lagrangian, Effective Domain, Condition (S), and Structure Properties -/

section FactoredLagrangian

/-- The `[0, +∞]`-valued non-autonomous factored energy functional
`F(y) = ∫_{[t, T]} Λ(s, y(s), y'(s)) Ψ(s, y(s)) ds`. -/
noncomputable def factoredEnergy (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∫⁻ s in Icc t T, Λ (s, y s, deriv y s) * Ψ (s, y s)

theorem factoredEnergy_def (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    factoredEnergy t T Λ Ψ =
      fun y ↦ ∫⁻ s in Icc t T, Λ (s, y s, deriv y s) * Ψ (s, y s) := by
  rfl

@[simp, grind =]
theorem factoredEnergy_apply (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    factoredEnergy t T Λ Ψ y = ∫⁻ s in Icc t T, Λ (s, y s, deriv y s) * Ψ (s, y s) := by
  rfl

/-- The effective domain `Dom(Λ) = {(s, z, v) ∈ [t, T] × ℝⁿ × ℝⁿ : Λ(s, z, v) < +∞}`. -/
def effectiveDom (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {ω | ω.1 ∈ Icc t T ∧ Λ ω < ⊤}

theorem effectiveDom_def (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    effectiveDom t T Λ = {ω | ω.1 ∈ Icc t T ∧ Λ ω < ⊤} := by
  rfl

@[simp, grind =]
theorem mem_effectiveDom_iff {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    ω ∈ effectiveDom t T Λ ↔ ω.1 ∈ Icc t T ∧ Λ ω < ⊤ := by
  rfl

/-- The complement `(Dom(Λ))ᶜ` inside the ambient strip `[t, T] × ℝⁿ × ℝⁿ`, consisting of triples
`(s, z, v)` with `s ∈ [t, T]` and `Λ(s, z, v) = +∞`. -/
def ambientDomCompl (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    Set (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {ω | ω.1 ∈ Icc t T ∧ Λ ω = ⊤}

theorem ambientDomCompl_def (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ambientDomCompl t T Λ = {ω | ω.1 ∈ Icc t T ∧ Λ ω = ⊤} := by
  rfl

@[simp, grind =]
theorem mem_ambientDomCompl_iff {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {ω : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    ω ∈ ambientDomCompl t T Λ ↔ ω.1 ∈ Icc t T ∧ Λ ω = ⊤ := by
  rfl

/-- The relative complement of `effectiveDom t T Λ` inside `{ω | ω.1 ∈ Icc t T}` is
`ambientDomCompl t T Λ`. -/
theorem sdiff_effectiveDom_eq_ambientDomCompl (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    {ω | ω.1 ∈ Icc t T} \ effectiveDom t T Λ = ambientDomCompl t T Λ := by
  ext ω
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_effectiveDom_iff, mem_ambientDomCompl_iff,
    lt_top_iff_ne_top]
  tauto

/-- Basic Assumptions on the factored integrand `(Λ, Ψ)` over `[t, T]`: Borel measurability of
`Λ` and `Ψ` together with time-invariance of the finiteness domain of `Λ` across `Icc t T`. -/
def IsFactoredLagrangianOn (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : Prop :=
  Measurable Λ ∧ Measurable Ψ ∧
    ∀ s₁ ∈ Icc t T, ∀ s₂ ∈ Icc t T, ∀ z v, Λ (s₁, z, v) < ⊤ ↔ Λ (s₂, z, v) < ⊤

theorem isFactoredLagrangianOn_def (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    IsFactoredLagrangianOn t T Λ Ψ =
      (Measurable Λ ∧ Measurable Ψ ∧
        ∀ s₁ ∈ Icc t T, ∀ s₂ ∈ Icc t T, ∀ z v, Λ (s₁, z, v) < ⊤ ↔ Λ (s₂, z, v) < ⊤) := by
  rfl

@[simp, grind =]
theorem isFactoredLagrangianOn_iff {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} :
    IsFactoredLagrangianOn t T Λ Ψ ↔
      Measurable Λ ∧ Measurable Ψ ∧
        ∀ s₁ ∈ Icc t T, ∀ s₂ ∈ Icc t T, ∀ z v, Λ (s₁, z, v) < ⊤ ↔ Λ (s₂, z, v) < ⊤ := by
  rfl

/-- For `t ≤ T`, the effective domain `effectiveDom t T Λ` factors as a product `Icc t T ×ˢ D`
for some state-velocity subset `D ⊆ ℝⁿ × ℝⁿ` if and only if finiteness of `Λ(s, z, v)` is
time-invariant on `Icc t T`. -/
theorem exists_stateVelDom_iff {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (htT : t ≤ T) :
    (∃ D : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      effectiveDom t T Λ = Icc t T ×ˢ D) ↔
      ∀ s₁ ∈ Icc t T, ∀ s₂ ∈ Icc t T, ∀ z v, Λ (s₁, z, v) < ⊤ ↔ Λ (s₂, z, v) < ⊤ := by
  constructor
  · rintro ⟨D, hD⟩ s₁ hs₁ s₂ hs₂ z v
    have h₁ : (s₁, z, v) ∈ effectiveDom t T Λ ↔ (z, v) ∈ D := by
      rw [hD, mem_prod]; simp [hs₁]
    have h₂ : (s₂, z, v) ∈ effectiveDom t T Λ ↔ (z, v) ∈ D := by
      rw [hD, mem_prod]; simp [hs₂]
    simpa [hs₁, hs₂] using h₁.trans h₂.symm
  · intro hinv
    refine ⟨{p | Λ (t, p.1, p.2) < ⊤}, ?_⟩
    ext ⟨s, z, v⟩
    simp only [mem_effectiveDom_iff, mem_prod, Set.mem_ofPred_eq]
    exact and_congr_right fun hs ↦ hinv s hs t (left_mem_Icc.mpr htT) z v

/-- Local Lipschitz Condition (S) on the time dependence of `Λ`: for every state bound `K ≥ 0`
there exist `κ, β ≥ 0`, `γ ∈ L¹([t, T])`, and `εStar > 0` controlling local time increments of
`Λ(·, z, v)` on `[s - εStar, s + εStar] ∩ [t, T]` whenever `‖z‖ ≤ K` and `Λ(s, z, v) < ⊤`. -/
def HasConditionSOn (p t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∃ κ ≥ (0 : ℝ), ∃ β ≥ (0 : ℝ), ∃ γ : ℝ → ℝ,
    IntegrableOn γ (Icc t T) volume ∧ ∃ εStar > (0 : ℝ),
    ∀ᵐ s ∂volume.restrict (Icc t T),
      ∀ s₁ ∈ Icc (s - εStar) (s + εStar) ∩ Icc t T,
      ∀ s₂ ∈ Icc (s - εStar) (s + εStar) ∩ Icc t T,
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
      ∀ v : EuclideanSpace ℝ (Fin n), Λ (s, z, v) < ⊤ →
        |(Λ (s₂, z, v)).toReal - (Λ (s₁, z, v)).toReal| ≤
          (κ * (Λ (s, z, v)).toReal + β * ‖v‖ ^ p + γ s) * |s₂ - s₁|

theorem hasConditionSOn_def (p t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    HasConditionSOn p t T Λ =
      (∀ K : ℝ, 0 ≤ K → ∃ κ ≥ (0 : ℝ), ∃ β ≥ (0 : ℝ), ∃ γ : ℝ → ℝ,
        IntegrableOn γ (Icc t T) volume ∧ ∃ εStar > (0 : ℝ),
        ∀ᵐ s ∂volume.restrict (Icc t T),
          ∀ s₁ ∈ Icc (s - εStar) (s + εStar) ∩ Icc t T,
          ∀ s₂ ∈ Icc (s - εStar) (s + εStar) ∩ Icc t T,
          ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
          ∀ v : EuclideanSpace ℝ (Fin n), Λ (s, z, v) < ⊤ →
            |(Λ (s₂, z, v)).toReal - (Λ (s₁, z, v)).toReal| ≤
              (κ * (Λ (s, z, v)).toReal + β * ‖v‖ ^ p + γ s) * |s₂ - s₁|) := by
  rfl

@[simp, grind =]
theorem hasConditionSOn_iff {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} :
    HasConditionSOn p t T Λ ↔
      ∀ K : ℝ, 0 ≤ K → ∃ κ ≥ (0 : ℝ), ∃ β ≥ (0 : ℝ), ∃ γ : ℝ → ℝ,
        IntegrableOn γ (Icc t T) volume ∧ ∃ εStar > (0 : ℝ),
        ∀ᵐ s ∂volume.restrict (Icc t T),
          ∀ s₁ ∈ Icc (s - εStar) (s + εStar) ∩ Icc t T,
          ∀ s₂ ∈ Icc (s - εStar) (s + εStar) ∩ Icc t T,
          ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K,
          ∀ v : EuclideanSpace ℝ (Fin n), Λ (s, z, v) < ⊤ →
            |(Λ (s₂, z, v)).toReal - (Λ (s₁, z, v)).toReal| ≤
              (κ * (Λ (s, z, v)).toReal + β * ‖v‖ ^ p + γ s) * |s₂ - s₁| := by
  rfl

/-- Every autonomous factor `Λ(s, z, v) = Λ₀(z, v)` satisfies `HasConditionSOn p t T Λ`. -/
theorem hasConditionSOn_of_autonomous {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Λ₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hΛ : ∀ s z v, Λ (s, z, v) = Λ₀ (z, v)) :
    HasConditionSOn p t T Λ := by
  rw [hasConditionSOn_iff]
  rintro K -
  refine ⟨0, le_rfl, 0, le_rfl, fun _ ↦ 0, integrableOn_zero, 1, zero_lt_one, ?_⟩
  refine Filter.Eventually.of_forall fun s s₁ _ s₂ _ z _ v _ ↦ ?_
  simp [hΛ]

/-- Strict star-shapedness with respect to the origin of the velocity fibers of `effectiveDom`:
if `s ∈ [t, T]`, `Λ(s, z, v) < ⊤`, and `0 < r ≤ 1`, then `Λ(s, z, r • v) < ⊤`. -/
def HasStarShapedVelDom (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : Prop :=
  ∀ s ∈ Icc t T, ∀ z v : EuclideanSpace ℝ (Fin n), ∀ r : ℝ,
    Λ (s, z, v) < ⊤ → 0 < r → r ≤ 1 → Λ (s, z, r • v) < ⊤

theorem hasStarShapedVelDom_def (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    HasStarShapedVelDom t T Λ =
      (∀ s ∈ Icc t T, ∀ z v : EuclideanSpace ℝ (Fin n), ∀ r : ℝ,
        Λ (s, z, v) < ⊤ → 0 < r → r ≤ 1 → Λ (s, z, r • v) < ⊤) := by
  rfl

@[simp, grind =]
theorem hasStarShapedVelDom_iff {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} :
    HasStarShapedVelDom t T Λ ↔
      ∀ s ∈ Icc t T, ∀ z v : EuclideanSpace ℝ (Fin n), ∀ r : ℝ,
        Λ (s, z, v) < ⊤ → 0 < r → r ≤ 1 → Λ (s, z, r • v) < ⊤ := by
  rfl

/-- Radial convexity `(A_c)` of `Λ(s, z, ·)` along open rays `(0, +∞) • v` for a.e. `s ∈ [t, T]`. -/
def IsRadiallyConvexVelOn (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : Prop :=
  ∀ᵐ s ∂volume.restrict (Icc t T), ∀ z v : EuclideanSpace ℝ (Fin n),
    ∀ r₁ > (0 : ℝ), ∀ r₂ > (0 : ℝ), ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), a + b = 1 →
      Λ (s, z, (a * r₁ + b * r₂) • v) ≤
        ENNReal.ofReal a * Λ (s, z, r₁ • v) + ENNReal.ofReal b * Λ (s, z, r₂ • v)

theorem isRadiallyConvexVelOn_def (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    IsRadiallyConvexVelOn t T Λ =
      (∀ᵐ s ∂volume.restrict (Icc t T), ∀ z v : EuclideanSpace ℝ (Fin n),
        ∀ r₁ > (0 : ℝ), ∀ r₂ > (0 : ℝ), ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), a + b = 1 →
          Λ (s, z, (a * r₁ + b * r₂) • v) ≤
            ENNReal.ofReal a * Λ (s, z, r₁ • v) + ENNReal.ofReal b * Λ (s, z, r₂ • v)) := by
  rfl

@[simp, grind =]
theorem isRadiallyConvexVelOn_iff {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} :
    IsRadiallyConvexVelOn t T Λ ↔
      ∀ᵐ s ∂volume.restrict (Icc t T), ∀ z v : EuclideanSpace ℝ (Fin n),
        ∀ r₁ > (0 : ℝ), ∀ r₂ > (0 : ℝ), ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), a + b = 1 →
          Λ (s, z, (a * r₁ + b * r₂) • v) ≤
            ENNReal.ofReal a * Λ (s, z, r₁ • v) + ENNReal.ofReal b * Λ (s, z, r₂ • v) := by
  rfl

/-- Combined Structure Assumptions on `Λ`: star-shaped velocity effective domain together with
a.e. radial convexity in the velocity variable. -/
def HasStructurePropsOn (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : Prop :=
  HasStarShapedVelDom t T Λ ∧ IsRadiallyConvexVelOn t T Λ

theorem hasStructurePropsOn_def (t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    HasStructurePropsOn t T Λ = (HasStarShapedVelDom t T Λ ∧ IsRadiallyConvexVelOn t T Λ) := by
  rfl

@[simp, grind =]
theorem hasStructurePropsOn_iff {t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} :
    HasStructurePropsOn t T Λ ↔ HasStarShapedVelDom t T Λ ∧ IsRadiallyConvexVelOn t T Λ := by
  rfl

end FactoredLagrangian

/-! ### 3. Admissible Trajectories, Lavrentiev Gap, and Lavrentiev Phenomenon -/

section LavrentievDefinitions

/-- Admissible `W^{1,p}` trajectories on `[t, T]` with prescribed initial value `y t = X` and
state constraint `y([t, T]) ⊆ S`. -/
def oneEndpointTraj (p t T : ℝ) {n : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Set (ℝ → EuclideanSpace ℝ (Fin n)) :=
  {y | MemW1pInterval p t T y ∧ y t = X ∧ y '' Icc t T ⊆ S}

theorem oneEndpointTraj_def (p t T : ℝ) {n : ℕ} (X : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    oneEndpointTraj p t T X S = {y | MemW1pInterval p t T y ∧ y t = X ∧ y '' Icc t T ⊆ S} := by
  rfl

@[simp, grind =]
theorem mem_oneEndpointTraj_iff {p t T : ℝ} {n : ℕ} {X : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {y : ℝ → EuclideanSpace ℝ (Fin n)} :
    y ∈ oneEndpointTraj p t T X S ↔ MemW1pInterval p t T y ∧ y t = X ∧ y '' Icc t T ⊆ S := by
  rfl

/-- Admissible `W^{1,p}` trajectories on `[t, T]` with prescribed terminal value `y T = Y` and
state constraint `y([t, T]) ⊆ S`. -/
def rightEndpointTraj (p t T : ℝ) {n : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Set (ℝ → EuclideanSpace ℝ (Fin n)) :=
  {y | MemW1pInterval p t T y ∧ y T = Y ∧ y '' Icc t T ⊆ S}

theorem rightEndpointTraj_def (p t T : ℝ) {n : ℕ} (Y : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    rightEndpointTraj p t T Y S = {y | MemW1pInterval p t T y ∧ y T = Y ∧ y '' Icc t T ⊆ S} := by
  rfl

@[simp, grind =]
theorem mem_rightEndpointTraj_iff {p t T : ℝ} {n : ℕ} {Y : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {y : ℝ → EuclideanSpace ℝ (Fin n)} :
    y ∈ rightEndpointTraj p t T Y S ↔ MemW1pInterval p t T y ∧ y T = Y ∧ y '' Icc t T ⊆ S := by
  rfl

/-- Admissible `W^{1,p}` trajectories on `[t, T]` with prescribed endpoints `y t = X`, `y T = Y`,
and state constraint `y([t, T]) ⊆ S`. -/
def twoEndpointTraj (p t T : ℝ) {n : ℕ} (X Y : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Set (ℝ → EuclideanSpace ℝ (Fin n)) :=
  {y | MemW1pInterval p t T y ∧ y t = X ∧ y T = Y ∧ y '' Icc t T ⊆ S}

theorem twoEndpointTraj_def (p t T : ℝ) {n : ℕ} (X Y : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    twoEndpointTraj p t T X Y S =
      {y | MemW1pInterval p t T y ∧ y t = X ∧ y T = Y ∧ y '' Icc t T ⊆ S} := by
  rfl

@[simp, grind =]
theorem mem_twoEndpointTraj_iff {p t T : ℝ} {n : ℕ} {X Y : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {y : ℝ → EuclideanSpace ℝ (Fin n)} :
    y ∈ twoEndpointTraj p t T X Y S ↔
      MemW1pInterval p t T y ∧ y t = X ∧ y T = Y ∧ y '' Icc t T ⊆ S := by
  rfl

/-- The two-endpoint trajectory class is the intersection of the initial and terminal
one-endpoint trajectory classes. -/
theorem twoEndpointTraj_eq_inter (p t T : ℝ) {n : ℕ} (X Y : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    twoEndpointTraj p t T X Y S = oneEndpointTraj p t T X S ∩ rightEndpointTraj p t T Y S := by
  ext y
  simp [and_left_comm, and_assoc]

/-- Non-occurrence of the Lavrentiev gap at `y` for the variational class `Γ`: existence of
Lipschitz curves `ySeq h ∈ Γ` converging to `y` in `W^{1,p}([t, T]; ℝⁿ)` with
`limsup_{h → ∞} F(ySeq h) ≤ F(y)`. -/
def NoLavrentievGapAt (p t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n)))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n),
    (∀ h, IsLipschitzCurveOn t T (ySeq h) ∧ ySeq h ∈ Γ) ∧
      Filter.limsup (fun h ↦ factoredEnergy t T Λ Ψ (ySeq h)) atTop ≤ factoredEnergy t T Λ Ψ y ∧
      TendstoInW1pInterval p t T ySeq y

theorem noLavrentievGapAt_def (p t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n)))
    (y : ℝ → EuclideanSpace ℝ (Fin n)) :
    NoLavrentievGapAt p t T Λ Ψ Γ y =
      (∃ ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n),
        (∀ h, IsLipschitzCurveOn t T (ySeq h) ∧ ySeq h ∈ Γ) ∧
          Filter.limsup (fun h ↦ factoredEnergy t T Λ Ψ (ySeq h)) atTop ≤
            factoredEnergy t T Λ Ψ y ∧
          TendstoInW1pInterval p t T ySeq y) := by
  rfl

@[simp, grind =]
theorem noLavrentievGapAt_iff {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} :
    NoLavrentievGapAt p t T Λ Ψ Γ y ↔
      ∃ ySeq : ℕ → ℝ → EuclideanSpace ℝ (Fin n),
        (∀ h, IsLipschitzCurveOn t T (ySeq h) ∧ ySeq h ∈ Γ) ∧
          Filter.limsup (fun h ↦ factoredEnergy t T Λ Ψ (ySeq h)) atTop ≤
            factoredEnergy t T Λ Ψ y ∧
          TendstoInW1pInterval p t T ySeq y := by
  rfl

/-- Non-occurrence of the Lavrentiev phenomenon for the variational class `Γ`: equality of the
infimum of `factoredEnergy` over `W^{1,p}` trajectories in `Γ` with the infimum over Lipschitz
trajectories in `Γ`. -/
def NoLavrentievPhenomenon (p t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))) : Prop :=
  sInf (factoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) =
    sInf (factoredEnergy t T Λ Ψ '' {y | IsLipschitzCurveOn t T y ∧ y ∈ Γ})

theorem noLavrentievPhenomenon_def (p t T : ℝ) {n : ℕ}
    (Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))) :
    NoLavrentievPhenomenon p t T Λ Ψ Γ =
      (sInf (factoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) =
        sInf (factoredEnergy t T Λ Ψ '' {y | IsLipschitzCurveOn t T y ∧ y ∈ Γ})) := by
  rfl

@[simp, grind =]
theorem noLavrentievPhenomenon_iff {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))} :
    NoLavrentievPhenomenon p t T Λ Ψ Γ ↔
      sInf (factoredEnergy t T Λ Ψ '' {y | MemW1pInterval p t T y ∧ y ∈ Γ}) =
        sInf (factoredEnergy t T Λ Ψ '' {y | IsLipschitzCurveOn t T y ∧ y ∈ Γ}) := by
  rfl

/-- For `t ≤ T`, if no Lavrentiev gap occurs at any finite-energy `W^{1,p}` trajectory in `Γ`,
then the Lavrentiev phenomenon does not occur for `Γ`. -/
theorem noLavrentievPhenomenon_of_forall_noLavrentievGapAt {p t T : ℝ} {n : ℕ}
    {Λ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))} (htT : t ≤ T)
    (hgap : ∀ y ∈ Γ, MemW1pInterval p t T y → factoredEnergy t T Λ Ψ y < ⊤ →
      NoLavrentievGapAt p t T Λ Ψ Γ y) :
    NoLavrentievPhenomenon p t T Λ Ψ Γ := by
  rw [noLavrentievPhenomenon_iff]
  refine le_antisymm ?_ ?_
  · refine sInf_le_sInf (image_mono fun y hy ↦ ?_)
    exact ⟨hy.1.memW1pInterval htT, hy.2⟩
  · refine le_sInf fun val hval ↦ ?_
    rcases hval with ⟨y, ⟨hyW, hyΓ⟩, rfl⟩
    rcases eq_top_or_lt_top (factoredEnergy t T Λ Ψ y) with htop | hlt
    · rw [htop]; exact le_top
    · obtain ⟨ySeq, hseq, hlimsup, -⟩ := hgap y hyΓ hyW hlt
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hlt_add : Filter.limsup (fun h ↦ factoredEnergy t T Λ Ψ (ySeq h)) atTop <
          factoredEnergy t T Λ Ψ y + ε :=
        hlimsup.trans_lt (ENNReal.lt_add_right hlt.ne (ENNReal.coe_pos.mpr hε).ne')
      obtain ⟨h, hh⟩ := (Filter.eventually_lt_of_limsup_lt hlt_add).exists
      exact (sInf_le (mem_image_of_mem _ (hseq h))).trans hh.le

end LavrentievDefinitions

end Papers.arxiv_2201_07222
