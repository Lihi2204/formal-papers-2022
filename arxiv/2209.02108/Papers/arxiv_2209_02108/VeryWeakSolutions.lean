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

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2209_02108.MultiplierRegularity
public import Papers.arxiv_2209_02108.VeryWeakLifting
public import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Very Weak Solutions: Boundary-Neighborhood Hidden Regularity (Theorem 3.1)

This module completes the formalization of Araújo, Demarque, and Viana (`arXiv:2209.02108`,
Section 1 Theorem 3.1 and Section 4, lines 474-497 and 851-1065):
- Distributional boundary normal derivative for very weak solutions via single time-integration
  lifting (`liftedBoundaryDerivL`, `liftedBoundaryDeriv`, `veryWeakBoundaryPairing`,
  `HasL2BoundaryDeriv`), its equivalence with `TauCeti.HasWeakLineDerivOn`
  (`HasL2BoundaryDeriv.iff_hasWeakLineDerivOn`), and uniqueness (`HasL2BoundaryDeriv.unique`).
- Double-lifting boundary-trace time integration by parts (`doubleLiftedBoundaryDeriv`,
  `integral_liftedBoundaryDeriv_mul_deriv`), uniform near-boundary flux approximation
  (`abs_doubleLifted_boundary_approx_le`), and vanishing of the remainder `B_ε → 0`
  (`tendsto_boundaryRemainder_zero`).
- Theorem 3.1 (`thm_3_1`, `\label{th3.1}`): hidden `L^2(0, T)` boundary regularity of a weak limit
  of very weak solutions under the uniform `(1 / ε^3)` boundary-layer `L^2` bound, together with
  the sharp `liminf` lower bound `(1 / 3) ‖φ_x(·, 1)‖_{L^2(0, T)}^2 ≤ liminf_{ε → 0⁺} ...`.
- Joint non-vacuity witnesses (`joint_nonvacuity_wdc` for `α = 1/2` and `joint_nonvacuity_sdc` for
  `α = 1`) inhabiting all main results simultaneously with non-zero solutions.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02108

open MeasureTheory Set Filter Topology
open scoped Distributions ENNReal InnerProductSpace ContDiff

/-! ### Private Measure, Calculus, and Continuous-Linear-Map Helpers -/

private lemma isFiniteMeasure_timeIoo_vws (T : ℝ) :
    IsFiniteMeasure (volume.restrict (timeIoo T)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_Ioo_vws (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma contDiff_infty_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  have h : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) f := by
    have heq : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
    rwa [heq]
  exact ((contDiff_succ_iff_deriv (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).mp h).2.2

private lemma lineDeriv_one_eq_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    lineDeriv ℝ f t 1 = deriv f t := by
  have hd : HasDerivAt f (deriv f t) t := (hf.differentiable (by simp) t).hasDerivAt
  have hl := (hd.hasFDerivAt.hasLineDerivAt (1 : ℝ)).lineDeriv
  simp [hl]

private lemma testFun_eq_zero_of_notMem {T : ℝ} {v : ℝ → ℝ} (hv : tsupport v ⊆ timeIoo T)
    {t : ℝ} (ht : t ∉ timeIoo T) : v t = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem => ht (hv hmem)

private lemma integral_mul_deriv_of_primitive {T : ℝ} (hT : 0 < T)
    {F F' v : ℝ → ℝ} (hF' : ContinuousOn F' (Set.Icc 0 T))
    (hprim : ∀ t ∈ Set.Icc 0 T, F t = F 0 + ∫ s in (0 : ℝ)..t, F' s)
    (hv_smooth : ContDiff ℝ ∞ v) (hv_supp : tsupport v ⊆ timeIoo T) :
    ∫ t in timeIoo T, F' t * v t = -∫ t in timeIoo T, F t * deriv v t := by
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := by
    have hint : IntegrableOn F' (Set.uIcc 0 T) volume := by
      rw [Set.uIcc_of_le hT.le]
      exact hF'.integrableOn_compact isCompact_Icc
    have hc := intervalIntegral.continuousOn_primitive_interval hint
    rw [Set.uIcc_of_le hT.le] at hc
    exact (continuousOn_const.add hc).congr fun t ht => hprim t ht
  have hF_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt F (F' t) t := fun t ht => by
    have hint : IntervalIntegrable F' volume 0 t :=
      (hF'.mono (Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have hcontAt : ContinuousAt F' t := hF'.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hsm : StronglyMeasurableAtFilter F' (𝓝 t) volume :=
      (hF'.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hd := intervalIntegral.integral_hasDerivAt_right hint hsm hcontAt
    have hd' : HasDerivAt (fun x => F 0 + ∫ s in (0 : ℝ)..x, F' s) (F' t) t := by
      simpa using hd.const_add (F 0)
    refine hd'.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using hprim s hs
  have hv_cont : Continuous v := hv_smooth.continuous
  have hv'_cont : Continuous (deriv v) := hv_smooth.continuous_deriv (by simp)
  have hprod_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s => F s * v s) (F' t * v t + F t * deriv v t) t := fun t ht =>
    (hF_deriv t ht).mul (hv_smooth.differentiable (by simp) t).hasDerivAt
  have hint1 : IntervalIntegrable (fun t => F' t * v t) volume 0 T :=
    (hF'.mul hv_cont.continuousOn).intervalIntegrable_of_Icc hT.le
  have hint2 : IntervalIntegrable (fun t => F t * deriv v t) volume 0 T :=
    (hF_cont.mul hv'_cont.continuousOn).intervalIntegrable_of_Icc hT.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (hF_cont.mul hv_cont.continuousOn) hprod_deriv (hint1.add hint2)
  have hv0 : v 0 = 0 := testFun_eq_zero_of_notMem hv_supp (fun h => lt_irrefl _ h.1)
  have hvT : v T = 0 := testFun_eq_zero_of_notMem hv_supp (fun h => lt_irrefl _ h.2)
  rw [Pi.mul_apply, Pi.mul_apply, hv0, hvT, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add hint1 hint2] at hftc
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hftc
  linarith

private lemma abs_integral_mul_Ioo_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo a b)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo a b))) :
    |∫ x in Set.Ioo a b, f x * g x| ≤
      Real.sqrt (∫ x in Set.Ioo a b, (f x) ^ 2) * Real.sqrt (∫ x in Set.Ioo a b, (g x) ^ 2) := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := isFiniteMeasure_Ioo_vws a b
  have _ := hab
  have hcs := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  have hinner : ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x in Set.Ioo a b, f x * g x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2
    change ⟪(hf.toLp f) x, (hg.toLp g) x⟫_ℝ = f x * g x
    rw [RCLike.inner_apply, conj_trivial, hx1, hx2, mul_comm]
  have hnorm : ∀ {h : ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (Set.Ioo a b))),
      ‖hh.toLp h‖ = Real.sqrt (∫ x in Set.Ioo a b, (h x) ^ 2) := fun {h} hh => by
    have hsq : ‖hh.toLp h‖ ^ 2 = ∫ x in Set.Ioo a b, (h x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp] with x hx
      change ⟪(hh.toLp h) x, (hh.toLp h) x⟫_ℝ = (h x) ^ 2
      rw [RCLike.inner_apply, conj_trivial, hx, sq]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [hinner, hnorm hf, hnorm hg] at hcs
  exact hcs

private lemma integral_one_sub_sq {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ x in Set.Ioo (1 - ε) 1, (1 - x) ^ 2 = ε ^ 3 / 3 := by
  have hle : 1 - ε ≤ 1 := by linarith
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hle]
  have hd : ∀ x ∈ Set.uIcc (1 - ε) 1,
      HasDerivAt (fun y : ℝ => -((1 - y) ^ 3) / 3) ((1 - x) ^ 2) x := fun x _ => by
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x) using 1
      norm_num
    have h2 := (h1.pow 3).neg.div_const (3 : ℝ)
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun x : ℝ => (1 - x) ^ 2) volume (1 - ε) 1 :=
    ((continuous_const.sub continuous_id).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

private def liftedInitL {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    WeightedHNeg1 α hα0 hα2 →L[ℝ] WeightedH1 α :=
  -((EnergyH1.toWeightedH1CLE (α := α) (hα0 := hα0) (hα2 := hα2)).toContinuousLinearMap.comp
    (WeightedHNeg1.toEnergyH1LI (α := α) (hα0 := hα0)
      (hα2 := hα2)).toContinuousLinearEquiv.toContinuousLinearMap)

private lemma liftedInitL_apply {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (z₁ : WeightedHNeg1 α hα0 hα2) :
    liftedInitL hα0 hα2 z₁ = liftedInit hα0 hα2 z₁ := by
  rw [liftedInit_def]
  simp only [liftedInitL, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    EnergyH1.toWeightedH1CLE_apply, WeightedHNeg1.toEnergyH1LI_apply]

/-! ### Section 1: Distributional Boundary Normal Derivative for Very Weak Solutions -/

/-- Continuous linear map `(g, z₀, z₁) ↦ Φ_x(·, 1) ∈ L^2(0, T)` taking very weak data to the
boundary normal derivative of the single time-integrated weak solution `Φ`
(`arXiv:2209.02108`, lines 855-866). -/
def liftedBoundaryDerivL (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T) :
    (L1L2Space T × L2Unit × WeightedHNeg1 α hα0 hα2) →L[ℝ] L2Time T :=
  (weakBoundaryDerivL α hα0 hα2 hT).comp
    (((volterraL1L2L T hT).comp
      (ContinuousLinearMap.fst ℝ (L1L2Space T) (L2Unit × WeightedHNeg1 α hα0 hα2))).prod
      (((liftedInitL hα0 hα2).comp
          ((ContinuousLinearMap.snd ℝ L2Unit (WeightedHNeg1 α hα0 hα2)).comp
            (ContinuousLinearMap.snd ℝ (L1L2Space T) (L2Unit × WeightedHNeg1 α hα0 hα2)))).prod
        ((ContinuousLinearMap.fst ℝ L2Unit (WeightedHNeg1 α hα0 hα2)).comp
          (ContinuousLinearMap.snd ℝ (L1L2Space T) (L2Unit × WeightedHNeg1 α hα0 hα2)))))

/-- Boundary normal derivative `Φ_x(·, 1) ∈ L^2(0, T)` of the single-lifted weak solution `Φ`
associated to very weak data `(g, z₀, z₁)`. -/
def liftedBoundaryDeriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) : L2Time T :=
  weakBoundaryDeriv hα0 hα2 hT (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀

theorem liftedBoundaryDeriv_def {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) :
    liftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ =
      weakBoundaryDeriv hα0 hα2 hT (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀ := by
  rfl

@[simp]
theorem liftedBoundaryDerivL_apply {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) :
    liftedBoundaryDerivL α hα0 hα2 hT (g, z₀, z₁) =
      liftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ := by
  simp only [liftedBoundaryDerivL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', liftedInitL_apply,
    weakBoundaryDerivL_apply, liftedBoundaryDeriv_def]

/-- Distributional pairing `⟨φ_x(·, 1), u⟩ = ⟨Φ_{xt}(·, 1), u⟩ = -∫_0^T Φ_x(t, 1) u'(t) dt`
against a smooth compactly supported test function `u ∈ 𝓓(0, T)`
(`arXiv:2209.02108`, lines 865, 974-977, 1002-1005). -/
def veryWeakBoundaryPairing {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    (u : 𝓓(timeOpens T, ℝ)) : ℝ :=
  -∫ t in timeIoo T, liftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ t * deriv (u : ℝ → ℝ) t

theorem veryWeakBoundaryPairing_def {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    (u : 𝓓(timeOpens T, ℝ)) :
    veryWeakBoundaryPairing hα0 hα2 hT g z₀ z₁ u =
      -∫ t in timeIoo T, liftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ t * deriv (u : ℝ → ℝ) t := by
  rfl

/-- Predicate stating that `w ∈ L^2(0, T)` represents the distributional boundary normal derivative
`φ_x(·, 1) = Φ_{xt}(·, 1)` of the very weak solution for data `(g, z₀, z₁)`. -/
def HasL2BoundaryDeriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) (w : L2Time T) : Prop :=
  ∀ u : 𝓓(timeOpens T, ℝ),
    ∫ t in timeIoo T, w t * u t = veryWeakBoundaryPairing hα0 hα2 hT g z₀ z₁ u

theorem hasL2BoundaryDeriv_def {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) (w : L2Time T) :
    HasL2BoundaryDeriv hα0 hα2 hT g z₀ z₁ w =
      (∀ u : 𝓓(timeOpens T, ℝ),
        ∫ t in timeIoo T, w t * u t = veryWeakBoundaryPairing hα0 hα2 hT g z₀ z₁ u) := by
  rfl

@[simp]
theorem hasL2BoundaryDeriv_iff {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} {T : ℝ} {hT : 0 < T}
    {g : L1L2Space T} {z₀ : L2Unit} {z₁ : WeightedHNeg1 α hα0 hα2} {w : L2Time T} :
    HasL2BoundaryDeriv hα0 hα2 hT g z₀ z₁ w ↔
      ∀ u : 𝓓(timeOpens T, ℝ),
        ∫ t in timeIoo T, w t * u t = veryWeakBoundaryPairing hα0 hα2 hT g z₀ z₁ u :=
  Iff.rfl

private lemma locallyIntegrableOn_l2Time {T : ℝ} (f : L2Time T) :
    LocallyIntegrableOn (f : ℝ → ℝ) (timeOpens T) volume := by
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo_vws T
  have hint : IntegrableOn (f : ℝ → ℝ) (timeIoo T) volume := (Lp.memLp f).integrable one_le_two
  exact hint.locallyIntegrableOn

/-- `HasL2BoundaryDeriv` is equivalent to `w` being the canonical `TauCeti` weak time derivative of
`liftedBoundaryDeriv` on `(0, T)`. -/
theorem HasL2BoundaryDeriv.iff_hasWeakLineDerivOn {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}
    {T : ℝ} {hT : 0 < T} {g : L1L2Space T} {z₀ : L2Unit} {z₁ : WeightedHNeg1 α hα0 hα2}
    {w : L2Time T} :
    HasL2BoundaryDeriv hα0 hα2 hT g z₀ z₁ w ↔
      TauCeti.HasWeakLineDerivOn volume (timeOpens T)
        (liftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ : ℝ → ℝ) (w : ℝ → ℝ) 1 := by
  have hΦ_loc := locallyIntegrableOn_l2Time (liftedBoundaryDeriv hα0 hα2 hT g z₀ z₁)
  have hw_loc := locallyIntegrableOn_l2Time w
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction, hasL2BoundaryDeriv_iff]
  have hconv : ∀ u : 𝓓(timeOpens T, ℝ),
      (∫ t in timeIoo T, w t * u t = veryWeakBoundaryPairing hα0 hα2 hT g z₀ z₁ u) ↔
        (∫ t, lineDeriv ℝ (u : ℝ → ℝ) t 1 • liftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ t =
          -∫ t, (u : ℝ → ℝ) t • w t) := fun u => by
    have hL : ∫ t in timeIoo T, w t * u t = ∫ t, (u : ℝ → ℝ) t • w t := by
      rw [← TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) (w := (w : ℝ → ℝ)) u]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by simp [smul_eq_mul, mul_comm]
    have hR : ∫ t in timeIoo T, liftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ t * deriv (u : ℝ → ℝ) t =
        ∫ t, lineDeriv ℝ (u : ℝ → ℝ) t 1 • liftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ t := by
      rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume)
        (w := (liftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ : ℝ → ℝ)) u 1]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by
        rw [lineDeriv_one_eq_deriv u.contDiff t, smul_eq_mul, mul_comm]
    rw [veryWeakBoundaryPairing_def, hL, hR]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    exact ⟨inferInstance, hΦ_loc, hw_loc, fun u => (hconv u).mp (h u)⟩
  · rintro ⟨_, _, _, h⟩ u
    exact (hconv u).mpr (h u)

/-- Uniqueness of the `L^2(0, T)` boundary normal derivative of a very weak solution. -/
theorem HasL2BoundaryDeriv.unique {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} {T : ℝ} {hT : 0 < T}
    {g : L1L2Space T} {z₀ : L2Unit} {z₁ : WeightedHNeg1 α hα0 hα2} {w₁ w₂ : L2Time T}
    (h₁ : HasL2BoundaryDeriv hα0 hα2 hT g z₀ z₁ w₁)
    (h₂ : HasL2BoundaryDeriv hα0 hα2 hT g z₀ z₁ w₂) : w₁ = w₂ :=
  Lp.ext ((HasL2BoundaryDeriv.iff_hasWeakLineDerivOn.mp h₁).ae_eq
    (HasL2BoundaryDeriv.iff_hasWeakLineDerivOn.mp h₂))

private lemma tendsto_dual_of_tendsto_toWeakSpace_vws {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ℝ → E} {x₀ : E}
    (hx : Tendsto (fun ε => toWeakSpace ℝ E (x ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (toWeakSpace ℝ E x₀))) (ℓ : StrongDual ℝ E) :
    Tendsto (fun ε => ℓ (x ε)) (𝓝[>] (0 : ℝ)) (𝓝 (ℓ x₀)) :=
  (WeakBilin.eval_continuous (B := (topDualPairing ℝ E).flip) ℓ).continuousAt.tendsto.comp hx

/-- Weak convergence of the data implies pointwise convergence of the distributional boundary
pairing `veryWeakBoundaryPairing` on every test function `u ∈ 𝓓(0, T)`. -/
theorem tendsto_veryWeakBoundaryPairing {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    {hε : ℝ → L1L2Space T} {h : L1L2Space T}
    {φ₀ε : ℝ → L2Unit} {φ₀ : L2Unit}
    {φ₁ε : ℝ → WeightedHNeg1 α hα0 hα2} {φ₁ : WeightedHNeg1 α hα0 hα2}
    (hh : Tendsto (fun ε => toWeakSpace ℝ (L1L2Space T) (hε ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (toWeakSpace ℝ (L1L2Space T) h)))
    (hφ₀ : Tendsto (fun ε => toWeakSpace ℝ L2Unit (φ₀ε ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (toWeakSpace ℝ L2Unit φ₀)))
    (hφ₁ : Tendsto (fun ε => toWeakSpace ℝ (WeightedHNeg1 α hα0 hα2) (φ₁ε ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (toWeakSpace ℝ (WeightedHNeg1 α hα0 hα2) φ₁)))
    (u : 𝓓(timeOpens T, ℝ)) :
    Tendsto (fun ε => veryWeakBoundaryPairing hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) u)
      (𝓝[>] (0 : ℝ)) (𝓝 (veryWeakBoundaryPairing hα0 hα2 hT h φ₀ φ₁ u)) := by
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo_vws T
  have hu'_cont : Continuous (deriv (u : ℝ → ℝ)) := u.contDiff.continuous_deriv (by simp)
  have hu'_mem : MemLp (deriv (u : ℝ → ℝ)) 2 (volume.restrict (timeIoo T)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'_cont.continuousOn
    refine MemLp.of_bound
      ((hu'_cont.continuousOn.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hM t (Set.Ioo_subset_Icc_self ht)
  let u'Lp : L2Time T := hu'_mem.toLp (deriv (u : ℝ → ℝ))
  let L : (L1L2Space T × L2Unit × WeightedHNeg1 α hα0 hα2) →L[ℝ] ℝ :=
    -(innerSL ℝ u'Lp).comp (liftedBoundaryDerivL α hα0 hα2 hT)
  have hL_eq : ∀ (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2),
      L (g, z₀, z₁) = veryWeakBoundaryPairing hα0 hα2 hT g z₀ z₁ u := fun g z₀ z₁ => by
    simp only [L, neg_apply, ContinuousLinearMap.comp_apply,
      liftedBoundaryDerivL_apply, innerSL_apply_apply, veryWeakBoundaryPairing_def]
    congr 1
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu'_mem.coeFn_toLp] with t ht
    change ⟪u'Lp t, liftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ t⟫_ℝ = _
    rw [RCLike.inner_apply, conj_trivial, ht]
  let ℓ₁ : StrongDual ℝ (L1L2Space T) :=
    L.comp (ContinuousLinearMap.inl ℝ (L1L2Space T) (L2Unit × WeightedHNeg1 α hα0 hα2))
  let ℓ₂ : StrongDual ℝ L2Unit :=
    L.comp ((ContinuousLinearMap.inr ℝ (L1L2Space T) (L2Unit × WeightedHNeg1 α hα0 hα2)).comp
      (ContinuousLinearMap.inl ℝ L2Unit (WeightedHNeg1 α hα0 hα2)))
  let ℓ₃ : StrongDual ℝ (WeightedHNeg1 α hα0 hα2) :=
    L.comp ((ContinuousLinearMap.inr ℝ (L1L2Space T) (L2Unit × WeightedHNeg1 α hα0 hα2)).comp
      (ContinuousLinearMap.inr ℝ L2Unit (WeightedHNeg1 α hα0 hα2)))
  have hdecomp : ∀ (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2),
      veryWeakBoundaryPairing hα0 hα2 hT g z₀ z₁ u = ℓ₁ g + ℓ₂ z₀ + ℓ₃ z₁ := fun g z₀ z₁ => by
    rw [← hL_eq g z₀ z₁]
    have hp : (g, z₀, z₁) = (g, (0, 0)) + ((0, (z₀, 0)) + (0, (0, z₁))) := by simp
    rw [hp, map_add, map_add]
    simp only [ℓ₁, ℓ₂, ℓ₃, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply]
    have h0 : ((0 : L2Unit), (0 : WeightedHNeg1 α hα0 hα2)) = 0 := rfl
    rw [h0]; ring
  simp_rw [hdecomp]
  exact ((tendsto_dual_of_tendsto_toWeakSpace_vws hh ℓ₁).add
    (tendsto_dual_of_tendsto_toWeakSpace_vws hφ₀ ℓ₂)).add
    (tendsto_dual_of_tendsto_toWeakSpace_vws hφ₁ ℓ₃)

/-! ### Section 2: Double-Lifting Boundary Trace, Time-IBP Identity, and `B_ε → 0` -/

/-- Boundary normal derivative `Ψ_x(t, 1)` of the double-lifted weak solution `Ψ` on `[0, T]`
(`arXiv:2209.02108`, lines 1048-1058). -/
def doubleLiftedBoundaryDeriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) (t : ℝ) : ℝ :=
  if ht : t ∈ Set.Icc 0 T then
    boundaryDeriv hα0 ⟨doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t,
      doubleLiftedWeakSol_mem_opDomain hα0 hα2 hT g z₀ z₁ ht⟩
  else 0

theorem doubleLiftedBoundaryDeriv_eq_ofL2 {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    doubleLiftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ t =
      boundaryDerivOfL2 α
        (volterraFun (volterraL1L2L T hT g) t - veryWeakSol hα0 hα2 hT g z₀ z₁ t) := by
  simp only [doubleLiftedBoundaryDeriv, ht, ↓reduceDIte, boundaryDeriv_eq_ofL2,
    opApply_doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ ht]

private lemma classical_boundaryDeriv_primitive {α T : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (_hT : 0 < T)
    (d : ClassicalWaveData α hα0 hα2 T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    boundaryDerivOfL2 α (volterraFun d.f t - weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ t) =
      -boundaryDerivOfL2 α d.u₁ +
        ∫ s in (0 : ℝ)..t, classicalBoundaryDeriv (classicalWaveData_classicalSolution hα0 hα2 d) s
    := by
  set hsol := classicalWaveData_classicalSolution hα0 hα2 d
  set U := (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.duhamel
    (fun s => WithLp.toLp 2 (0, (d.fw s).val)) (WithLp.toLp 2 (⟨d.u₀⟩, d.u₁))
  obtain ⟨_, U', hU'_cont, hU'_spec⟩ :=
    TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff.mp hsol
  have hU0 : U 0 = WithLp.toLp 2 (⟨d.u₀⟩, d.u₁) :=
    (TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff.mp
      (classicalWaveData_isClassicalSolution hα0 hα2 d)).1
  have hfw_cont : ContinuousOn (fun s => (d.fw s).val) (Set.Icc 0 T) :=
    ((WeightedH1.valL.continuous.comp d.hfw_cont).congr fun _ =>
      WeightedH1.valL_apply _).continuousOn
  have hU'_T : ContinuousOn U' (Set.Icc 0 T) := hU'_cont.mono fun _ h => h.1
  have hop_cont : ContinuousOn (fun s => (d.fw s).val - WithLp.snd (U' s)) (Set.Icc 0 T) :=
    hfw_cont.sub ((WithLp.sndL 2 ℝ _ _).continuous.comp_continuousOn hU'_T)
  have hop_int : IntervalIntegrable (fun s => (d.fw s).val - WithLp.snd (U' s)) volume 0 t :=
    (hop_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hfw_int : IntervalIntegrable (fun s => (d.fw s).val) volume 0 t :=
    (hfw_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hU'snd_int : IntervalIntegrable (fun s => WithLp.snd (U' s)) volume 0 t :=
    (((WithLp.sndL 2 ℝ _ _).continuous.comp_continuousOn hU'_T).mono
      (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hcomm := (boundaryDerivOfL2 α).intervalIntegral_comp_comm hop_int
  have hbd_congr :
      ∫ s in (0 : ℝ)..t, boundaryDerivOfL2 α ((d.fw s).val - WithLp.snd (U' s)) =
        ∫ s in (0 : ℝ)..t, classicalBoundaryDeriv hsol s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    obtain ⟨hUs_dom, _, hUs_eq⟩ := hU'_spec s hs.1
    obtain ⟨hu_dom, _, hw_val⟩ := mem_waveGenerator_domain_iff.mp hUs_dom
    have hop : (d.fw s).val - WithLp.snd (U' s) =
        opApply hα0 ⟨(WithLp.fst (U s)).toH1, hu_dom⟩ := by
      rw [hUs_eq, waveGenerator_apply ⟨U s, hUs_dom⟩ hw_val]; simp
    rw [hop, ← boundaryDeriv_eq_ofL2, ← classicalBoundaryDeriv_eq_of_mem hsol hs.1 hu_dom]
  have hvol_eq : ∫ s in (0 : ℝ)..t, (d.fw s).val = volterraFun d.f t := by
    rw [volterraFun_def, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2) d.hf_ae]
      with s hs
    exact hs.symm
  have hftc_snd : ∫ s in (0 : ℝ)..t, WithLp.snd (U' s) =
      weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ t - d.u₁ := by
    have hU_cont : ContinuousOn (fun s => WithLp.snd (U s)) (Set.Icc 0 t) := by
      have hU_c := hsol.continuousOn.mono (fun s (hs : s ∈ Set.Icc 0 t) => hs.1)
      exact (WithLp.sndL 2 ℝ _ _).continuous.comp_continuousOn hU_c
    have hU_deriv : ∀ s ∈ Set.Ioo 0 t,
        HasDerivAt (fun τ => WithLp.snd (U τ)) (WithLp.snd (U' s)) s := fun s hs => by
      obtain ⟨_, hd, _⟩ := hU'_spec s hs.1.le
      exact ((WithLp.sndL 2 ℝ _ _).hasFDerivAt.comp_hasDerivWithinAt s hd).hasDerivAt
        (Ici_mem_nhds hs.1)
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hU_cont hU_deriv
      hU'snd_int
    have hUt : WithLp.snd (U t) = weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ t := by
      have heq := waveDuhamel_eq_duhamel_of_classicalWaveData hα0 hα2 d ht
      rw [waveDuhamel_eq_mk_weakSol] at heq
      dsimp only [U]
      rw [← heq]; rfl
    have hU0_snd : WithLp.snd (U 0) = d.u₁ := by rw [hU0]; rfl
    rw [hUt, hU0_snd] at hres
    exact hres
  have hsub_int : ∫ s in (0 : ℝ)..t, ((d.fw s).val - WithLp.snd (U' s)) =
      (volterraFun d.f t - weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ t) + d.u₁ := by
    rw [intervalIntegral.integral_sub hfw_int hU'snd_int, hvol_eq, hftc_snd]
    abel
  rw [← hbd_congr, hcomm, hsub_int, map_add]
  ring

private lemma integral_weakBoundaryDeriv_mul_deriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T) (f : L1L2Space T) (u₀ : WeightedH1 α) (u₁ : L2Unit)
    (u : 𝓓(timeOpens T, ℝ)) :
    ∫ t in timeIoo T, weakBoundaryDeriv hα0 hα2 hT f u₀ u₁ t * deriv (u : ℝ → ℝ) t =
      -∫ t in timeIoo T,
        boundaryDerivOfL2 α (volterraFun f t - weakSolDeriv hα0 hα2 f u₀ u₁ t) *
          deriv (deriv (u : ℝ → ℝ)) t := by
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo_vws T
  have hu'_smooth : ContDiff ℝ ∞ (deriv (u : ℝ → ℝ)) := contDiff_infty_deriv u.contDiff
  have hu'_supp : tsupport (deriv (u : ℝ → ℝ)) ⊆ timeIoo T :=
    tsupport_deriv_subset.trans u.tsupport_subset
  have hcl : ∀ d : ClassicalWaveData α hα0 hα2 T,
      ∫ t in timeIoo T, weakBoundaryDeriv hα0 hα2 hT d.f d.u₀ d.u₁ t * deriv (u : ℝ → ℝ) t =
        -∫ t in timeIoo T,
          boundaryDerivOfL2 α (volterraFun d.f t - weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ t) *
            deriv (deriv (u : ℝ → ℝ)) t := fun d => by
    set hsol := classicalWaveData_classicalSolution hα0 hα2 d
    set U := (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup.duhamel
      (fun s => WithLp.toLp 2 (0, (d.fw s).val)) (WithLp.toLp 2 (⟨d.u₀⟩, d.u₁))
    have hcl_cont : ContinuousOn (classicalBoundaryDeriv hsol) (Set.Icc 0 T) := by
      obtain ⟨_, U', hU'_cont, hU'_spec⟩ :=
        TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff.mp hsol
      have hfw_cont : ContinuousOn (fun s => (d.fw s).val) (Set.Icc 0 T) :=
        ((WeightedH1.valL.continuous.comp d.hfw_cont).congr fun _ =>
          WeightedH1.valL_apply _).continuousOn
      have hU'_T : ContinuousOn U' (Set.Icc 0 T) := hU'_cont.mono fun _ h => h.1
      refine ((boundaryDerivOfL2 α).continuous.comp_continuousOn
        (hfw_cont.sub ((WithLp.sndL 2 ℝ _ _).continuous.comp_continuousOn hU'_T))).congr
        fun t ht => ?_
      obtain ⟨hUt_dom, _, hUt_eq⟩ := hU'_spec t ht.1
      obtain ⟨hu_dom, _, hw_val⟩ := mem_waveGenerator_domain_iff.mp hUt_dom
      have hop : (d.fw t).val - WithLp.snd (U' t) =
          opApply hα0 ⟨(WithLp.fst (U t)).toH1, hu_dom⟩ := by
        rw [hUt_eq, waveGenerator_apply ⟨U t, hUt_dom⟩ hw_val]; simp
      dsimp only [Function.comp_def, Pi.sub_apply]
      rw [classicalBoundaryDeriv_eq_of_mem hsol ht.1 hu_dom, boundaryDeriv_eq_ofL2, ← hop]; rfl
    have hprim : ∀ t ∈ Set.Icc 0 T,
        boundaryDerivOfL2 α (volterraFun d.f t - weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ t) =
          boundaryDerivOfL2 α (volterraFun d.f 0 - weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ 0) +
            ∫ s in (0 : ℝ)..t, classicalBoundaryDeriv hsol s := fun t ht => by
      rw [volterraFun_zero, weakSolDeriv_zero_time, zero_sub, map_neg]
      exact classical_boundaryDeriv_primitive hα0 hα2 hT d ht
    have hibp := integral_mul_deriv_of_primitive hT hcl_cont hprim hu'_smooth hu'_supp
    rw [← hibp]
    refine integral_congr_ae ?_
    filter_upwards [weakBoundaryDeriv_eq_classical_ae hα0 hα2 hT d] with t ht
    rw [ht]
  obtain ⟨d, δ, hfd, hu₀d, hu₁d, hδ0, hδ_nn, hδ_bd⟩ :=
    exists_classical_approx_unif hα0 hα2 hT f u₀ u₁
  have hLHS : Tendsto (fun n => ∫ t in timeIoo T,
        weakBoundaryDeriv hα0 hα2 hT (d n).f (d n).u₀ (d n).u₁ t * deriv (u : ℝ → ℝ) t)
      atTop
      (𝓝 (∫ t in timeIoo T, weakBoundaryDeriv hα0 hα2 hT f u₀ u₁ t * deriv (u : ℝ → ℝ) t)) := by
    have hu'_cont : Continuous (deriv (u : ℝ → ℝ)) := u.contDiff.continuous_deriv (by simp)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'_cont.continuousOn
    have hu'_mem : MemLp (deriv (u : ℝ → ℝ)) 2 (volume.restrict (timeIoo T)) := by
      refine MemLp.of_bound
        ((hu'_cont.continuousOn.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioo) M ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hM t (Set.Ioo_subset_Icc_self ht)
    let u'Lp : L2Time T := hu'_mem.toLp (deriv (u : ℝ → ℝ))
    have hcont : Continuous (fun p : L1L2Space T × WeightedH1 α × L2Unit =>
        ⟪u'Lp, weakBoundaryDerivL α hα0 hα2 hT p⟫_ℝ) :=
      ((innerSL ℝ u'Lp).comp (weakBoundaryDerivL α hα0 hα2 hT)).continuous
    have hpair : ∀ (g : L1L2Space T) (v₀ : WeightedH1 α) (v₁ : L2Unit),
        ⟪u'Lp, weakBoundaryDerivL α hα0 hα2 hT (g, v₀, v₁)⟫_ℝ =
          ∫ t in timeIoo T, weakBoundaryDeriv hα0 hα2 hT g v₀ v₁ t * deriv (u : ℝ → ℝ) t :=
      fun g v₀ v₁ => by
        rw [weakBoundaryDerivL_apply, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hu'_mem.coeFn_toLp] with t ht
        change ⟪u'Lp t, weakBoundaryDeriv hα0 hα2 hT g v₀ v₁ t⟫_ℝ = _
        rw [RCLike.inner_apply, conj_trivial, ht]
    simpa only [Function.comp_def, hpair] using
      hcont.continuousAt.tendsto.comp (hfd.prodMk_nhds (hu₀d.prodMk_nhds hu₁d))
  have hRHS : Tendsto (fun n => -∫ t in timeIoo T,
        boundaryDerivOfL2 α
          (volterraFun (d n).f t - weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t) *
          deriv (deriv (u : ℝ → ℝ)) t)
      atTop
      (𝓝 (-∫ t in timeIoo T,
        boundaryDerivOfL2 α (volterraFun f t - weakSolDeriv hα0 hα2 f u₀ u₁ t) *
          deriv (deriv (u : ℝ → ℝ)) t)) := by
    have hu''_cont : Continuous (deriv (deriv (u : ℝ → ℝ))) :=
      hu'_smooth.continuous_deriv (by simp)
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu''_cont.continuousOn
    set M := max M₀ 0
    have hM0 : 0 ≤ M := le_max_right _ _
    have hMu : ∀ t ∈ Set.Icc 0 T, |deriv (deriv (u : ℝ → ℝ)) t| ≤ M :=
      fun t ht => (hM₀ t ht).trans (le_max_left _ _)
    have hint_W : ∀ (g : L1L2Space T) (v₀ : WeightedH1 α) (v₁ : L2Unit),
        IntegrableOn (fun t =>
          boundaryDerivOfL2 α (volterraFun g t - weakSolDeriv hα0 hα2 g v₀ v₁ t) *
            deriv (deriv (u : ℝ → ℝ)) t) (timeIoo T) volume := fun g v₀ v₁ =>
      ((((boundaryDerivOfL2 α).continuous.comp_continuousOn
        ((continuousOn_volterraFun hT g).sub (continuousOn_weakSolDeriv hα0 hα2 hT g v₀ v₁))).mul
        hu''_cont.continuousOn).integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
    refine Tendsto.neg ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hfn : Tendsto (fun n => ‖(d n).f - f‖) atTop (𝓝 0) := by
      simpa [sub_self] using (hfd.sub (tendsto_const_nhds (x := f))).norm
    have hlim0 : Tendsto (fun n => T * (‖boundaryDerivOfL2 α‖ * (‖(d n).f - f‖ + δ n) * M))
        atTop (𝓝 0) := by
      simpa using (((hfn.add hδ0).const_mul ‖boundaryDerivOfL2 α‖).mul_const M).const_mul T
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim0
    rw [Real.norm_eq_abs, ← integral_sub (hint_W (d n).f (d n).u₀ (d n).u₁) (hint_W f u₀ u₁)]
    have hconst : T * (‖boundaryDerivOfL2 α‖ * (‖(d n).f - f‖ + δ n) * M) =
        ∫ _t in timeIoo T, ‖boundaryDerivOfL2 α‖ * (‖(d n).f - f‖ + δ n) * M := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hT.le]
    rw [hconst]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
      ((hint_W (d n).f (d n).u₀ (d n).u₁).sub (hint_W f u₀ u₁)).norm
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
      measurableSet_Ioo fun t ht => ?_)
    have htIcc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
    have hdiff : boundaryDerivOfL2 α
        (volterraFun (d n).f t - weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t) *
        deriv (deriv (u : ℝ → ℝ)) t -
        boundaryDerivOfL2 α (volterraFun f t - weakSolDeriv hα0 hα2 f u₀ u₁ t) *
        deriv (deriv (u : ℝ → ℝ)) t =
        boundaryDerivOfL2 α ((volterraFun ((d n).f - f) t) -
          (weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t -
            weakSolDeriv hα0 hα2 f u₀ u₁ t)) *
        deriv (deriv (u : ℝ → ℝ)) t := by
      have hv_sub : volterraFun ((d n).f - f) t = volterraFun (d n).f t - volterraFun f t := by
        have h1 := volterraFun_add (d n).f (-f) htIcc
        have h2 := volterraFun_smul (-1 : ℝ) f htIcc
        simp only [neg_one_smul] at h2
        rw [sub_eq_add_neg, h1, h2, ← sub_eq_add_neg]
      rw [hv_sub, ← sub_mul, ← map_sub]
      congr 2; abel
    rw [hdiff, abs_mul]
    have h1 : |boundaryDerivOfL2 α ((volterraFun ((d n).f - f) t) -
        (weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t - weakSolDeriv hα0 hα2 f u₀ u₁ t))| ≤
        ‖boundaryDerivOfL2 α‖ * (‖(d n).f - f‖ + δ n) := by
      refine ((boundaryDerivOfL2 α).le_opNorm _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (norm_sub_le _ _).trans
        (add_le_add (norm_volterraFun_le _ htIcc) (hδ_bd n t htIcc).1)
    exact mul_le_mul h1 (hMu t htIcc) (abs_nonneg _)
      (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (hδ_nn n)))
  have heq : (fun n => ∫ t in timeIoo T,
        weakBoundaryDeriv hα0 hα2 hT (d n).f (d n).u₀ (d n).u₁ t * deriv (u : ℝ → ℝ) t) =
      (fun n => -∫ t in timeIoo T,
        boundaryDerivOfL2 α
          (volterraFun (d n).f t - weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t) *
          deriv (deriv (u : ℝ → ℝ)) t) := funext fun n => hcl (d n)
  rw [heq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

/-- Exact time integration-by-parts identity relating the single-lifted boundary trace `Φ_x(·, 1)`
and the double-lifted boundary trace `Ψ_x(·, 1)` against any `u ∈ 𝓓(0, T)`. -/
theorem integral_liftedBoundaryDeriv_mul_deriv {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T) (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    (u : 𝓓(timeOpens T, ℝ)) :
    ∫ t in timeIoo T, liftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ t * deriv (u : ℝ → ℝ) t =
      -∫ t in timeIoo T,
        doubleLiftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ t * deriv (deriv (u : ℝ → ℝ)) t := by
  rw [liftedBoundaryDeriv_def,
    integral_weakBoundaryDeriv_mul_deriv hα0 hα2 hT (volterraL1L2L T hT g)
      (liftedInit hα0 hα2 z₁) z₀ u]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [doubleLiftedBoundaryDeriv_eq_ofL2 hα0 hα2 hT g z₀ z₁ (Set.Ioo_subset_Icc_self ht),
    veryWeakSol_def]

private lemma abs_fluxRep_sub_one_le (α : ℝ) (f : L2Unit) {ξ : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) :
    |fluxRep α f 1 - fluxRep α f ξ| ≤ Real.sqrt (1 - ξ) * ‖f‖ := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo ξ 1)) := isFiniteMeasure_Ioo_vws ξ 1
  have hsub : Set.Ioo ξ 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left hξ0
  have hac : AbsolutelyContinuousOnInterval (fluxRep α f) ξ 1 :=
    (fluxRep_absolutelyContinuous α f).mono (by
      rw [Set.uIcc_of_le hξ1, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_left hξ0)
  have hftc := hac.integral_deriv_eq_sub
  have hint_eq : ∫ s in ξ..1, deriv (fluxRep α f) s = -∫ s in Set.Ioo ξ 1, f s := by
    rw [intervalIntegral.integral_of_le hξ1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (deriv_fluxRep_ae α f)] with s hs
    exact hs
  rw [← hftc, hint_eq, abs_neg]
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Set.Ioo ξ 1)) := memLp_const 1
  have h2 : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Set.Ioo ξ 1)) :=
    (Lp.memLp f).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hcs := abs_integral_mul_Ioo_le hξ1 h1 h2
  have hlhs : ∫ x in Set.Ioo ξ 1, (1 : ℝ) * f x = ∫ x in Set.Ioo ξ 1, f x := by
    simp only [one_mul]
  have hsq1 : ∫ _x in Set.Ioo ξ 1, ((1 : ℝ) ^ 2) = 1 - ξ := by
    simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hξ1)]
  have hsq2 : ∫ x in Set.Ioo ξ 1, (f x) ^ 2 ≤ ‖f‖ ^ 2 := integral_sq_Ioo_le_norm_sq f hsub
  rw [hlhs, hsq1] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  calc Real.sqrt (∫ x in Set.Ioo ξ 1, (f x) ^ 2)
      ≤ Real.sqrt (‖f‖ ^ 2) := Real.sqrt_le_sqrt hsq2
    _ = ‖f‖ := Real.sqrt_sq (norm_nonneg f)

private lemma abs_one_sub_rpow_neg_le {α : ℝ} (hα0 : 0 < α) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    |1 - ξ ^ (-α)| ≤ α * (2 : ℝ) ^ (α + 1) * (1 - ξ) := by
  have hd : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1,
      HasDerivWithinAt (fun y : ℝ => y ^ (-α)) ((-α) * s ^ (-α - 1)) (Set.Icc (1 / 2 : ℝ) 1) s :=
    fun s hs =>
      (Real.hasDerivAt_rpow_const (p := -α) (Or.inl (by linarith [hs.1]))).hasDerivWithinAt
  have hbd : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, ‖(-α) * s ^ (-α - 1)‖ ≤ α * (2 : ℝ) ^ (α + 1) :=
    fun s hs => by
      have hs0 : 0 < s := by linarith [hs.1]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hα0,
        abs_of_nonneg (Real.rpow_nonneg hs0.le _)]
      refine mul_le_mul_of_nonneg_left ?_ hα0.le
      have hpow : s ^ (-α - 1) ≤ (1 / 2 : ℝ) ^ (-α - 1) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hs.1 (by linarith)
      have hhalf : (1 / 2 : ℝ) ^ (-α - 1) = (2 : ℝ) ^ (α + 1) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      rwa [hhalf] at hpow
  have hmvt := (convex_Icc (1 / 2 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    hξ ⟨by norm_num, le_rfl⟩
  rw [Real.one_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hξ.2)] at hmvt
  exact hmvt

private lemma abs_three_div_cube_integral_rep_add_boundaryDeriv_le {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (u : opDomain α) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    |(3 / ε ^ 3) * (∫ x in Set.Ioo (1 - ε) 1, (1 - x) * u.1.rep x) + boundaryDeriv hα0 u| ≤
      (1 + α * (2 : ℝ) ^ (α + 1) * (‖boundaryDerivOfL2 α‖ + 1)) * Real.sqrt ε *
        ‖opApply hα0 u‖ := by
  have hε0 : 0 < ε := hε.1
  set f := opApply hα0 u
  set K := (1 + α * (2 : ℝ) ^ (α + 1) * (‖boundaryDerivOfL2 α‖ + 1)) * Real.sqrt ε * ‖f‖
  have hK0 : 0 ≤ K := by positivity
  have h1ε_ge : (1 / 2 : ℝ) ≤ 1 - ε := by linarith [hε.2]
  have h1ε_pos : 0 < 1 - ε := by linarith [hε.2]
  have hflux_bd : ∀ ξ ∈ Set.Icc (1 - ε) 1,
      |fluxRep α f 1 - ξ ^ (-α) * fluxRep α f ξ| ≤ K := fun ξ hξ => by
    have hξ_half : ξ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨h1ε_ge.trans hξ.1, hξ.2⟩
    have hξ0 : 0 ≤ ξ := by linarith [hξ_half.1]
    have h1ξ0 : 0 ≤ 1 - ξ := sub_nonneg.mpr hξ.2
    have h1 := abs_fluxRep_sub_one_le α f hξ0 hξ.2
    have h2 : |fluxRep α f ξ| ≤ (‖boundaryDerivOfL2 α‖ + 1) * ‖f‖ := by
      have hb1 : |fluxRep α f 1| ≤ ‖boundaryDerivOfL2 α‖ * ‖f‖ := by
        simpa [boundaryDerivOfL2_apply] using (boundaryDerivOfL2 α).le_opNorm f
      have hsq1 : Real.sqrt (1 - ξ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have htri : |fluxRep α f ξ| ≤ |fluxRep α f 1| + |fluxRep α f 1 - fluxRep α f ξ| := by
        calc |fluxRep α f ξ| = |fluxRep α f 1 - (fluxRep α f 1 - fluxRep α f ξ)| := by ring_nf
          _ ≤ |fluxRep α f 1| + |fluxRep α f 1 - fluxRep α f ξ| := abs_sub _ _
      nlinarith [norm_nonneg f]
    have h3 := abs_one_sub_rpow_neg_le hα0 hξ_half
    have h1ξ_le_sqrt : 1 - ξ ≤ Real.sqrt ε := by
      have h1ξ_le_ε : 1 - ξ ≤ ε := by linarith [hξ.1]
      have hε_le_1 : ε ≤ 1 := by linarith [hε.2]
      have hsq : (1 - ξ) ^ 2 ≤ ε := by nlinarith
      calc 1 - ξ = Real.sqrt ((1 - ξ) ^ 2) := (Real.sqrt_sq h1ξ0).symm
        _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt hsq
    have hsqrt_le : Real.sqrt (1 - ξ) ≤ Real.sqrt ε := Real.sqrt_le_sqrt (by linarith [hξ.1])
    have hsplit : fluxRep α f 1 - ξ ^ (-α) * fluxRep α f ξ =
        (fluxRep α f 1 - fluxRep α f ξ) + (1 - ξ ^ (-α)) * fluxRep α f ξ := by ring
    rw [hsplit]
    calc |(fluxRep α f 1 - fluxRep α f ξ) + (1 - ξ ^ (-α)) * fluxRep α f ξ|
        ≤ |fluxRep α f 1 - fluxRep α f ξ| + |(1 - ξ ^ (-α)) * fluxRep α f ξ| := abs_add_le _ _
      _ = |fluxRep α f 1 - fluxRep α f ξ| + |1 - ξ ^ (-α)| * |fluxRep α f ξ| := by rw [abs_mul]
      _ ≤ Real.sqrt (1 - ξ) * ‖f‖ +
            (α * (2 : ℝ) ^ (α + 1) * (1 - ξ)) * ((‖boundaryDerivOfL2 α‖ + 1) * ‖f‖) :=
          add_le_add h1 (mul_le_mul h3 h2 (abs_nonneg _)
            (mul_nonneg (by positivity) h1ξ0))
      _ ≤ Real.sqrt ε * ‖f‖ +
            (α * (2 : ℝ) ^ (α + 1) * Real.sqrt ε) * ((‖boundaryDerivOfL2 α‖ + 1) * ‖f‖) := by
          refine add_le_add (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg f)) ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1ξ_le_sqrt (by positivity))
            (by positivity)
      _ = K := by ring
  have hrep_flux : ∀ x ∈ Set.Ioo (1 - ε) 1,
      u.1.rep x = -(∫ ξ in x..1, ξ ^ (-α) * fluxRep α f ξ) := fun x hx => by
    have hx0 : 0 < x := lt_trans h1ε_pos hx.1
    rw [u.1.rep_eq_neg_integral hx0 hx.2.le]
    congr 1
    rw [intervalIntegral.integral_of_le hx.2.le, intervalIntegral.integral_of_le hx.2.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_left hx0.le)
        (wDeriv_eq_rpow_fluxRep_ae hα0 hα2 u), ae_restrict_mem measurableSet_Ioo] with ξ hξ hξIoo
    have hξ0 : 0 < ξ := lt_trans hx0 hξIoo.1
    rw [hξ, ← mul_assoc, ← Real.rpow_add hξ0, show -(α / 2) + -(α / 2) = -α by ring]
  have hbd_repr : boundaryDeriv hα0 u =
      (3 / ε ^ 3) * ∫ x in Set.Ioo (1 - ε) 1, (1 - x) * (1 - x) * fluxRep α f 1 := by
    have hconst : ∫ x in Set.Ioo (1 - ε) 1, (1 - x) * (1 - x) * fluxRep α f 1 =
        (∫ x in Set.Ioo (1 - ε) 1, (1 - x) ^ 2) * fluxRep α f 1 := by
      rw [← integral_mul_const]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring
    rw [hconst, integral_one_sub_sq hε0.le, boundaryDeriv_eq_ofL2, boundaryDerivOfL2_apply]
    field_simp [hε0.ne']
    rfl
  have hint_rep : IntegrableOn (fun x => (1 - x) * u.1.rep x) (Set.Ioo (1 - ε) 1) volume := by
    have hcont_rep : ContinuousOn u.1.rep (Set.Icc (1 - ε) 1) := by
      have hac := (rep_ac_on_pos h1ε_pos (by linarith) u.1).continuousOn
      rwa [Set.uIcc_of_le (by linarith)] at hac
    exact (((continuous_const.sub continuous_id).continuousOn.mul hcont_rep).integrableOn_compact
      isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hint_c : IntegrableOn (fun x => (1 - x) * (1 - x) * fluxRep α f 1)
      (Set.Ioo (1 - ε) 1) volume :=
    ((((continuous_const.sub continuous_id).mul
      (continuous_const.sub continuous_id)).mul_const _).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [hbd_repr, ← mul_add, ← integral_add hint_rep hint_c, abs_mul,
    abs_of_pos (by positivity : 0 < 3 / ε ^ 3)]
  have hpt : ∀ x ∈ Set.Ioo (1 - ε) 1,
      |(1 - x) * u.1.rep x + (1 - x) * (1 - x) * fluxRep α f 1| ≤ (1 - x) ^ 2 * K := fun x hx => by
    have hx0 : 0 < x := lt_trans h1ε_pos hx.1
    have hcont_integrand : ContinuousOn (fun ξ => ξ ^ (-α) * fluxRep α f ξ) (Set.Icc x 1) :=
      (continuousOn_rpow_Icc hx0).mul
        ((fluxRep_continuousOn α f).mono (Set.Icc_subset_Icc_left hx0.le))
    have hint_f : IntervalIntegrable (fun ξ => ξ ^ (-α) * fluxRep α f ξ) volume x 1 :=
      hcont_integrand.intervalIntegrable_of_Icc hx.2.le
    have h1x : (1 - x) * fluxRep α f 1 = ∫ _ξ in x..1, fluxRep α f 1 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hrew : (1 - x) * u.1.rep x + (1 - x) * (1 - x) * fluxRep α f 1 =
        (1 - x) * ∫ ξ in x..1, (fluxRep α f 1 - ξ ^ (-α) * fluxRep α f ξ) := by
      rw [hrep_flux x hx, mul_assoc (1 - x) (1 - x), h1x,
        intervalIntegral.integral_sub intervalIntegrable_const hint_f]
      ring
    rw [hrew, abs_mul, abs_of_pos (sub_pos.mpr hx.2)]
    have hint_le : |∫ ξ in x..1, (fluxRep α f 1 - ξ ^ (-α) * fluxRep α f ξ)| ≤ K * (1 - x) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := K)
        (a := x) (b := 1) (f := fun ξ => fluxRep α f 1 - ξ ^ (-α) * fluxRep α f ξ)
        fun ξ hξ => by
          rw [Set.uIoc_of_le hx.2.le] at hξ
          exact hflux_bd ξ ⟨hx.1.le.trans hξ.1.le, hξ.2⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2.le)] at h
    calc (1 - x) * |∫ ξ in x..1, (fluxRep α f 1 - ξ ^ (-α) * fluxRep α f ξ)|
        ≤ (1 - x) * (K * (1 - x)) := mul_le_mul_of_nonneg_left hint_le (sub_nonneg.mpr hx.2.le)
      _ = (1 - x) ^ 2 * K := by ring
  have htot : |∫ x in Set.Ioo (1 - ε) 1,
        ((1 - x) * u.1.rep x + (1 - x) * (1 - x) * fluxRep α f 1)| ≤
      ∫ x in Set.Ioo (1 - ε) 1, (1 - x) ^ 2 * K :=
    abs_integral_le_integral_abs.trans (setIntegral_mono_on (hint_rep.add hint_c).norm
      ((((continuous_const.sub continuous_id).pow 2).mul_const K).continuousOn.integrableOn_compact
        isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self) measurableSet_Ioo hpt)
  rw [integral_mul_const, integral_one_sub_sq hε0.le] at htot
  calc (3 / ε ^ 3) * |∫ x in Set.Ioo (1 - ε) 1,
        ((1 - x) * u.1.rep x + (1 - x) * (1 - x) * fluxRep α f 1)|
      ≤ (3 / ε ^ 3) * (ε ^ 3 / 3 * K) := mul_le_mul_of_nonneg_left htot (by positivity)
    _ = K := by field_simp [hε0.ne']

/-- Uniform near-boundary flux approximation for the double-lifted solution `Ψ`:
`|(3 / ε^3) ∫_{1-ε}^1 (1 - x) Ψ(t, x) dx + Ψ_x(t, 1)| ≤ K (‖g‖ + ‖z₀‖ + ‖z₁‖) √ε`. -/
theorem abs_doubleLifted_boundary_approx_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2),
        ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ t ∈ Set.Icc 0 T,
          |(3 / ε ^ 3) * (∫ x in Set.Ioo (1 - ε) 1,
              (1 - x) * (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t).rep x) +
            doubleLiftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ t| ≤
            K * (‖g‖ + ‖z₀‖ + ‖z₁‖) * Real.sqrt ε := by
  obtain ⟨C, hC, hC_bd⟩ := norm_opApply_doubleLiftedWeakSol_le hα0 hα2 hT
  set C₀ := 1 + α * (2 : ℝ) ^ (α + 1) * (‖boundaryDerivOfL2 α‖ + 1)
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨C₀ * C, by positivity, fun g z₀ z₁ ε hε t ht => ?_⟩
  simp only [doubleLiftedBoundaryDeriv, ht, ↓reduceDIte]
  have h1 := abs_three_div_cube_integral_rep_add_boundaryDeriv_le hα0 hα2
    ⟨doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t,
      doubleLiftedWeakSol_mem_opDomain hα0 hα2 hT g z₀ z₁ ht⟩ hε
  have h2 := hC_bd g z₀ z₁ t ht
  calc _ ≤ C₀ * Real.sqrt ε * ‖opApply hα0 ⟨doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t,
          doubleLiftedWeakSol_mem_opDomain hα0 hα2 hT g z₀ z₁ ht⟩‖ := h1
    _ ≤ C₀ * Real.sqrt ε * (C * (‖g‖ + ‖z₀‖ + ‖z₁‖)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (C₀ * C) * (‖g‖ + ‖z₀‖ + ‖z₁‖) * Real.sqrt ε := by ring

/-- The linear weight `x ↦ 1 - x` truncated to `(1 - ε, 1)` viewed in `L^2(0, 1)`. -/
private lemma memLp_boundaryWeight {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε < 1) :
    MemLp ((Set.Ioo (1 - ε) 1).indicator (fun x : ℝ => 1 - x)) 2 (volume.restrict unitIoo) := by
  have _ : IsFiniteMeasure (volume.restrict unitIoo) := isFiniteMeasure_Ioo_vws 0 1
  refine MemLp.of_bound
    (((continuous_const.sub continuous_id).aestronglyMeasurable).indicator measurableSet_Ioo) 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
  by_cases hx : x ∈ Set.Ioo (1 - ε) 1
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx.2)]
    linarith [hx.1]
  · rw [Set.indicator_of_notMem hx, norm_zero]; exact zero_le_one

private def boundaryWeightL2 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : L2Unit :=
  (memLp_boundaryWeight hε0 hε1).toLp _

private lemma inner_boundaryWeightL2 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (f : L2Unit) :
    ⟪f, boundaryWeightL2 hε0 hε1⟫_ℝ = ∫ x in Set.Ioo (1 - ε) 1, (1 - x) * f x := by
  rw [boundaryWeightL2, L2.inner_def]
  have h1 : ∫ x in unitIoo, ⟪f x, (memLp_boundaryWeight hε0 hε1).toLp _ x⟫_ℝ =
      ∫ x in unitIoo, (Set.Ioo (1 - ε) 1).indicator (fun x => (1 - x) * f x) x := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_boundaryWeight hε0 hε1).coeFn_toLp] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx]
    by_cases hmem : x ∈ Set.Ioo (1 - ε) 1
    · simp [hmem]
    · simp [hmem]
  rw [h1, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_left (by linarith))]

private lemma integral_one_sub_mul_ibp {T ε : ℝ} (hT : 0 < T) (hε0 : 0 < ε) (hε1 : ε < 1)
    {F F' : ℝ → L2Unit} (hF' : ContinuousOn F' (Set.Icc 0 T))
    (hprim : ∀ t ∈ Set.Icc 0 T, F t = F 0 + ∫ s in (0 : ℝ)..t, F' s)
    {v : ℝ → ℝ} (hv_smooth : ContDiff ℝ ∞ v) (hv_supp : tsupport v ⊆ timeIoo T) :
    ∫ t in timeIoo T, v t * (∫ x in Set.Ioo (1 - ε) 1, (1 - x) * F' t x) =
      -∫ t in timeIoo T, deriv v t * (∫ x in Set.Ioo (1 - ε) 1, (1 - x) * F t x) := by
  let ψ := boundaryWeightL2 hε0 hε1
  have h1 : ∀ t, ∫ x in Set.Ioo (1 - ε) 1, (1 - x) * F' t x = ⟪F' t, ψ⟫_ℝ :=
    fun t => (inner_boundaryWeightL2 hε0 hε1 (F' t)).symm
  have h2 : ∀ t, ∫ x in Set.Ioo (1 - ε) 1, (1 - x) * F t x = ⟪F t, ψ⟫_ℝ :=
    fun t => (inner_boundaryWeightL2 hε0 hε1 (F t)).symm
  simp_rw [h1, h2]
  have hcF' : ContinuousOn (fun t => ⟪F' t, ψ⟫_ℝ) (Set.Icc 0 T) :=
    hF'.inner continuousOn_const
  have hpr : ∀ t ∈ Set.Icc 0 T, ⟪F t, ψ⟫_ℝ = ⟪F 0, ψ⟫_ℝ + ∫ s in (0 : ℝ)..t, ⟪F' s, ψ⟫_ℝ :=
    fun t ht => by
      rw [hprim t ht, inner_add_left]; congr 1
      have hint : IntervalIntegrable F' volume 0 t :=
        (hF'.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hcomm := (innerSL ℝ ψ).intervalIntegral_comp_comm hint
      simp only [innerSL_apply_apply] at hcomm
      rw [real_inner_comm ψ (∫ s in (0 : ℝ)..t, F' s), ← hcomm]
      exact intervalIntegral.integral_congr fun s _ => real_inner_comm (F' s) ψ
  have hibp := integral_mul_deriv_of_primitive hT hcF' hpr hv_smooth hv_supp
  have hL : ∫ t in timeIoo T, v t * ⟪F' t, ψ⟫_ℝ = ∫ t in timeIoo T, ⟪F' t, ψ⟫_ℝ * v t :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ => mul_comm _ _
  have hR : ∫ t in timeIoo T, deriv v t * ⟪F t, ψ⟫_ℝ = ∫ t in timeIoo T, ⟪F t, ψ⟫_ℝ * deriv v t :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ => mul_comm _ _
  rw [hL, hR, hibp]

/-- The main boundary-layer term `A_ε` in the proof of Theorem 3.1
(`arXiv:2209.02108`, line 1020). -/
def boundaryMainTerm {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    (u : 𝓓(timeOpens T, ℝ)) (ε : ℝ) : ℝ :=
  -(3 / ε ^ 3) * (∫ t in timeIoo T,
    u t * (∫ x in Set.Ioo (1 - ε) 1, (1 - x) * veryWeakSol hα0 hα2 hT g z₀ z₁ t x))

/-- The boundary remainder term `B_ε` in the proof of Theorem 3.1
(`arXiv:2209.02108`, lines 1024-1025). -/
def boundaryRemainder {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    (u : 𝓓(timeOpens T, ℝ)) (ε : ℝ) : ℝ :=
  -(3 / ε ^ 3) * (∫ t in timeIoo T,
      deriv (u : ℝ → ℝ) t *
        (∫ x in Set.Ioo (1 - ε) 1, (1 - x) * (liftedWeakSol hα0 hα2 hT g z₀ z₁ t).val x)) -
    (∫ t in timeIoo T, liftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ t * deriv (u : ℝ → ℝ) t)

/-- Exact decomposition `⟨φ_x(·, 1), u⟩ = A_ε + B_ε` (`arXiv:2209.02108`, line 1016). -/
theorem veryWeakBoundaryPairing_eq_add {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T) (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    (u : 𝓓(timeOpens T, ℝ)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    veryWeakBoundaryPairing hα0 hα2 hT g z₀ z₁ u =
      boundaryMainTerm hα0 hα2 hT g z₀ z₁ u ε + boundaryRemainder hα0 hα2 hT g z₀ z₁ u ε := by
  have hibp := integral_one_sub_mul_ibp hT hε0 hε1
    (F := fun t => (liftedWeakSol hα0 hα2 hT g z₀ z₁ t).val)
    (F' := veryWeakSol hα0 hα2 hT g z₀ z₁)
    (continuousOn_veryWeakSol hα0 hα2 hT g z₀ z₁)
    (fun t ht => by
      rw [liftedWeakSol_zero_time]
      exact liftedWeakSol_eq_integral hα0 hα2 hT g z₀ z₁ ht)
    u.contDiff u.tsupport_subset
  rw [veryWeakBoundaryPairing_def, boundaryMainTerm, boundaryRemainder, hibp]
  ring

/-- Quantitative `O(√ε)` bound on `B_ε` uniform over norm-bounded data `(g, z₀, z₁)`. -/
theorem abs_boundaryRemainder_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T) (u : 𝓓(timeOpens T, ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2),
        ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
          |boundaryRemainder hα0 hα2 hT g z₀ z₁ u ε| ≤
            K * (‖g‖ + ‖z₀‖ + ‖z₁‖) * Real.sqrt ε := by
  obtain ⟨K₀, hK₀, happrox⟩ := abs_doubleLifted_boundary_approx_le hα0 hα2 hT
  have hu'_smooth : ContDiff ℝ ∞ (deriv (u : ℝ → ℝ)) := contDiff_infty_deriv u.contDiff
  have hu'_supp : tsupport (deriv (u : ℝ → ℝ)) ⊆ timeIoo T :=
    tsupport_deriv_subset.trans u.tsupport_subset
  have hu''_cont : Continuous (deriv (deriv (u : ℝ → ℝ))) :=
    hu'_smooth.continuous_deriv (by simp)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hu''_cont.continuousOn
  set M := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨T * M * K₀, by positivity, fun g z₀ z₁ ε hε => ?_⟩
  have hε1 : ε < 1 := lt_trans hε.2 (by norm_num)
  have hcont_Φval : ContinuousOn (fun t => (liftedWeakSol hα0 hα2 hT g z₀ z₁ t).val)
      (Set.Icc 0 T) :=
    (WeightedH1.valL.continuous.comp_continuousOn
      (continuousOn_liftedWeakSol hα0 hα2 hT g z₀ z₁)).congr
      fun _ _ => (WeightedH1.valL_apply _).symm
  have hibp1 := integral_one_sub_mul_ibp hT hε.1 hε1
    (F := fun t => (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t).val)
    (F' := fun t => (liftedWeakSol hα0 hα2 hT g z₀ z₁ t).val)
    hcont_Φval
    (fun t ht => by
      have h0 : doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ 0 = doubleLiftedInit hα0 hα2 z₀ := by
        rw [doubleLiftedWeakSol_def, weakSol_zero_time]
      rw [h0]
      exact doubleLiftedWeakSol_eq_integral hα0 hα2 hT g z₀ z₁ ht)
    hu'_smooth hu'_supp
  have hibp2 := integral_liftedBoundaryDeriv_mul_deriv hα0 hα2 hT g z₀ z₁ u
  have hrep_eq : ∀ t, ∫ x in Set.Ioo (1 - ε) 1,
        (1 - x) * (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t).val x =
      ∫ x in Set.Ioo (1 - ε) 1,
        (1 - x) * (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t).rep x := fun t => by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo_left (by linarith [hε.2] : (0 : ℝ) ≤ 1 - ε))
      (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t).rep_ae_eq_val] with x hx
    rw [hx]
  have hcont_Ψ : ContinuousOn (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁) (Set.Icc 0 T) :=
    (continuousOn_weakSol hα0 hα2 hT (volterraL1L2L T hT (volterraL1L2L T hT g))
      (doubleLiftedInit hα0 hα2 z₀) (liftedInit hα0 hα2 z₁).val).congr
      fun t _ => doubleLiftedWeakSol_def hα0 hα2 hT g z₀ z₁ t
  have hcont_Ψval : ContinuousOn (fun t => (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t).val)
      (Set.Icc 0 T) :=
    (WeightedH1.valL.continuous.comp_continuousOn hcont_Ψ).congr
      fun _ _ => (WeightedH1.valL_apply _).symm
  have hint_A : IntegrableOn (fun t =>
      deriv (deriv (u : ℝ → ℝ)) t * ((3 / ε ^ 3) *
        ∫ x in Set.Ioo (1 - ε) 1,
          (1 - x) * (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t).rep x)) (timeIoo T) volume := by
    have heq : ∀ t, deriv (deriv (u : ℝ → ℝ)) t * ((3 / ε ^ 3) *
          ∫ x in Set.Ioo (1 - ε) 1,
            (1 - x) * (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t).rep x) =
        deriv (deriv (u : ℝ → ℝ)) t * ((3 / ε ^ 3) *
          ⟪(doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t).val, boundaryWeightL2 hε.1 hε1⟫_ℝ) :=
      fun t => by rw [inner_boundaryWeightL2 hε.1 hε1, hrep_eq t]
    simp_rw [heq]
    exact ((hu''_cont.continuousOn.mul
      (continuousOn_const.mul (hcont_Ψval.inner continuousOn_const))).integrableOn_compact
      isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hint_B : IntegrableOn (fun t =>
      deriv (deriv (u : ℝ → ℝ)) t * doubleLiftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ t)
      (timeIoo T) volume := by
    have hcont_bd : ContinuousOn (doubleLiftedBoundaryDeriv hα0 hα2 hT g z₀ z₁) (Set.Icc 0 T) :=
      ((boundaryDerivOfL2 α).continuous.comp_continuousOn
        ((continuousOn_volterraFun hT (volterraL1L2L T hT g)).sub
          (continuousOn_veryWeakSol hα0 hα2 hT g z₀ z₁))).congr
        fun t ht => doubleLiftedBoundaryDeriv_eq_ofL2 hα0 hα2 hT g z₀ z₁ ht
    exact ((hu''_cont.continuousOn.mul hcont_bd).integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hB_eq : boundaryRemainder hα0 hα2 hT g z₀ z₁ u ε =
      ∫ t in timeIoo T, deriv (deriv (u : ℝ → ℝ)) t *
        ((3 / ε ^ 3) * (∫ x in Set.Ioo (1 - ε) 1,
            (1 - x) * (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t).rep x) +
          doubleLiftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ t) := by
    rw [boundaryRemainder, hibp1, hibp2]
    have h1 : -(3 / ε ^ 3) * -∫ t in timeIoo T, deriv (deriv (u : ℝ → ℝ)) t *
          ∫ x in Set.Ioo (1 - ε) 1,
            (1 - x) * (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t).val x =
        ∫ t in timeIoo T, deriv (deriv (u : ℝ → ℝ)) t * ((3 / ε ^ 3) *
          ∫ x in Set.Ioo (1 - ε) 1,
            (1 - x) * (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t).rep x) := by
      rw [neg_mul_neg, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      rw [hrep_eq t]; ring
    have h2 : -(-∫ t in timeIoo T,
          doubleLiftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ t * deriv (deriv (u : ℝ → ℝ)) t) =
        ∫ t in timeIoo T,
          deriv (deriv (u : ℝ → ℝ)) t * doubleLiftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ t := by
      rw [neg_neg]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => mul_comm _ _
    rw [sub_eq_add_neg, h1, h2, ← integral_add hint_A hint_B]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring
  rw [hB_eq]
  have hint_sum : IntegrableOn (fun t => deriv (deriv (u : ℝ → ℝ)) t *
      ((3 / ε ^ 3) * (∫ x in Set.Ioo (1 - ε) 1,
          (1 - x) * (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t).rep x) +
        doubleLiftedBoundaryDeriv hα0 hα2 hT g z₀ z₁ t)) (timeIoo T) volume :=
    (hint_A.add hint_B).congr_fun (fun _ _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioo
  have hconst : T * M * K₀ * (‖g‖ + ‖z₀‖ + ‖z₁‖) * Real.sqrt ε =
      ∫ _t in timeIoo T, M * (K₀ * (‖g‖ + ‖z₀‖ + ‖z₁‖) * Real.sqrt ε) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hT.le]
    ring
  rw [hconst]
  refine abs_integral_le_integral_abs.trans (setIntegral_mono_on hint_sum.norm
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
    measurableSet_Ioo fun t ht => ?_)
  rw [abs_mul]
  exact mul_le_mul ((hM₀ t (Set.Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
    (happrox g z₀ z₁ ε hε t (Set.Ioo_subset_Icc_self ht))
    (abs_nonneg _) hM.le

/-- Vanishing of the boundary remainder `B_ε → 0` as `ε → 0⁺` for weakly convergent data
(`arXiv:2209.02108`, lines 1033-1058). -/
theorem tendsto_boundaryRemainder_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T)
    {hε : ℝ → L1L2Space T} {h : L1L2Space T}
    {φ₀ε : ℝ → L2Unit} {φ₀ : L2Unit}
    {φ₁ε : ℝ → WeightedHNeg1 α hα0 hα2} {φ₁ : WeightedHNeg1 α hα0 hα2}
    (hh : Tendsto (fun ε => toWeakSpace ℝ (L1L2Space T) (hε ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (toWeakSpace ℝ (L1L2Space T) h)))
    (hφ₀ : Tendsto (fun ε => toWeakSpace ℝ L2Unit (φ₀ε ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (toWeakSpace ℝ L2Unit φ₀)))
    (hφ₁ : Tendsto (fun ε => toWeakSpace ℝ (WeightedHNeg1 α hα0 hα2) (φ₁ε ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (toWeakSpace ℝ (WeightedHNeg1 α hα0 hα2) φ₁)))
    (u : 𝓓(timeOpens T, ℝ)) :
    Tendsto (fun ε => boundaryRemainder hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) u ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨K, hK, hbd⟩ := abs_boundaryRemainder_le hα0 hα2 hT u
  obtain ⟨M₁, _, hM₁⟩ := eventually_norm_le_of_tendsto_toWeakSpace hh
  obtain ⟨M₂, _, hM₂⟩ := eventually_norm_le_of_tendsto_toWeakSpace hφ₀
  obtain ⟨M₃, _, hM₃⟩ := eventually_norm_le_of_tendsto_toWeakSpace hφ₁
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Real.norm_eq_abs]
  have hsqrt0 : Tendsto (fun ε : ℝ => K * (M₁ + M₂ + M₃) * Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h0.const_mul (K * (M₁ + M₂ + M₃))
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hsqrt0
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), hM₁, hM₂, hM₃]
    with ε hεIoo h1 h2 h3
  refine (hbd (hε ε) (φ₀ε ε) (φ₁ε ε) ε hεIoo).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) hK.le) (Real.sqrt_nonneg ε)

/-! ### Section 3: Theorem 3.1 -/

private lemma abs_boundaryMainTerm_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T) (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    (u : 𝓓(timeOpens T, ℝ)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    |boundaryMainTerm hα0 hα2 hT g z₀ z₁ u ε| ≤
      Real.sqrt 3 *
        Real.sqrt ((1 / ε ^ 3) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1,
          (veryWeakSol hα0 hα2 hT g z₀ z₁ t x) ^ 2) *
        (eLpNorm (u : ℝ → ℝ) 2 volume).toReal := by
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo_vws T
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (1 - ε) 1)) :=
    isFiniteMeasure_Ioo_vws (1 - ε) 1
  set φ := veryWeakSol hα0 hα2 hT g z₀ z₁
  have hsub : Set.Ioo (1 - ε) 1 ⊆ unitIoo := Set.Ioo_subset_Ioo_left (by linarith)
  have h1ε_le : 1 - ε ≤ 1 := by linarith
  have hinner_pt : ∀ t, |∫ x in Set.Ioo (1 - ε) 1, (1 - x) * φ t x| ≤
      Real.sqrt (ε ^ 3 / 3) * Real.sqrt (∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2) := fun t => by
    have h1 : MemLp (fun x : ℝ => 1 - x) 2 (volume.restrict (Set.Ioo (1 - ε) 1)) := by
      refine MemLp.of_bound
        (((continuous_const.sub continuous_id).continuousOn.mono
          Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx.2)]
      linarith [hx.1]
    have h2 : MemLp (φ t : ℝ → ℝ) 2 (volume.restrict (Set.Ioo (1 - ε) 1)) :=
      (Lp.memLp (φ t)).mono_measure (Measure.restrict_mono hsub le_rfl)
    simpa [integral_one_sub_sq hε0.le] using abs_integral_mul_Ioo_le h1ε_le h1 h2
  have hφ_sq_int : IntegrableOn (fun t => ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2)
      (timeIoo T) volume :=
    (integrableOn_time_mulCont (a := 1 - ε) (by linarith) (continuousOn_const (c := (1 : ℝ)))
      (continuousOn_veryWeakSol hα0 hα2 hT g z₀ z₁)
      (continuousOn_veryWeakSol hα0 hα2 hT g z₀ z₁)).congr_fun
      (fun _ _ => setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring) measurableSet_Ioo
  have hφ_sqrt_mem : MemLp (fun t => Real.sqrt (∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2)) 2
      (volume.restrict (timeIoo T)) := by
    refine (memLp_two_iff_integrable_sq ?_).mpr ?_
    · exact Real.continuous_sqrt.comp_aestronglyMeasurable hφ_sq_int.aestronglyMeasurable
    · refine hφ_sq_int.congr_fun (fun t _ => ?_) measurableSet_Ioo
      exact (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
  have hu_mem : MemLp (fun t => |(u : ℝ → ℝ) t|) 2 (volume.restrict (timeIoo T)) := by
    have hc : Continuous (fun t => |(u : ℝ → ℝ) t|) := u.contDiff.continuous.abs
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    refine MemLp.of_bound
      ((hc.continuousOn.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hM t (Set.Ioo_subset_Icc_self ht)
  have hint_prod : IntegrableOn
      (fun t => u t * ∫ x in Set.Ioo (1 - ε) 1, (1 - x) * φ t x) (timeIoo T) volume := by
    have hcont : ContinuousOn (fun t => u t * ⟪φ t, boundaryWeightL2 hε0 hε1⟫_ℝ) (Set.Icc 0 T) :=
      u.contDiff.continuous.continuousOn.mul
        ((continuousOn_veryWeakSol hα0 hα2 hT g z₀ z₁).inner continuousOn_const)
    exact (hcont.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun t _ => by dsimp only; rw [inner_boundaryWeightL2 hε0 hε1]) measurableSet_Ioo
  have h1 : |∫ t in timeIoo T, u t * ∫ x in Set.Ioo (1 - ε) 1, (1 - x) * φ t x| ≤
      Real.sqrt (ε ^ 3 / 3) * ∫ t in timeIoo T,
        |(u : ℝ → ℝ) t| * Real.sqrt (∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2) := by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on hint_prod.norm
      ((hu_mem.integrable_mul hφ_sqrt_mem).const_mul _) measurableSet_Ioo fun t _ => ?_)
    rw [abs_mul]
    calc |(u : ℝ → ℝ) t| * |∫ x in Set.Ioo (1 - ε) 1, (1 - x) * φ t x|
        ≤ |(u : ℝ → ℝ) t| * (Real.sqrt (ε ^ 3 / 3) *
            Real.sqrt (∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hinner_pt t) (abs_nonneg _)
      _ = Real.sqrt (ε ^ 3 / 3) *
            (|(u : ℝ → ℝ) t| * Real.sqrt (∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2)) := by ring
  have h2 := abs_integral_mul_Ioo_le hT.le hu_mem hφ_sqrt_mem
  rw [abs_of_nonneg (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))] at h2
  have hu_eLp : Real.sqrt (∫ t in timeIoo T, |(u : ℝ → ℝ) t| ^ 2) =
      (eLpNorm (u : ℝ → ℝ) 2 volume).toReal := by
    have hnorm := TauCeti.enorm_testFunctionLp_eq_eLpNorm (mu := volume) (Omega := timeOpens T) 2 u
    have hreal : ‖TauCeti.testFunctionLp (mu := volume) (Omega := timeOpens T) 2 u‖ =
        (eLpNorm (u : ℝ → ℝ) 2 volume).toReal := by
      rw [← hnorm, toReal_eNorm]
    rw [← hreal]
    have hsq : ‖TauCeti.testFunctionLp (mu := volume) (Omega := timeOpens T) 2 u‖ ^ 2 =
        ∫ t in timeIoo T, |(u : ℝ → ℝ) t| ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := timeOpens T) 2 u]
        with t ht
      change ⟪TauCeti.testFunctionLp (mu := volume) 2 u t,
        TauCeti.testFunctionLp (mu := volume) 2 u t⟫_ℝ = |(u : ℝ → ℝ) t| ^ 2
      rw [RCLike.inner_apply, conj_trivial, ht, sq_abs, sq]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hφ_sq_eq : ∫ t in timeIoo T, (Real.sqrt (∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2)) ^ 2 =
      ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ =>
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  rw [hu_eLp, hφ_sq_eq] at h2
  rw [boundaryMainTerm, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 3 / ε ^ 3)]
  have hI0 : 0 ≤ ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2 :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have halg : (3 / ε ^ 3) * Real.sqrt (ε ^ 3 / 3) *
        Real.sqrt (∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2) =
      Real.sqrt 3 *
        Real.sqrt ((1 / ε ^ 3) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2) := by
    have hlhs0 : 0 ≤ (3 / ε ^ 3) * Real.sqrt (ε ^ 3 / 3) *
        Real.sqrt (∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2) := by positivity
    have hrhs0 : 0 ≤ Real.sqrt 3 *
        Real.sqrt ((1 / ε ^ 3) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2) := by
      positivity
    rw [← Real.sqrt_sq hlhs0, ← Real.sqrt_sq hrhs0]
    congr 1
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hI0,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    field_simp [hε0.ne']
  calc (3 / ε ^ 3) * |∫ t in timeIoo T, u t * ∫ x in Set.Ioo (1 - ε) 1, (1 - x) * φ t x|
      ≤ (3 / ε ^ 3) * (Real.sqrt (ε ^ 3 / 3) *
          ((eLpNorm (u : ℝ → ℝ) 2 volume).toReal *
            Real.sqrt (∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))) (by positivity)
    _ = ((3 / ε ^ 3) * Real.sqrt (ε ^ 3 / 3) *
          Real.sqrt (∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2)) *
          (eLpNorm (u : ℝ → ℝ) 2 volume).toReal := by ring
    _ = Real.sqrt 3 *
          Real.sqrt ((1 / ε ^ 3) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2) *
          (eLpNorm (u : ℝ → ℝ) 2 volume).toReal := by rw [halg]

/-- Theorem 3.1 (`\label{th3.1}`, `arXiv:2209.02108`, lines 487-497 and 879-1065):
if `(h_ε, φ⁰_ε, φ¹_ε)` converge weakly to `(h, φ⁰, φ¹)` in
`L^1(0, T; L^2(0, 1)) × L^2(0, 1) × H^{-1}_\alpha` as `ε → 0⁺`, and the corresponding very weak
solutions `φ_ε` satisfy the uniform boundary-layer bound
`(1 / ε^3) ∫_0^T ∫_{1-ε}^1 |φ_ε(t, x)|^2 dx dt ≤ C`, then the limit very weak solution `φ`
admits a unique `L^2(0, T)` boundary normal derivative `φ_x(·, 1) ∈ L^2(0, T)` satisfying
`(1 / 3) ‖φ_x(·, 1)‖_{L^2(0, T)}^2 ≤ liminf_{ε → 0⁺} (1 / ε^3) ∫_0^T ∫_{1-ε}^1 |φ_ε|^2 dx dt`. -/
theorem thm_3_1 {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    {hε : ℝ → L1L2Space T} {h : L1L2Space T}
    {φ₀ε : ℝ → L2Unit} {φ₀ : L2Unit}
    {φ₁ε : ℝ → WeightedHNeg1 α hα0 hα2} {φ₁ : WeightedHNeg1 α hα0 hα2}
    {φε : ℝ → ℝ → L2Unit} {φ : ℝ → L2Unit}
    (hh : Tendsto (fun ε => toWeakSpace ℝ (L1L2Space T) (hε ε)) (𝓝[>] 0)
      (𝓝 (toWeakSpace ℝ (L1L2Space T) h)))
    (hφ₀ : Tendsto (fun ε => toWeakSpace ℝ L2Unit (φ₀ε ε)) (𝓝[>] 0)
      (𝓝 (toWeakSpace ℝ L2Unit φ₀)))
    (hφ₁ : Tendsto (fun ε => toWeakSpace ℝ (WeightedHNeg1 α hα0 hα2) (φ₁ε ε)) (𝓝[>] 0)
      (𝓝 (toWeakSpace ℝ (WeightedHNeg1 α hα0 hα2) φ₁)))
    (hφε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsVeryWeakSolution hα0 hα2 (hε ε) (φ₀ε ε) (φ₁ε ε) (φε ε))
    (hφ : IsVeryWeakSolution hα0 hα2 h φ₀ φ₁ φ)
    {C : ℝ} (hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (1 / ε ^ 3) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, (φε ε t x) ^ 2 ≤ C) :
    (∀ F : L1L2Space T,
      Tendsto (fun ε => ∫ t in timeIoo T, ⟪φε ε t, F t⟫_ℝ) (𝓝[>] 0)
        (𝓝 (∫ t in timeIoo T, ⟪φ t, F t⟫_ℝ))) ∧
    ∃! w : L2Time T,
      HasL2BoundaryDeriv hα0 hα2 hT h φ₀ φ₁ w ∧
      (1 / 3 : ℝ) * ‖w‖ ^ 2 ≤
        Filter.liminf (fun ε : ℝ =>
          (1 / ε ^ 3) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, (φε ε t x) ^ 2) (𝓝[>] 0) := by
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo_vws T
  have hweakStar : ∀ F : L1L2Space T,
      Tendsto (fun ε => ∫ t in timeIoo T, ⟪φε ε t, F t⟫_ℝ) (𝓝[>] 0)
        (𝓝 (∫ t in timeIoo T, ⟪φ t, F t⟫_ℝ)) := fun F => by
    have hlim_eq : ∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT h φ₀ φ₁ t, F t⟫_ℝ =
        ∫ t in timeIoo T, ⟪φ t, F t⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [isVeryWeakSolution_unique_ae
        (veryWeakSol_isVeryWeakSolution hα0 hα2 hT h φ₀ φ₁) hφ] with t ht
      rw [ht]
    rw [← hlim_eq]
    refine (veryWeakSol_weakStar_tendsto hα0 hα2 hT hh hφ₀ hφ₁ F).congr' ?_
    filter_upwards [hφε] with ε hsol_ε
    refine integral_congr_ae ?_
    filter_upwards [isVeryWeakSolution_unique_ae
      (veryWeakSol_isVeryWeakSolution hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε)) hsol_ε] with t ht
    rw [ht]
  refine ⟨hweakStar, ?_⟩
  let J : ℝ → ℝ := fun ε =>
    (1 / ε ^ 3) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1, (φε ε t x) ^ 2
  set L : ℝ := Filter.liminf J (𝓝[>] (0 : ℝ))
  have hJ_nn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ J ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
  have hJ_cobdd : Filter.IsCoboundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) J :=
    Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨C, hbound⟩
  have hL0 : 0 ≤ L := Filter.le_liminf_of_le hJ_cobdd hJ_nn
  have hpair_bd : ∀ u : 𝓓(timeOpens T, ℝ),
      |veryWeakBoundaryPairing hα0 hα2 hT h φ₀ φ₁ u| ≤
        Real.sqrt (3 * L) * (eLpNorm (u : ℝ → ℝ) 2 volume).toReal := fun u => by
    set P := |veryWeakBoundaryPairing hα0 hα2 hT h φ₀ φ₁ u|
    set U := (eLpNorm (u : ℝ → ℝ) 2 volume).toReal
    have hU0 : 0 ≤ U := ENNReal.toReal_nonneg
    have h_step : ∀ r : ℝ, 0 < r → P ≤ Real.sqrt (3 * (L + r)) * U + 2 * r := fun r hr => by
      have hfreq : ∃ᶠ ε in 𝓝[>] (0 : ℝ), J ε < L + r :=
        Filter.frequently_lt_of_liminf_lt hJ_cobdd (by linarith)
      have hp_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          |veryWeakBoundaryPairing hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) u -
            veryWeakBoundaryPairing hα0 hα2 hT h φ₀ φ₁ u| < r :=
        (Metric.tendsto_nhds.mp (tendsto_veryWeakBoundaryPairing hα0 hα2 hT hh hφ₀ hφ₁ u)) r hr
      have hB_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          |boundaryRemainder hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) u ε| < r := by
        simpa [Real.dist_eq, sub_zero] using
          (Metric.tendsto_nhds.mp (tendsto_boundaryRemainder_zero hα0 hα2 hT hh hφ₀ hφ₁ u)) r hr
      have hEv : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ε ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
          IsVeryWeakSolution hα0 hα2 (hε ε) (φ₀ε ε) (φ₁ε ε) (φε ε) ∧
          |veryWeakBoundaryPairing hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) u -
            veryWeakBoundaryPairing hα0 hα2 hT h φ₀ φ₁ u| < r ∧
          |boundaryRemainder hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) u ε| < r := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), hφε, hp_ev, hB_ev]
          with ε h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      obtain ⟨ε, ⟨hεIoo, hsol_ε, hp_lt, hB_lt⟩, hJ_lt⟩ := (hEv.and_frequently hfreq).exists
      have hε1 : ε < 1 := lt_trans hεIoo.2 (by norm_num)
      have hae_ε := isVeryWeakSolution_unique_ae hsol_ε
        (veryWeakSol_isVeryWeakSolution hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε))
      have hJ_eq : (1 / ε ^ 3) * ∫ t in timeIoo T, ∫ x in Set.Ioo (1 - ε) 1,
            (veryWeakSol hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) t x) ^ 2 = J ε := by
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hae_ε] with t ht
        rw [ht]
      have hA_bd := abs_boundaryMainTerm_le hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) u hεIoo.1 hε1
      rw [hJ_eq] at hA_bd
      have hA_lt : |boundaryMainTerm hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) u ε| ≤
          Real.sqrt (3 * (L + r)) * U := by
        have hsq : Real.sqrt 3 * Real.sqrt (J ε) ≤ Real.sqrt (3 * (L + r)) := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
          exact Real.sqrt_le_sqrt (by linarith)
        exact hA_bd.trans (mul_le_mul_of_nonneg_right hsq hU0)
      have hdecomp := veryWeakBoundaryPairing_eq_add hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) u
        hεIoo.1 hε1
      have htri1 : P ≤ |veryWeakBoundaryPairing hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) u| +
          |veryWeakBoundaryPairing hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) u -
            veryWeakBoundaryPairing hα0 hα2 hT h φ₀ φ₁ u| := by
        calc P = |veryWeakBoundaryPairing hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) u -
                (veryWeakBoundaryPairing hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) u -
                  veryWeakBoundaryPairing hα0 hα2 hT h φ₀ φ₁ u)| := by
              dsimp only [P]; ring_nf
          _ ≤ _ := abs_sub _ _
      have htri2 : |veryWeakBoundaryPairing hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) u| ≤
          |boundaryMainTerm hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) u ε| +
          |boundaryRemainder hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) u ε| := by
        rw [hdecomp]; exact abs_add_le _ _
      linarith
    have hrhs_tendsto : Tendsto (fun r : ℝ => Real.sqrt (3 * (L + r)) * U + 2 * r)
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (3 * L) * U)) := by
      have hcont : Continuous (fun r : ℝ => Real.sqrt (3 * (L + r)) * U + 2 * r) :=
        ((Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.add continuous_id))).mul
          continuous_const).add (continuous_const.mul continuous_id)
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tendsto
      (by filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r); exact h_step r hr)
  have hΦ_loc := locallyIntegrableOn_l2Time (liftedBoundaryDeriv hα0 hα2 hT h φ₀ φ₁)
  obtain ⟨w, hw_norm, hw_deriv⟩ :=
    TauCeti.exists_norm_le_hasWeakLineDerivOn_of_abs_integral_lineDeriv_mul_le
      (mu := volume) (Omega := timeOpens T) hΦ_loc (1 : ℝ) (Real.sqrt_nonneg (3 * L)) fun u => by
        have hconv : ∫ t, lineDeriv ℝ (u : ℝ → ℝ) t 1 *
              liftedBoundaryDeriv hα0 hα2 hT h φ₀ φ₁ t =
            -veryWeakBoundaryPairing hα0 hα2 hT h φ₀ φ₁ u := by
          rw [veryWeakBoundaryPairing_def, neg_neg]
          have h1 := TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
            (μ := volume) (w := (liftedBoundaryDeriv hα0 hα2 hT h φ₀ φ₁ : ℝ → ℝ)) u 1
          simp only [smul_eq_mul] at h1
          rw [← h1]
          exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by
            rw [lineDeriv_one_eq_deriv u.contDiff t, mul_comm]
        rw [hconv, abs_neg]
        exact hpair_bd u
  have hw_has : HasL2BoundaryDeriv hα0 hα2 hT h φ₀ φ₁ w :=
    HasL2BoundaryDeriv.iff_hasWeakLineDerivOn.mpr hw_deriv
  have hw_sq : (1 / 3 : ℝ) * ‖w‖ ^ 2 ≤ L := by
    have hsq : ‖w‖ ^ 2 ≤ 3 * L := by
      have h := pow_le_pow_left₀ (norm_nonneg w) hw_norm 2
      rwa [Real.sq_sqrt (by positivity)] at h
    linarith
  exact ⟨w, ⟨hw_has, hw_sq⟩, fun w' hw' => hw'.1.unique hw_has⟩

/-! ### Section 4: Joint Non-Vacuity Witnesses (WDC and SDC) -/

private lemma joint_nonvacuity_of_alpha {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ (u₀ : WeightedH1 α) (u : ℝ → WeightedH1 α) (u_t : ℝ → L2Unit) (φ : ℝ → L2Unit),
      u₀ ≠ 0 ∧ u 0 ≠ 0 ∧ φ 0 ≠ 0 ∧
      IsWeakSolution hα0 hα2 (0 : L1L2Space 1) u₀ 0 u u_t ∧
      IsVeryWeakSolution hα0 hα2 (0 : L1L2Space 1) u₀.val 0 φ ∧
      (∃ C > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
        (1 / ε ^ 3) * ∫ t in timeIoo 1, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2 ≤ C) ∧
      (∃! w : L2Time 1,
        HasL2BoundaryDeriv hα0 hα2 zero_lt_one (0 : L1L2Space 1) u₀.val 0 w ∧
        (1 / 3 : ℝ) * ‖w‖ ^ 2 ≤
          Filter.liminf (fun ε : ℝ =>
            (1 / ε ^ 3) * ∫ t in timeIoo 1, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2) (𝓝[>] 0)) := by
  have hf : ContDiffOn ℝ 1 (fun x : ℝ => x * (1 - x)) (Set.Icc 0 1) :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
  let u₀ : WeightedH1 α := WeightedH1.ofContDiff hα0 hf (by norm_num) (by norm_num)
  have hu₀_ne : u₀ ≠ 0 := by
    intro h
    have hval := congr_arg (fun w : WeightedH1 α => w.rep (1 / 2)) h
    have hu : u₀.rep (1 / 2) = 1 / 4 := by
      rw [WeightedH1.rep_ofContDiff hα0 hf (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    have h0 : (0 : WeightedH1 α).rep (1 / 2) = 0 := by
      have hw0_eq : (0 : WeightedH1 α).wDeriv = 0 := by
        rw [← WeightedH1.wDerivL_apply, map_zero]
      have hw0 : ((0 : WeightedH1 α).wDeriv : ℝ → ℝ) =ᵐ[volume.restrict unitIoo] 0 := by
        rw [hw0_eq]; exact Lp.coeFn_zero ℝ 2 (volume.restrict unitIoo)
      rw [WeightedH1.rep_eq_neg_integral _ (by norm_num) (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have hae : ∀ᵐ s ∂volume.restrict (Set.Ioo (1 / 2 : ℝ) 1),
          s ^ (-(α / 2)) * (0 : WeightedH1 α).wDeriv s = 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Set.Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 2)) hw0] with s hs
        have hs0 : (0 : WeightedH1 α).wDeriv s = 0 := hs
        rw [hs0, mul_zero]
      rw [integral_congr_ae hae, integral_zero, neg_zero]
    linarith
  let u := weakSol hα0 hα2 (0 : L1L2Space 1) u₀ 0
  let u_t := weakSolDeriv hα0 hα2 (0 : L1L2Space 1) u₀ 0
  let φ := veryWeakSol hα0 hα2 zero_lt_one (0 : L1L2Space 1) u₀.val 0
  have hu_sol : IsWeakSolution hα0 hα2 (0 : L1L2Space 1) u₀ 0 u u_t :=
    weakSol_isWeakSolution hα0 hα2 zero_lt_one 0 u₀ 0
  have hφ_sol : IsVeryWeakSolution hα0 hα2 (0 : L1L2Space 1) u₀.val 0 φ :=
    veryWeakSol_isVeryWeakSolution hα0 hα2 zero_lt_one 0 u₀.val 0
  have hφ_eq_u : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t = (u t).val := fun t ht => by
    have hl := doubleLiftedWeakSolDeriv_eq hα0 hα2 zero_lt_one (0 : L1L2Space 1) 0
      (-negEllipticDual hα0 hα2 u₀) ht
    have hvol0 : volterraL1L2L 1 zero_lt_one 0 = 0 := map_zero _
    have hdl0 : doubleLiftedInit hα0 hα2 0 = 0 := by
      rw [doubleLiftedInit_def, map_zero, neg_zero]
    have hli : liftedInit hα0 hα2 (-negEllipticDual hα0 hα2 u₀) = u₀ := by
      have hsm := liftedInit_smul (-1 : ℝ) (negEllipticDual hα0 hα2 u₀)
      simp only [neg_one_smul] at hsm
      rw [hsm, liftedInit_def, rieszRep_negEllipticDual, neg_neg]
    rw [hvol0, hvol0, hdl0, hli, liftedWeakSol_def, hvol0, hli] at hl
    simpa only [φ, u, veryWeakSol_def, hvol0, liftedInit_zero] using hl
  have hu0_ne : u 0 ≠ 0 := by
    rwa [show u 0 = u₀ from weakSol_zero_time hα0 hα2 0 u₀ 0]
  have hφ0_ne : φ 0 ≠ 0 := by
    dsimp only [φ]
    rw [veryWeakSol_zero_time]
    intro h
    exact hu₀_ne (weightedH1_val_injective (h.trans WeightedH1.val_zero.symm))
  obtain ⟨C₀, hC₀, h21⟩ := thm_2_1 hα0 hα2 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one
  have hbd : ∃ C > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
      (1 / ε ^ 3) * ∫ t in timeIoo 1, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2 ≤ C := by
    refine ⟨C₀ * (‖(0 : L1L2Space 1)‖ ^ 2 + ‖u₀‖ ^ 2 + ‖(0 : L2Unit)‖ ^ 2) + 1, by positivity,
      fun ε hε => ?_⟩
    have heq : ∫ t in timeIoo 1, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2 =
        ∫ t in timeIoo 1, ∫ x in Set.Ioo (1 - ε) 1, ((u t).val x) ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht => by
        rw [hφ_eq_u t (Set.Ioo_subset_Icc_self ht)]
    rw [heq]
    linarith [h21 0 u₀ 0 u u_t hu_sol ε hε]
  obtain ⟨C, hC_pos, hC_bd⟩ := hbd
  have h31 := (thm_3_1 hα0 hα2 zero_lt_one
    (hε := fun _ => 0) (h := 0) (φ₀ε := fun _ => u₀.val) (φ₀ := u₀.val)
    (φ₁ε := fun _ => 0) (φ₁ := 0) (φε := fun _ => φ) (φ := φ)
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun _ => hφ_sol) hφ_sol
    (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      exact hC_bd ε ⟨hε.1, hε.2.le⟩)).2
  exact ⟨u₀, u, u_t, φ, hu₀_ne, hu0_ne, hφ0_ne, hu_sol, hφ_sol, ⟨C, hC_pos, hC_bd⟩, h31⟩

/-- Joint non-vacuity witness in the weakly degenerate case (`α = 1/2`, `T = 1`, `ε₀ = 1/2`),
inhabiting `IsWeakSolution`, `IsVeryWeakSolution`, Theorem 2.1, and Theorem 3.1 simultaneously
with a non-zero solution. -/
theorem joint_nonvacuity_wdc :
    ∃ (u₀ : WeightedH1 (1 / 2)) (u : ℝ → WeightedH1 (1 / 2)) (u_t : ℝ → L2Unit) (φ : ℝ → L2Unit),
      u₀ ≠ 0 ∧ u 0 ≠ 0 ∧ φ 0 ≠ 0 ∧
      IsWeakSolution (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2)
        (0 : L1L2Space 1) u₀ 0 u u_t ∧
      IsVeryWeakSolution (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2)
        (0 : L1L2Space 1) u₀.val 0 φ ∧
      (∃ C > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
        (1 / ε ^ 3) * ∫ t in timeIoo 1, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2 ≤ C) ∧
      (∃! w : L2Time 1,
        HasL2BoundaryDeriv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2)
          zero_lt_one (0 : L1L2Space 1) u₀.val 0 w ∧
        (1 / 3 : ℝ) * ‖w‖ ^ 2 ≤
          Filter.liminf (fun ε : ℝ =>
            (1 / ε ^ 3) * ∫ t in timeIoo 1, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2) (𝓝[>] 0)) :=
  joint_nonvacuity_of_alpha (by norm_num) (by norm_num)

/-- Joint non-vacuity witness in the strongly degenerate case (`α = 1`, `T = 1`, `ε₀ = 1/2`),
inhabiting `IsWeakSolution`, `IsVeryWeakSolution`, Theorem 2.1, and Theorem 3.1 simultaneously
with a non-zero solution. -/
theorem joint_nonvacuity_sdc :
    ∃ (u₀ : WeightedH1 1) (u : ℝ → WeightedH1 1) (u_t : ℝ → L2Unit) (φ : ℝ → L2Unit),
      u₀ ≠ 0 ∧ u 0 ≠ 0 ∧ φ 0 ≠ 0 ∧
      IsWeakSolution (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
        (0 : L1L2Space 1) u₀ 0 u u_t ∧
      IsVeryWeakSolution (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
        (0 : L1L2Space 1) u₀.val 0 φ ∧
      (∃ C > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
        (1 / ε ^ 3) * ∫ t in timeIoo 1, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2 ≤ C) ∧
      (∃! w : L2Time 1,
        HasL2BoundaryDeriv (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
          zero_lt_one (0 : L1L2Space 1) u₀.val 0 w ∧
        (1 / 3 : ℝ) * ‖w‖ ^ 2 ≤
          Filter.liminf (fun ε : ℝ =>
            (1 / ε ^ 3) * ∫ t in timeIoo 1, ∫ x in Set.Ioo (1 - ε) 1, (φ t x) ^ 2) (𝓝[>] 0)) :=
  joint_nonvacuity_of_alpha (by norm_num) (by norm_num)

end Papers.arxiv_2209_02108
