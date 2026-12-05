module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Bahman Gharesifard,
   Andrea Bertozzi, Stanley Osher, "Neural ODE Control for Trajectory Approximation of
   Continuity Equation", arXiv:2205.09241 (v1), https://arxiv.org/abs/2205.09241. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09241.Defs

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Carathéodory ODE Flows and Continuity Equation Well-Posedness

This module establishes Carathéodory ODE flow properties and continuity-equation pushforward
existence and uniqueness for Elamvazhuthi, Gharesifard, Bertozzi, and Osher (`arXiv:2205.09241v1`),
proved under standard Lean axioms:

## Main declarations

* `Papers.«arxiv-2205.09241».caratheodoryFlow`, `Papers.«arxiv-2205.09241».caratheodoryFlow_zero`,
  `Papers.«arxiv-2205.09241».caratheodoryFlow_eq_add_intervalIntegral`,
  `Papers.«arxiv-2205.09241».ae_hasDerivAt_caratheodoryFlow`,
  `Papers.«arxiv-2205.09241».norm_caratheodoryFlow_sub_le`,
  `Papers.«arxiv-2205.09241».norm_caratheodoryFlow_sub_flow_le`,
  `Papers.«arxiv-2205.09241».caratheodoryTwoTimeFlow`: forward and two-time Carathéodory ODE
  flows with displacement, spatial Lipschitz, cocycle, and joint Lipschitz bounds.
* `Papers.«arxiv-2205.09241».caratheodoryMeasureCurve`,
  `Papers.«arxiv-2205.09241».isWeakContinuitySolution_caratheodoryMeasureCurve`,
  `Papers.«arxiv-2205.09241».eq_caratheodoryMeasureCurve_of_isWeakContinuitySolution`: existence
  and uniqueness of weak solutions in $\mathcal{P}_2(\mathbb{R}^d)$ for uniformly spatially
  Lipschitz, uniformly bounded Carathéodory vector fields.

## Source correspondence

* Section 4 (`\label{sec:ana}`): Carathéodory flow representation and uniqueness of weak
  solutions to `\eqref{eq:cteq}` (Ambrosio–Gigli–Savaré Lemma 8.1.6 / Filippov Ch. 1 Thm. 1).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction CompactlySupported Convolution
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_09241

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev VF (d : ℕ) := ℝ → Vec d → Vec d
private abbrev W2 (d : ℕ) := TauCeti.WassersteinSpace 2 (Vec d)
private abbrev Prob (d : ℕ) := ProbabilityMeasure (Vec d)
private abbrev Meas (d : ℕ) := Measure (Vec d)
private noncomputable abbrev lsmulR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
local instance instIsNegInvariantProdRealVec {d : ℕ} :
    ((volume : Measure ℝ).prod
      (Measure.addHaar : Measure (EuclideanSpace ℝ (Fin d)))).IsNegInvariant where
  neg_eq_self := by
    change ((volume : Measure ℝ).prod
        (Measure.addHaar : Measure (EuclideanSpace ℝ (Fin d)))).map
        (Prod.map Neg.neg Neg.neg) = _
    rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg]
    exact congrArg₂ Measure.prod (Measure.map_neg_eq_self volume)
      (Measure.map_neg_eq_self Measure.addHaar)

/-! ### Section 1: Carathéodory ODE flows -/

section CaratheodoryFlow

private noncomputable def lipConst {d : ℕ} {V : VF d} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) : ℝ≥0 := Classical.choose hV.2

private lemma lipConst_spec {d : ℕ} {V : VF d} {T : ℝ} (hV : IsCaratheodoryUniformLip V T) :
    ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith (lipConst hV) (V t) := Classical.choose_spec hV.2

private noncomputable def boundConst {d : ℕ} {V : VF d} {T : ℝ}
    (hC : IsUniformlyBoundedOn V T) : ℝ := Classical.choose hC

private lemma boundConst_nonneg {d : ℕ} {V : VF d} {T : ℝ}
    (hC : IsUniformlyBoundedOn V T) : 0 ≤ boundConst hC := (Classical.choose_spec hC).1

private lemma boundConst_spec {d : ℕ} {V : VF d} {T : ℝ} (hC : IsUniformlyBoundedOn V T) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Vec d, ‖V t x‖ ≤ boundConst hC := (Classical.choose_spec hC).2

/-- Clamping `t` into `[a, b]` when `a ≤ b`. -/
theorem clamp_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : max a (min b t) ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clamp_eq {a b t : ℝ} (ht : t ∈ Icc a b) : max a (min b t) = t := by
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Symmetric interval `uIcc c d` lies in `[a, b]` whenever `c, d ∈ [a, b]`. -/
private theorem uIcc_sub {a b c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    uIcc c d ⊆ Icc a b := Icc_subset_Icc (le_min hc.1 hd.1) (max_le hc.2 hd.2)

private lemma carLip {d : ℕ} {V : VF d} {T a b : ℝ} (hV : IsCaratheodoryUniformLip V T)
    (hC : IsUniformlyBoundedOn V T) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) {L : ℝ≥0}
    (hL : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (V t)) :
    ODE.IsCaratheodoryLipschitzOn V a b (fun _ ↦ (L : ℝ)) :=
  ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ L.coe_nonneg, fun x ↦ (hV.1 x).aestronglyMeasurable,
    (integrableOn_const (C := boundConst hC) (hs := measure_Icc_lt_top.ne)).mono'
      (hV.1 0).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Icc).2
        (Eventually.of_forall fun t ht ↦ boundConst_spec hC t (Icc_subset_Icc ha hb ht) 0)),
    (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht x y ↦ by
      simpa [dist_eq_norm] using (hL t (Icc_subset_Icc ha hb ht)).dist_le_mul x y)⟩

private abbrev subLip {d : ℕ} {V : VF d} {T a b : ℝ} (hV : IsCaratheodoryUniformLip V T)
    (hC : IsUniformlyBoundedOn V T) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :=
  carLip hV hC ha hab hb (lipConst_spec hV)

/-- Interval integrability of `τ ↦ V τ (y τ)` along a continuous curve `y` on `[0, T]`. -/
theorem intervalIntegrable_vecField_comp {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T a b : ℝ} (hT : 0 ≤ T)
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {y : ℝ → EuclideanSpace ℝ (Fin d)}
    (hy : ContinuousOn y (Icc (0 : ℝ) T)) (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun τ ↦ V τ (y τ)) volume a b :=
  ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    ((subLip hV hC le_rfl hT le_rfl).integrableOn_comp hy)).mono_set
    ((uIcc_sub ha hb).trans_eq (uIcc_of_le hT).symm)

private abbrev intVComp := @intervalIntegrable_vecField_comp

/-- Interval integrability of a globally bounded measurable function `g : ℝ → E`. -/
theorem intervalIntegrable_of_measurable_bdd {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : ℝ → E} {a b C : ℝ} (hg : Measurable g) (hb : ∀ t, ‖g t‖ ≤ C) :
    IntervalIntegrable g volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hg.aestronglyMeasurable (Eventually.of_forall hb)

private abbrev intMeasBdd := @intervalIntegrable_of_measurable_bdd

/-- Norm bound `‖∫ τ in a..b, f τ‖ ≤ C * (b - a)` for `a ≤ b` and `‖f τ‖ ≤ C` on `uIoc a b`. -/
theorem norm_intervalIntegral_le_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b C : ℝ} (hab : a ≤ b) (hb : ∀ τ ∈ uIoc a b, ‖f τ‖ ≤ C) :
    ‖∫ τ in a..b, f τ‖ ≤ C * (b - a) := by
  simpa [abs_of_nonneg (sub_nonneg.2 hab), mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const hb

private abbrev normIntBdd := @norm_intervalIntegral_le_of_le

/-- Forward Carathéodory ODE flow `X t x` solving `X 0 x = x` and
`X t x = x + ∫ s in 0..t, V s (X s x)` on `[0, T]`. -/
noncomputable def caratheodoryFlow {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (subLip hV hC le_rfl hT le_rfl).forwardSol x (max 0 (min T t))

private lemma flow_eq_fs {d : ℕ} {V : VF d} {T : ℝ} (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T)
    (hC : IsUniformlyBoundedOn V T) (x : Vec d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    caratheodoryFlow hT hV hC t x = (subLip hV hC le_rfl hT le_rfl).forwardSol x t := by
  simp only [caratheodoryFlow, clamp_eq ht]

/-- Initial condition `X 0 x = x` of the Carathéodory flow. -/
@[simp, grind =]
theorem caratheodoryFlow_zero {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (x : EuclideanSpace ℝ (Fin d)) : caratheodoryFlow hT hV hC 0 x = x := by
  rw [flow_eq_fs hT hV hC x (left_mem_Icc.2 hT)]
  exact (subLip hV hC le_rfl hT le_rfl).forwardSol_initial x

/-- Continuity of `t ↦ caratheodoryFlow hT hV hC t x` on `[0, T]`. -/
theorem continuousOn_caratheodoryFlow_apply {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t ↦ caratheodoryFlow hT hV hC t x) (Icc (0 : ℝ) T) :=
  ((subLip hV hC le_rfl hT le_rfl).continuousOn_forwardSol x).congr
    fun _ ht ↦ flow_eq_fs hT hV hC x ht

/-- Absolute continuity of `t ↦ caratheodoryFlow hT hV hC t x` on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_caratheodoryFlow {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (x : EuclideanSpace ℝ (Fin d)) :
    AbsolutelyContinuousOnInterval (fun t ↦ caratheodoryFlow hT hV hC t x) 0 T :=
  ((subLip hV hC le_rfl hT le_rfl).absolutelyContinuousOnInterval_forwardSol x).congr
    fun _ ht ↦ (flow_eq_fs hT hV hC x ((uIcc_of_le hT) ▸ ht)).symm

/-- Integral equation `X t x = x + ∫ s in 0..t, V s (X s x)` for `t ∈ [0, T]`. -/
theorem caratheodoryFlow_eq_add_intervalIntegral {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    caratheodoryFlow hT hV hC t x = x + ∫ s in (0 : ℝ)..t, V s (caratheodoryFlow hT hV hC s x) := by
  rw [flow_eq_fs hT hV hC x ht, (subLip hV hC le_rfl hT le_rfl).forwardSol_eq_add_intervalIntegral x
    t ht]
  exact congrArg (x + ·) (intervalIntegral.integral_congr fun s hs ↦ congrArg (V s)
    (flow_eq_fs hT hV hC x (uIcc_sub (left_mem_Icc.mpr hT) ht hs)).symm)

/-- Almost-everywhere differential equation `X'(t, x) = V t (X t x)` on `[0, T]`. -/
theorem ae_hasDerivAt_caratheodoryFlow {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt (fun s ↦ caratheodoryFlow hT hV hC s x)
        (V t (caratheodoryFlow hT hV hC t x)) t := by
  rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards [(ae_restrict_iff' measurableSet_Icc).1
    ((subLip hV hC le_rfl hT le_rfl).ae_hasDerivAt_forwardSol x), compl_mem_ae_iff.2
    (measure_singleton (0 : ℝ)), compl_mem_ae_iff.2 (measure_singleton T)] with t hd ht0 htT ht
  rw [flow_eq_fs hT hV hC x ht]
  exact (hd ht).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (Ioo_mem_nhds (ht.1.lt_of_ne' ht0) (ht.2.lt_of_ne htT)) fun s hs ↦
      flow_eq_fs hT hV hC x (Ioo_subset_Icc_self hs))

/-- Displacement bound `‖X t x - x‖ ≤ C * t` for `t ∈ [0, T]`. -/
theorem norm_caratheodoryFlow_sub_le {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {C : ℝ} (hCb : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, ‖V t z‖ ≤ C)
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖caratheodoryFlow hT hV hC t x - x‖ ≤ C * t := by
  rw [caratheodoryFlow_eq_add_intervalIntegral hT hV hC x ht, add_sub_cancel_left]
  simpa using normIntBdd ht.1 fun s hs ↦ by
    rw [uIoc_of_le ht.1] at hs; exact hCb s ⟨hs.1.le, hs.2.trans ht.2⟩ _

/-- Two-time displacement bound `‖X t x - X s x‖ ≤ C * |t - s|` for `s, t ∈ [0, T]`. -/
theorem norm_caratheodoryFlow_sub_caratheodoryFlow_le {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {C : ℝ} (hCb : ∀ r ∈ Icc (0 : ℝ) T, ∀ z, ‖V r z‖ ≤ C)
    (x : EuclideanSpace ℝ (Fin d)) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    ‖caratheodoryFlow hT hV hC t x - caratheodoryFlow hT hV hC s x‖ ≤ C * |t - s| := by
  have hc := continuousOn_caratheodoryFlow_apply hT hV hC x
  rw [caratheodoryFlow_eq_add_intervalIntegral hT hV hC x ht,
    caratheodoryFlow_eq_add_intervalIntegral hT hV hC x hs, ←
    intervalIntegral.integral_add_adjacent_intervals (intVComp hT hV hC hc (left_mem_Icc.mpr hT) hs)
    (intVComp hT hV hC hc hs ht), add_sub_add_left_eq_sub, add_sub_cancel_left]
  simpa [mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦
    hCb r (uIcc_sub hs ht (uIoc_subset_uIcc hr)) _

/-- Spatial Lipschitz bound `‖X t x - X t y‖ ≤ exp(L * t) * ‖x - y‖` for `t ∈ [0, T]`. -/
theorem norm_caratheodoryFlow_sub_flow_le {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {L : ℝ≥0} (hL : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (V t))
    (x y : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖caratheodoryFlow hT hV hC t x - caratheodoryFlow hT hV hC t y‖ ≤
      Real.exp ((L : ℝ) * t) * ‖x - y‖ := by
  have hfL := carLip hV hC le_rfl hT le_rfl hL
  have hb := ODE.norm_sub_le_of_eq_add_intervalIntegral hfL
    (continuousOn_caratheodoryFlow_apply hT hV hC x)
    (continuousOn_caratheodoryFlow_apply hT hV hC y)
    (hfL.integrableOn_comp (continuousOn_caratheodoryFlow_apply hT hV hC y))
    (fun s hs ↦ by
      rw [caratheodoryFlow_zero]
      exact caratheodoryFlow_eq_add_intervalIntegral hT hV hC x hs)
    (fun s hs ↦ by
      rw [caratheodoryFlow_zero]
      exact caratheodoryFlow_eq_add_intervalIntegral hT hV hC y hs)
    t ht
  simp only [caratheodoryFlow_zero, sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hb
  simpa [mul_comm] using hb

/-- Global spatial Lipschitz bound for `caratheodoryFlow hT hV hC t` valid for all `t : ℝ`. -/
theorem lipschitzWith_caratheodoryFlow {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {L : ℝ≥0} (hL : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (V t)) (t : ℝ) :
    LipschitzWith (Real.exp ((L : ℝ) * T)).toNNReal (caratheodoryFlow hT hV hC t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_nonneg _)]
  have hcl := clamp_mem hT t
  have hIcc (z) : caratheodoryFlow hT hV hC t z = caratheodoryFlow hT hV hC (max 0 (min T t)) z :=
    by simp only [caratheodoryFlow, clamp_eq hcl]
  rw [hIcc x, hIcc y]
  exact (norm_caratheodoryFlow_sub_flow_le hT hV hC hL x y hcl).trans (by gcongr; exact hcl.2)

/-- Joint continuity of `(t, x) ↦ caratheodoryFlow hT hV hC t x` on `ℝ × ℝ^d`. -/
theorem continuous_uncurry_caratheodoryFlow {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T) :
    Continuous (uncurry (caratheodoryFlow hT hV hC)) := by
  refine continuous_iff_continuousAt.2 fun ⟨t₀, x₀⟩ ↦ ?_
  have hcont_t : Continuous fun t ↦ caratheodoryFlow hT hV hC t x₀ := by
    have hfun : (fun t ↦ caratheodoryFlow hT hV hC t x₀) =
        (Icc (0 : ℝ) T).domRestrict (fun s ↦ caratheodoryFlow hT hV hC s x₀) ∘
          fun t ↦ ⟨max 0 (min T t), clamp_mem hT t⟩ := by
      ext t
      simp [caratheodoryFlow, clamp_eq (clamp_mem hT t)]
    rw [hfun]
    exact (continuousOn_iff_continuous_domRestrict.1
      (continuousOn_caratheodoryFlow_apply hT hV hC x₀)).comp
      ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)
  refine tendsto_const_nhds.congr_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_) (by
    simpa using (tendsto_const_nhds (x := Real.exp (lipConst hV * T)).mul
      ((continuous_snd.sub (continuous_const (y := x₀))).norm.tendsto (t₀, x₀))).add
      (((hcont_t.comp continuous_fst).sub
        (continuous_const (y := caratheodoryFlow hT hV hC t₀ x₀))).norm.tendsto (t₀, x₀))))
  dsimp only [uncurry]; rw [dist_comm, dist_eq_norm]
  have h1 := (lipschitzWith_caratheodoryFlow hT hV hC (lipConst_spec hV) p.1).dist_le_mul p.2 x₀
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_nonneg _)] at h1
  linarith [norm_sub_le_norm_sub_add_norm_sub (caratheodoryFlow hT hV hC p.1 p.2)
    (caratheodoryFlow hT hV hC p.1 x₀) (caratheodoryFlow hT hV hC t₀ x₀)]

/-- Two-time Carathéodory flow `Φ s t x` solving `Φ s s x = x` and
`Φ s t x = x + ∫ τ in s..t, V τ (Φ s τ x)` for `0 ≤ s ≤ t ≤ T`. -/
noncomputable def caratheodoryTwoTimeFlow {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (s t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if hs : s ∈ Icc (0 : ℝ) T then (subLip hV hC hs.1 hs.2 le_rfl).forwardSol x (max s (min T t))
  else x

private lemma twoFlow_eq_fs {d : ℕ} {V : VF d} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc s T) (x : Vec d) :
    caratheodoryTwoTimeFlow hV hC s t x = (subLip hV hC hs.1 hs.2 le_rfl).forwardSol x t := by
  dsimp only [caratheodoryTwoTimeFlow]; rw [dite_eq_left hs, clamp_eq ht]

theorem cont_twoFlow_snd {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous fun σ ↦ caratheodoryTwoTimeFlow hV hC s σ x := by
  have hfs := subLip hV hC hs.1 hs.2 le_rfl
  rw [show (fun σ ↦ caratheodoryTwoTimeFlow hV hC s σ x) = (Icc s T).domRestrict (hfs.forwardSol
    x) ∘ fun σ ↦ ⟨max s (min T σ), clamp_mem hs.2 σ⟩ from by ext σ; simp [caratheodoryTwoTimeFlow,
    hs]]
  exact (continuousOn_iff_continuous_domRestrict.1 (hfs.continuousOn_forwardSol x)).comp
    ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)

/-- Initial condition `Φ s s x = x` of the two-time Carathéodory flow. -/
@[simp, grind =]
theorem caratheodoryTwoTimeFlow_self {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : caratheodoryTwoTimeFlow hV hC s s x = x := by
  by_cases hs : s ∈ Icc (0 : ℝ) T
  · rw [twoFlow_eq_fs hV hC hs (left_mem_Icc.2 hs.2) x]
    exact (subLip hV hC hs.1 hs.2 le_rfl).forwardSol_initial x
  · dsimp only [caratheodoryTwoTimeFlow]; exact dite_eq_right hs

/-- Integral identity `Φ s t x = x + ∫ τ in s..t, V τ (Φ s τ x)` for `0 ≤ s ≤ t ≤ T`. -/
theorem caratheodoryTwoTimeFlow_eq_add_intervalIntegral {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    caratheodoryTwoTimeFlow hV hC s t x =
      x + ∫ τ in s..t, V τ (caratheodoryTwoTimeFlow hV hC s τ x) := by
  have hs : s ∈ Icc (0 : ℝ) T := ⟨hs0, hst.trans htT⟩
  rw [twoFlow_eq_fs hV hC hs ⟨hst, htT⟩ x, (subLip hV hC hs.1 hs.2
    le_rfl).forwardSol_eq_add_intervalIntegral x t ⟨hst, htT⟩]
  exact congrArg (x + ·) (intervalIntegral.integral_congr fun τ hτ ↦ congrArg (V τ)
    (twoFlow_eq_fs hV hC hs (uIcc_sub (left_mem_Icc.mpr hs.2) ⟨hst, htT⟩ hτ) x).symm)

/-- Agreement `Φ 0 t x = X t x` for all `t : ℝ`. -/
theorem caratheodoryTwoTimeFlow_zero {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    caratheodoryTwoTimeFlow hV hC 0 t x = caratheodoryFlow hT hV hC t x := by
  dsimp only [caratheodoryTwoTimeFlow, caratheodoryFlow]; rw [dite_eq_left ⟨le_rfl, hT⟩]

/-- Cocycle identity `Φ r t (Φ s r x) = Φ s t x` for `0 ≤ s ≤ r ≤ t ≤ T`. -/
theorem caratheodoryTwoTimeFlow_cocycle {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {s r t : ℝ} (hs0 : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (htT : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    caratheodoryTwoTimeFlow hV hC r t (caratheodoryTwoTimeFlow hV hC s r x) =
      caratheodoryTwoTimeFlow hV hC s t x := by
  have hs : s ∈ Icc (0 : ℝ) T := ⟨hs0, hsr.trans (hrt.trans htT)⟩
  have hr : r ∈ Icc (0 : ℝ) T := ⟨hs0.trans hsr, hrt.trans htT⟩
  have hfs := subLip hV hC hs.1 hs.2 le_rfl
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
    (hfs.integrableOn_comp (hfs.continuousOn_forwardSol x))
  have hcongr {a b : ℝ} (ha : a ∈ Icc s T) (hb : b ∈ Icc s T) :
      (∫ u in a..b, V u (hfs.forwardSol x u)) =
        ∫ u in a..b, V u (caratheodoryTwoTimeFlow hV hC s u x) :=
    intervalIntegral.integral_congr fun u hu ↦ congrArg (V u)
      (twoFlow_eq_fs hV hC hs (uIcc_sub ha hb hu) x).symm
  rw [twoFlow_eq_fs hV hC hr ⟨hrt, htT⟩]
  refine ((subLip hV hC hr.1 hr.2 le_rfl).eqOn_forwardSol_of_eq_add_intervalIntegral
    (((hfs.continuousOn_forwardSol x).mono (Icc_subset_Icc_left hsr)).congr
      fun τ hτ ↦ twoFlow_eq_fs hV hC hs ⟨hsr.trans hτ.1, hτ.2⟩ x)
    (fun τ hτ ↦ ?_) ⟨hrt, htT⟩).symm
  rw [caratheodoryTwoTimeFlow_eq_add_intervalIntegral hV hC hs0 (hsr.trans hτ.1) hτ.2 x,
    caratheodoryTwoTimeFlow_eq_add_intervalIntegral hV hC hs0 hsr hr.2 x, add_assoc]
  congr 1; rw [← hcongr (left_mem_Icc.2 hs.2) ⟨hsr, hr.2⟩, ← hcongr ⟨hsr, hr.2⟩ ⟨hsr.trans hτ.1,
    hτ.2⟩, ← hcongr (left_mem_Icc.2 hs.2) ⟨hsr.trans hτ.1, hτ.2⟩]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set ((uIcc_sub (left_mem_Icc.2 hs.2) ⟨hsr, hr.2⟩).trans_eq (uIcc_of_le hs.2).symm))
    (hint.mono_set ((uIcc_sub ⟨hsr, hr.2⟩ ⟨hsr.trans hτ.1, hτ.2⟩).trans_eq
      (uIcc_of_le hs.2).symm))).symm

/-- Displacement bound `‖Φ s t x - x‖ ≤ C * (t - s)` for `0 ≤ s ≤ t ≤ T`. -/
theorem norm_caratheodoryTwoTimeFlow_sub_le {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {C : ℝ} (hCb : ∀ τ ∈ Icc (0 : ℝ) T, ∀ z, ‖V τ z‖ ≤ C)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    ‖caratheodoryTwoTimeFlow hV hC s t x - x‖ ≤ C * (t - s) := by
  rw [caratheodoryTwoTimeFlow_eq_add_intervalIntegral hV hC hs0 hst htT x, add_sub_cancel_left]
  exact normIntBdd hst fun τ hτ ↦ by
    rw [uIoc_of_le hst] at hτ; exact hCb τ ⟨hs0.trans hτ.1.le, hτ.2.trans htT⟩ _

/-- Spatial Lipschitz bound `‖Φ s t x - Φ s t y‖ ≤ exp(L * (t - s)) * ‖x - y‖` for
`0 ≤ s ≤ t ≤ T`. -/
theorem norm_caratheodoryTwoTimeFlow_sub_flow_le {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {L : ℝ≥0} (hL : ∀ τ ∈ Icc (0 : ℝ) T, LipschitzWith L (V τ))
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖caratheodoryTwoTimeFlow hV hC s t x - caratheodoryTwoTimeFlow hV hC s t y‖ ≤
      Real.exp ((L : ℝ) * (t - s)) * ‖x - y‖ := by
  have hs : s ∈ Icc (0 : ℝ) T := ⟨hs0, hst.trans htT⟩; have hfs := subLip hV hC hs.1 hs.2 le_rfl
  have hfL := carLip hV hC hs.1 hs.2 le_rfl hL
  have hb := ODE.norm_sub_le_of_eq_add_intervalIntegral hfL (hfs.continuousOn_forwardSol x)
    (hfs.continuousOn_forwardSol y) (hfL.integrableOn_comp (hfs.continuousOn_forwardSol y))
    (fun τ hτ ↦ by rw [hfs.forwardSol_initial]; exact hfs.forwardSol_eq_add_intervalIntegral x τ hτ)
    (fun τ hτ ↦ by rw [hfs.forwardSol_initial]; exact hfs.forwardSol_eq_add_intervalIntegral y τ hτ)
    t ⟨hst, htT⟩
  simp only [hfs.forwardSol_initial, sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul] at hb
  rw [twoFlow_eq_fs hV hC hs ⟨hst, htT⟩ x, twoFlow_eq_fs hV hC hs ⟨hst, htT⟩ y]
  simpa [mul_comm] using hb

/-- Joint Lipschitz bound for `(s, x) ↦ Φ s t x` on `[0, t] × ℝ^d` (`0 ≤ t ≤ T`). -/
theorem norm_caratheodoryTwoTimeFlow_joint_lip {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {L : ℝ≥0} (hL : ∀ τ ∈ Icc (0 : ℝ) T, LipschitzWith L (V τ))
    {C : ℝ} (hCb : ∀ τ ∈ Icc (0 : ℝ) T, ∀ z, ‖V τ z‖ ≤ C)
    {t : ℝ} (htT : t ≤ T) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (0 : ℝ) t) (hs₂ : s₂ ∈ Icc (0 : ℝ) t)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    ‖caratheodoryTwoTimeFlow hV hC s₁ t x₁ - caratheodoryTwoTimeFlow hV hC s₂ t x₂‖ ≤
      Real.exp ((L : ℝ) * T) * (C * |s₁ - s₂| + ‖x₁ - x₂‖) := by
  have haux {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (z₁ z₂ : Vec d) :
      ‖caratheodoryTwoTimeFlow hV hC a t z₁ - caratheodoryTwoTimeFlow hV hC b t z₂‖ ≤
        Real.exp ((L : ℝ) * T) * (C * (b - a) + ‖z₁ - z₂‖) := by
    rw [← caratheodoryTwoTimeFlow_cocycle hV hC ha0 hab hbt htT z₁]
    exact (norm_caratheodoryTwoTimeFlow_sub_flow_le hV hC hL (ha0.trans hab) hbt htT _ z₂).trans
      (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) L.coe_nonneg))
        ((norm_sub_le_norm_sub_add_norm_sub _ z₁ z₂).trans (add_le_add
          (norm_caratheodoryTwoTimeFlow_sub_le hV hC hCb ha0 hab (hbt.trans htT) z₁) le_rfl))
        (norm_nonneg _) (Real.exp_nonneg _))
  rcases le_total s₁ s₂ with hle | hle
  · simpa [abs_of_nonpos (sub_nonpos.mpr hle)] using haux hs₁.1 hle hs₂.2 x₁ x₂
  · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr hle)]
    simpa [add_comm, norm_sub_rev] using haux hs₂.1 hle hs₁.2 x₂ x₁

end CaratheodoryFlow

/-! ### Section 2: Continuity equation pushforward existence and uniqueness -/

section ContinuityEquationPushforward

/-- Monotonicity of `a ↦ a ^ (2 : ℝ)` on `ℝ≥0∞`. -/
theorem ennreal_rpow2_le {a b : ℝ≥0∞} (h : a ^ (2 : ℝ) ≤ b ^ (2 : ℝ)) : a ≤ b := by
  have h1 := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_one] at h1

/-- Coupling bound for $W_p(f_\# \mu, g_\# \mu)$ via the diagonal plan `(id, id)_# μ`. -/
theorem wassersteinEDist_map_map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [PseudoEMetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : Measure X) {f g : X → Y} (hf : Measurable f) (hg : Measurable g) (p : ℝ≥0∞) :
    TauCeti.wassersteinEDist p (μ.map f) (μ.map g) ≤ eLpNorm (fun x ↦ edist (f x) (g x)) p μ := by
  let diag : X → X × X := fun x ↦ (x, x)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  exact (TauCeti.wassersteinEDist_map_le_eLpNorm
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hdiag]; exact Measure.map_id,
     by rw [Measure.snd, Measure.map_map measurable_snd hdiag]; exact Measure.map_id⟩
    hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_eq (eLpNorm_map_measure
      ((continuous_edist.measurable.comp ((hf.comp measurable_fst).prodMk
        (hg.comp measurable_snd))).aestronglyMeasurable) hdiag.aemeasurable)

private abbrev wEDist_map_map := @wassersteinEDist_map_map_le

/-- Pushforward curve `t ↦ (caratheodoryFlow hT hV hC t)_# μ₀` in `WassersteinSpace 2 ℝ^d`. -/
noncomputable def caratheodoryMeasureCurve {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.WassersteinSpace.map (p := 2) (caratheodoryFlow hT hV hC t)
    (fun _ ↦ measurable_edist_right)
    (lipschitzWith_caratheodoryFlow hT hV hC (lipConst_spec hV) t).continuous.measurable
    (lipschitzWith_caratheodoryFlow hT hV hC (lipConst_spec hV) t) μ₀

@[simp]
theorem caratheodoryMeasureCurve_coe {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    ((caratheodoryMeasureCurve hT hV hC μ₀ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) =
      ((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))).map (caratheodoryFlow hT hV hC t) := by
  rw [caratheodoryMeasureCurve, TauCeti.WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map]

/-- The Carathéodory flow pushforward curve is Lipschitz in $W_2$ on `[0, T]`. -/
theorem dist_caratheodoryMeasureCurve_le {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {C : ℝ} (hC0 : 0 ≤ C) (hCb : ∀ r ∈ Icc (0 : ℝ) T, ∀ z, ‖V r z‖ ≤ C)
    (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    dist (caratheodoryMeasureCurve hT hV hC μ₀ t) (caratheodoryMeasureCurve hT hV hC μ₀ s) ≤
      C * |t - s| := by
  have hft := lipschitzWith_caratheodoryFlow hT hV hC (lipConst_spec hV) t
  have hfs := lipschitzWith_caratheodoryFlow hT hV hC (lipConst_spec hV) s
  let B := C * |t - s|; have hB0 : 0 ≤ B := mul_nonneg hC0 (abs_nonneg _); rw [dist_edist]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal hB0)
  rw [TauCeti.WassersteinSpace.edist_def, caratheodoryMeasureCurve_coe,
    caratheodoryMeasureCurve_coe]
  refine (wEDist_map_map _ hft.continuous.measurable hfs.continuous.measurable 2).trans
    (ennreal_rpow2_le ?_)
  let μ₀M : Meas d := (μ₀ : Prob d)
  rw [TauCeti.eLpNorm_eq_lintegral_rpow (μ := μ₀M) (p := 2) (by norm_num) ENNReal.coe_ne_top
    (hft.continuous.measurable.edist hfs.continuous.measurable).aemeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal B ^ (2 : ℝ)) fun x ↦ ?_).trans_eq
    (by simp [B])
  rw [edist_dist, dist_eq_norm]; exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
    (norm_caratheodoryFlow_sub_caratheodoryFlow_le hT hV hC hCb x hs ht)) (by norm_num)

/-- $W_2$-continuity of `caratheodoryMeasureCurve hT hV hC μ₀` on `[0, T]`. -/
theorem continuousOn_caratheodoryMeasureCurve {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    ContinuousOn (caratheodoryMeasureCurve hT hV hC μ₀) (Icc (0 : ℝ) T) := by
  have hC0 := boundConst_nonneg hC; refine Metric.continuousOn_iff.2 fun t₀ ht₀ ε hε ↦
    ⟨ε / (boundConst hC + 1), by positivity, fun t ht hd ↦ ?_⟩
  rw [Real.dist_eq] at hd; have h2 : boundConst hC * (ε / (boundConst hC + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  exact (dist_caratheodoryMeasureCurve_le hT hV hC hC0 (boundConst_spec hC) μ₀ ht₀ ht).trans_lt
    ((mul_le_mul_of_nonneg_left hd.le hC0).trans_lt h2)

private abbrev cont_measureCurve := @continuousOn_caratheodoryMeasureCurve

/-- Existence of a weak continuity-equation solution via pushforward along the Carathéodory flow. -/
theorem isWeakContinuitySolution_caratheodoryMeasureCurve {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    IsWeakContinuitySolution V T μ₀ (caratheodoryMeasureCurve hT hV hC μ₀) := by
  refine ⟨cont_measureCurve hT hV hC μ₀, ?_, ?_⟩
  · let μ₀M : Meas d := (μ₀ : Prob d)
    have hae_d (x : Vec d) : ∀ᵐ t, t ∈ Ioo (0 : ℝ) T →
        HasDerivAt (fun t ↦ caratheodoryFlow hT hV hC t x)
          (if t ∈ Icc (0 : ℝ) T then V t (caratheodoryFlow hT hV hC t x) else 0) t := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 (ae_hasDerivAt_caratheodoryFlow hT hV
        hC x)] with t ht ht_oo
      have ht_icc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht_oo
      simpa only [ht_icc, ↓reduceIte] using ht ht_icc
    simpa only [caratheodoryMeasureCurve_coe] using TauCeti.isContinuityEquation_map μ₀M
      (γ := fun x t ↦ caratheodoryFlow hT hV hC t x)
      ((continuous_uncurry_caratheodoryFlow hT hV hC).comp continuous_swap).measurable
      (measurable_uncurry_ite_Icc_of_isCaratheodoryUniformLip hV)
      (Eventually.of_forall fun x ↦ absolutelyContinuousOnInterval_caratheodoryFlow hT hV hC x)
      (Eventually.of_forall hae_d)
      ((lintegral_mono fun x ↦ (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
          have ht_icc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
          simp only [ht_icc, ↓reduceIte]
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal
            (boundConst_spec hC t ht_icc _)).trans_eq
          (setLIntegral_const (Ioo (0 : ℝ) T) _)).trans_lt (by
        simp only [Real.volume_Ioo, sub_zero, lintegral_const, measure_univ, mul_one]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  · refine TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
    rw [caratheodoryMeasureCurve_coe, show caratheodoryFlow hT hV hC 0 = id from funext
      (caratheodoryFlow_zero hT hV hC), Measure.map_id]

private lemma norm_sub_ite_le {d : ℕ} {V : VF d} {T : ℝ} (hC : IsUniformlyBoundedOn V T)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (x y : Vec d) (σ : ℝ) :
    ‖V r x - if σ ∈ Icc (0 : ℝ) T then V σ y else 0‖ ≤ 2 * boundConst hC := by
  have hC0 := boundConst_nonneg hC; split_ifs with hσ
  · linarith [norm_sub_le (V r x) (V σ y), boundConst_spec hC r hr x, boundConst_spec hC σ hσ y]
  · simp only [sub_zero]; exact (boundConst_spec hC r hr x).trans (by linarith)

private lemma intNormSubConst {d : ℕ} {V : VF d} {T : ℝ} (hV : IsCaratheodoryUniformLip V T)
    (hC : IsUniformlyBoundedOn V T) {r a b : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (hab : a ≤ b)
    (ha0 : 0 ≤ a) (hbT : b ≤ T) (x w : Vec d) :
    IntervalIntegrable (fun σ ↦ ‖V r x - V σ w‖) volume a b :=
  (intMeasBdd (C := 2 * boundConst hC) ((measurable_const.sub ((hV.1 w).ite measurableSet_Icc
    measurable_const)).norm) fun σ ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_ite_le hC hr x w σ).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun σ hσ ↦ by
      rw [uIoc_of_le hab] at hσ; dsimp only [Pi.sub_apply]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha0.trans hσ.1.le, hσ.2.trans hbT⟩ h]))

private lemma ae_tendsto_right_of_bdd {g : ℝ → ℝ} (hg_meas : Measurable g)
    {B : ℝ} (hg_bdd : ∀ s, ‖g s‖ ≤ B) :
    ∀ᵐ s : ℝ, Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ σ in s..(s + h), g σ) (𝓝[>] 0) (𝓝 (g s)) := by
  have hint (n : ℕ) := intMeasBdd (a := -(n : ℝ)) (b := n) hg_meas hg_bdd
  have hae (n : ℕ) : ∀ᵐ s : ℝ, s ∈ Ioo (-(n : ℝ)) n →
      Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ σ in s..(s + h), g σ) (𝓝[>] 0) (𝓝 (g s)) := by
    filter_upwards [(hint n).ae_hasDerivAt_integral] with s hs hs_oo
    have hle : -(n : ℝ) ≤ n := by linarith [hs_oo.1, hs_oo.2]
    have hs_u : s ∈ uIcc (-(n : ℝ)) n := (uIcc_of_le hle).symm ▸ Ioo_subset_Icc_self hs_oo
    have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := tendsto_id'.2 nhdsWithin_le_nhds
    refine ((hasDerivAt_iff_tendsto_slope.1 (hs hs_u (-(n : ℝ)) left_mem_uIcc)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun h : ℝ ↦ s + h)
        (by simpa using (tendsto_const_nhds (x := s)).add hid)
        (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ by simp [hh.ne']))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hs_oo.2)] with h hh
    have hsh_u : s + h ∈ uIcc (-(n : ℝ)) n :=
      (uIcc_of_le hle).symm ▸ ⟨by linarith [hs_oo.1, hh.1], by linarith [hh.2]⟩
    simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left, div_eq_inv_mul, ←
      intervalIntegral.integral_add_adjacent_intervals ((hint n).mono_set (uIcc_subset_uIcc
      left_mem_uIcc hs_u)) ((hint n).mono_set (uIcc_subset_uIcc hs_u hsh_u)), add_sub_cancel_left]
  filter_upwards [ae_all_iff.2 hae] with s hs
  obtain ⟨n, hn⟩ := exists_nat_gt |s|; exact hs n ⟨neg_lt_of_abs_lt hn, lt_of_abs_lt hn⟩

private lemma cont_intWindow {g : ℝ → ℝ} (hg_meas : Measurable g)
    {B : ℝ} (hg_bdd : ∀ s, ‖g s‖ ≤ B) (r h : ℝ) :
    Continuous fun τ : ℝ ↦ ∫ σ in (r - τ)..(r - τ + h), g σ := by
  have hB0 : 0 ≤ B := (norm_nonneg (g 0)).trans (hg_bdd 0)
  refine Metric.continuous_iff.2 fun τ₀ ε hε ↦ ⟨ε / (2 * B + 1), by positivity, fun τ hτ ↦ ?_⟩
  rw [Real.dist_eq] at hτ ⊢; have hi (a b : ℝ) := intMeasBdd (a := a) (b := b) hg_meas hg_bdd
  have hb (a : ℝ) : ‖∫ σ in (a - τ)..(a - τ₀), g σ‖ ≤ B * |τ - τ₀| := by
    simpa [abs_sub_comm] using intervalIntegral.norm_integral_le_of_norm_le_const (a := a - τ)
      (b := a - τ₀) (C := B) fun _ _ ↦ hg_bdd _
  have h2 : ‖∫ σ in (r - τ + h)..(r - τ₀ + h), g σ‖ ≤ B * |τ - τ₀| := by
    simpa [sub_add_eq_add_sub] using hb (r + h)
  have hdiff : (∫ σ in (r - τ)..(r - τ + h), g σ) - (∫ σ in (r - τ₀)..(r - τ₀ + h), g σ) =
      (∫ σ in (r - τ)..(r - τ₀), g σ) - (∫ σ in (r - τ + h)..(r - τ₀ + h), g σ) := by
    linarith [intervalIntegral.integral_add_adjacent_intervals (hi (r - τ) (r - τ₀)) (hi (r - τ₀) (r
      - τ₀ + h)), intervalIntegral.integral_add_adjacent_intervals (hi (r - τ) (r - τ + h)) (hi (r -
      τ + h) (r - τ₀ + h))]
  have h3 : |τ - τ₀| * (2 * B + 1) < ε := (lt_div_iff₀ (by positivity)).1 hτ
  rw [← Real.norm_eq_abs, hdiff]; nlinarith [norm_sub_le (∫ σ in (r - τ)..(r - τ₀), g σ) (∫ σ in (r
    - τ + h)..(r - τ₀ + h), g σ), hb r, abs_nonneg (τ - τ₀)]

private lemma ae_two_sided_zero {d : ℕ} {V : VF d} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T) :
    ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) T), ∀ x : Vec d,
      Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ σ in (r - h)..(r + h), ‖V r x - V σ x‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨Q, hQ_cnt, hQ_dense⟩ := TopologicalSpace.exists_countable_dense (Vec d)
  have : Countable Q := hQ_cnt.to_subtype
  let gp (p : Q × Q) (s : ℝ) : ℝ := ‖(if s ∈ Icc (0 : ℝ) T then V s p.1.1 else 0) - p.2.1‖
  have hgp_m (p : Q × Q) : Measurable (gp p) :=
    (((hV.1 p.1.1).ite measurableSet_Icc measurable_const).sub measurable_const).norm
  have hgp_b (p : Q × Q) (s : ℝ) : ‖gp p s‖ ≤ ‖p.2.1‖ + boundConst hC := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    change ‖(if s ∈ Icc 0 T then V s p.1.1 else 0) - _‖ ≤ _
    split_ifs with hs
    · linarith [norm_sub_le (V s p.1.1) p.2.1, boundConst_spec hC s hs p.1.1]
    · simp [boundConst_nonneg hC]
  have hae_l (p : Q × Q) : ∀ᵐ s : ℝ,
      Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ σ in (s - h)..s, gp p σ) (𝓝[>] 0) (𝓝 (gp p s)) := by
    filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
      (ae_tendsto_right_of_bdd ((hgp_m p).comp measurable_neg) (fun _ ↦ hgp_b p _))] with r hr
    rw [Function.comp_apply, neg_neg] at hr; refine hr.congr fun h ↦ ?_
    have hc := intervalIntegral.integral_comp_neg (a := -r) (b := -r + h) (gp p)
    rw [show -(-r + h) = r - h by ring, neg_neg] at hc; exact congrArg (h⁻¹ * ·) hc
  rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards
    [ae_all_iff.2 fun p ↦ ae_tendsto_right_of_bdd (hgp_m p) (hgp_b p), ae_all_iff.2 hae_l] with r
      hr_r hr_l hr_oo x
  have hr_Icc : r ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hr_oo
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_; let L : ℝ := lipConst hV
  obtain ⟨q₁, hq₁_d, hq₁Q⟩ := Metric.dense_iff.1 hQ_dense x (ε / (8 * (L + 1))) (by positivity)
  obtain ⟨q₂, hq₂_d, hq₂Q⟩ := Metric.dense_iff.1 hQ_dense (V r q₁) (ε / 16) (by positivity)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hq₁_d hq₂_d
  let p : Q × Q := (⟨q₁, hq₁Q⟩, ⟨q₂, hq₂Q⟩)
  have hgp_r : gp p r = ‖V r q₁ - q₂‖ := by
    dsimp only [gp, p]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr_Icc h]
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr_oo.1 (sub_pos.2 hr_oo.2)),
    Metric.tendsto_nhds.1 (by simpa [hgp_r] using hr_r p) (ε / 16) (by positivity),
    Metric.tendsto_nhds.1 (by simpa [hgp_r] using hr_l p) (ε / 16) (by positivity)] with
    h hh hlim_r hlim_l
  rw [Real.dist_eq] at hlim_r hlim_l; have hle_rh : r - h ≤ r + h := by linarith [hh.1]
  have hh1 : h < r := (lt_min_iff.1 hh.2).1; have hh2 : h < T - r := (lt_min_iff.1 hh.2).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hh.1.le)
    (intervalIntegral.integral_nonneg hle_rh fun _ _ ↦ norm_nonneg _))]
  have hint_gp : IntervalIntegrable (gp p) volume (r - h) (r + h) := intMeasBdd (hgp_m p) (hgp_b p)
  have hr_u : r ∈ uIcc (r - h) (r + h) :=
    (uIcc_of_le hle_rh).symm ▸ ⟨by linarith [hh.1], by linarith [hh.1]⟩
  have htri : (∫ σ in (r - h)..(r + h), ‖V r x - V σ x‖) ≤ 2 * h * (2 * L * ‖x - q₁‖ +
      ‖V r q₁ - q₂‖) + ((∫ σ in (r - h)..r, gp p σ) + ∫ σ in r..(r + h), gp p σ) := by
    have h1 := intervalIntegral.integral_mono_on hle_rh
      (intNormSubConst hV hC hr_Icc hle_rh (by linarith) (by linarith) x x)
      ((intervalIntegrable_const (c := 2 * L * ‖x - q₁‖ + ‖V r q₁ - q₂‖)).add hint_gp) fun σ hσ ↦ by
        have hσ_Icc : σ ∈ Icc (0 : ℝ) T := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        have hl1 : ‖V r x - V r q₁‖ ≤ L * ‖x - q₁‖ := by
          simpa [dist_eq_norm] using (lipConst_spec hV r hr_Icc).dist_le_mul x q₁
        have hl2 : ‖V σ q₁ - V σ x‖ ≤ L * ‖x - q₁‖ := by
          simpa [dist_eq_norm, norm_sub_rev] using (lipConst_spec hV σ hσ_Icc).dist_le_mul q₁ x
        have hgp_σ : gp p σ = ‖V σ q₁ - q₂‖ := by
          dsimp only [gp, p]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ_Icc h]
        have ht3 := norm_sub_le_norm_sub_add_norm_sub q₂ (V σ q₁) (V σ x)
        rw [norm_sub_rev q₂ (V σ q₁), ← hgp_σ] at ht3
        linarith [norm_sub_le_norm_sub_add_norm_sub (V r x) (V r q₁) (V σ x),
          norm_sub_le_norm_sub_add_norm_sub (V r q₁) q₂ (V σ x)]
    rwa [intervalIntegral.integral_add intervalIntegrable_const hint_gp,
      intervalIntegral.integral_const, show r + h - (r - h) = 2 * h by ring, smul_eq_mul, ←
      intervalIntegral.integral_add_adjacent_intervals (hint_gp.mono_set (uIcc_subset_uIcc
      left_mem_uIcc hr_u)) (hint_gp.mono_set (uIcc_subset_uIcc hr_u right_mem_uIcc))] at h1
  have h4L : 4 * L * ‖x - q₁‖ < ε / 2 := by
    have : ‖x - q₁‖ * (8 * (L + 1)) < ε := (lt_div_iff₀ (by positivity)).1 hq₁_d
    nlinarith [norm_nonneg (x - q₁), (lipConst hV).coe_nonneg]
  have hmul : h⁻¹ * ∫ σ in (r - h)..(r + h), ‖V r x - V σ x‖ ≤ 4 * L * ‖x - q₁‖ +
      2 * ‖V r q₁ - q₂‖ + (h⁻¹ * ∫ σ in (r - h)..r, gp p σ) +
      (h⁻¹ * ∫ σ in r..(r + h), gp p σ) :=
    (mul_le_mul_of_nonneg_left htri (inv_nonneg.2 hh.1.le)).trans_eq (by
      field_simp [hh.1.ne']; ring)
  linarith [(abs_lt.1 hlim_r).2, (abs_lt.1 hlim_l).2]

private noncomputable def bumpR (k : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / ((k : ℝ) + 2), 1 / ((k : ℝ) + 1), by positivity, by gcongr; linarith⟩
private noncomputable abbrev bRN (k : ℕ) := (bumpR k).normed volume

private lemma tendsto_bumpR_rOut : Tendsto (fun k ↦ (bumpR k).rOut) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma bumpR_normed_le (k : ℕ) (τ : ℝ) : bRN k τ ≤ ((bumpR k).rOut)⁻¹ := by
  have hint := (bumpR k).continuous.integrable_of_hasCompactSupport
    (μ := volume) (bumpR k).hasCompactSupport
  have hlow : (bumpR k).rOut ≤ ∫ y, bumpR k y := by
    have h1 : ∫ y in Icc (-(bumpR k).rIn) (bumpR k).rIn, (1 : ℝ) ≤ ∫ y, bumpR k y :=
      (setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint.integrableOn
        measurableSet_Icc fun y hy ↦ by
          rw [(bumpR k).one_of_mem_closedBall (by
            rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
            exact abs_le.2 hy)]).trans
        (setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ (bumpR k).nonneg))
    rw [setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [(bumpR k).rIn_pos]), smul_eq_mul, mul_one] at h1
    set I := ∫ y, bumpR k y; dsimp only [bumpR] at h1 ⊢; field_simp at h1 ⊢; norm_num at h1
    have : 0 ≤ I := integral_nonneg fun _ ↦ (bumpR k).nonneg
    nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  dsimp only [bRN]; rw [ContDiffBump.normed_def, div_eq_inv_mul]
  exact ((mul_le_mul_of_nonneg_left (bumpR k).le_one
    (inv_nonneg.2 (lt_of_lt_of_le (bumpR k).rOut_pos hlow).le)).trans_eq (mul_one _)).trans
    (inv_anti₀ (bumpR k).rOut_pos hlow)

private noncomputable def bumpE {d : ℕ} (n : ℕ) : ContDiffBump (0 : Vec d) :=
  ContDiffBump.shrinking one_pos n
private noncomputable abbrev bEN {d : ℕ} (n : ℕ) := (bumpE (d := d) n).normed Measure.addHaar

private noncomputable def mollifyE {d : ℕ} (n : ℕ) (f : Vec d → ℝ) : Vec d → ℝ :=
  bEN n ⋆[lsmulR, Measure.addHaar] f

private lemma integral_mollifyE_tendsto {d : ℕ} (P : Prob d) {f : Vec d → ℝ}
    (hf_cont : Continuous f) {M : ℝ} (hf_bdd : ∀ x, ‖f x‖ ≤ M) {Tmap : Vec d → Vec d}
    (hTmap : Continuous Tmap) :
    Tendsto (fun n : ℕ ↦ ∫ x, mollifyE n f (Tmap x) ∂P) atTop (𝓝 (∫ x, f (Tmap x) ∂P)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ ((((bumpE n).hasCompactSupport_normed.contDiff_convolution_left (lsmulR)
      (bumpE n).contDiff_normed hf_cont.locallyIntegrable :
        ContDiff ℝ 1 (mollifyE n f)).continuous).comp hTmap).aestronglyMeasurable)
    (integrable_const M) (fun n ↦ Eventually.of_forall fun x ↦
      (bumpE n).norm_normed_convolution_le (μ := Measure.addHaar) hf_bdd (Tmap x))
    (Eventually.of_forall fun x ↦ ContDiffBump.convolution_tendsto_right_of_continuous
      (ContDiffBump.tendsto_rOut_shrinking one_pos) hf_cont (Tmap x))

private noncomputable def spaceTimeBump {d : ℕ} (n k : ℕ) (z : ℝ × Vec d) : ℝ :=
  bRN k z.1 * bEN n z.2

private lemma spaceTimeBump_props {d : ℕ} (n k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (spaceTimeBump (d := d) n k) ∧
      Function.support (spaceTimeBump (d := d) n k) ⊆
        ball (0 : ℝ) (bumpR k).rOut ×ˢ ball (0 : Vec d) (bumpE (d := d) n).rOut ∧
      HasCompactSupport (spaceTimeBump (d := d) n k) ∧
      (∀ z, 0 ≤ spaceTimeBump (d := d) n k z) ∧
      ∫ z, spaceTimeBump (d := d) n k z ∂(volume.prod Measure.addHaar) = 1 := by
  have hsupp : Function.support (spaceTimeBump (d := d) n k) ⊆
      ball (0 : ℝ) (bumpR k).rOut ×ˢ ball (0 : Vec d) (bumpE (d := d) n).rOut := fun z hz ↦ by
    simp only [spaceTimeBump, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hz
    exact ⟨(bumpR k).support_normed_eq (μ := volume) ▸ hz.1,
      (bumpE (d := d) n).support_normed_eq (μ := Measure.addHaar) ▸ hz.2⟩
  have hK := (isCompact_closedBall (0 : ℝ) (bumpR k).rOut).prod
    (isCompact_closedBall (0 : Vec d) (bumpE (d := d) n).rOut)
  exact ⟨((bumpR k).contDiff_normed.comp contDiff_fst).mul
      ((bumpE (d := d) n).contDiff_normed.comp contDiff_snd), hsupp,
    hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (hsupp.trans (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)) hK.isClosed),
    fun z ↦ mul_nonneg ((bumpR k).nonneg_normed z.1) ((bumpE (d := d) n).nonneg_normed z.2),
    by simp only [spaceTimeBump, integral_prod_mul, (bumpR k).integral_normed (μ := volume),
      (bumpE (d := d) n).integral_normed (μ := Measure.addHaar), mul_one]⟩

private noncomputable def clampedTwoTimeFlow {d : ℕ} {V : VF d} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (ψ : Vec d → ℝ) (t : ℝ) (q : ℝ × Vec d) : ℝ :=
  ψ (caratheodoryTwoTimeFlow hV hC (max 0 (min t q.1)) t q.2)

private lemma clamped_lip {d : ℕ} {V : VF d} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T) {t : ℝ} (ht0 : 0 < t)
    (htT : t ≤ T) {ψ : Vec d → ℝ} {Kψ : ℝ} (hKψ0 : 0 ≤ Kψ)
    (hψ_lip : LipschitzWith ⟨Kψ, hKψ0⟩ ψ) :
    LipschitzWith ((⟨Kψ, hKψ0⟩ : ℝ≥0) * (⟨Real.exp (lipConst hV * T) * (boundConst hC + 1),
        by have := (lipConst hV).coe_nonneg; have := boundConst_nonneg hC; positivity⟩ : ℝ≥0))
      (clampedTwoTimeFlow hV hC ψ t) := by
  have hcl_lip : LipschitzWith 1 (fun r : ℝ ↦ max 0 (min t r)) :=
    ((LipschitzWith.const (0 : ℝ)).max ((LipschitzWith.const t).min LipschitzWith.id)).weaken
      (by norm_num)
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  have h1 : |max 0 (min t q₁.1) - max 0 (min t q₂.1)| ≤ dist q₁ q₂ := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact (hcl_lip.dist_le_mul q₁.1 q₂.1).trans
      (by simpa only [NNReal.coe_one, one_mul] using le_max_left (dist q₁.1 q₂.1) (dist q₁.2 q₂.2))
  have h2 : ‖q₁.2 - q₂.2‖ ≤ dist q₁ q₂ := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have h3 : dist (clampedTwoTimeFlow hV hC ψ t q₁) (clampedTwoTimeFlow hV hC ψ t q₂) ≤
      Kψ * (Real.exp (lipConst hV * T) *
        (boundConst hC * |max 0 (min t q₁.1) - max 0 (min t q₂.1)| + ‖q₁.2 - q₂.2‖)) := by
    refine (hψ_lip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ hKψ0)
    rw [dist_eq_norm]; exact norm_caratheodoryTwoTimeFlow_joint_lip hV hC (lipConst_spec hV)
      (boundConst_spec hC) htT (clamp_mem ht0.le q₁.1) (clamp_mem ht0.le q₂.1) q₁.2 q₂.2
  have hexp := mul_nonneg hKψ0 (Real.exp_nonneg ((lipConst hV) * T))
  have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg hexp (boundConst_nonneg hC))
  have h2' := mul_le_mul_of_nonneg_left h2 hexp
  change dist _ _ ≤ (Kψ * (Real.exp (lipConst hV * T) * (boundConst hC + 1))) * dist q₁ q₂; linarith

private noncomputable def mollifiedTwoTimeFlow {d : ℕ} {V : VF d} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (ψ : Vec d → ℝ) (t : ℝ) (n k : ℕ) : ℝ × Vec d → ℝ :=
  spaceTimeBump n k ⋆[lsmulR, volume.prod Measure.addHaar] clampedTwoTimeFlow hV hC ψ t

private lemma moll_cd {d : ℕ} {V : VF d} {T : ℝ} (hV : IsCaratheodoryUniformLip V T)
    (hC : IsUniformlyBoundedOn V T) {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) {ψ : Vec d → ℝ} {Kψ : ℝ}
    (hKψ0 : 0 ≤ Kψ) (hψ_lip : LipschitzWith ⟨Kψ, hKψ0⟩ ψ) (n k : ℕ) :
    ContDiff ℝ 1 (mollifiedTwoTimeFlow hV hC ψ t n k) :=
  ((spaceTimeBump_props (d := d) n k).2.2.1.contDiff_convolution_left (lsmulR)
    (spaceTimeBump_props (d := d) n k).1
    (clamped_lip hV hC ht0 htT hKψ0 hψ_lip).continuous.locallyIntegrable).of_le
    (WithTop.coe_le_coe.2 le_top)

private lemma moll_bd {d : ℕ} {V : VF d} {T : ℝ} (hV : IsCaratheodoryUniformLip V T)
    (hC : IsUniformlyBoundedOn V T) (ψ : Vec d → ℝ) {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) (t : ℝ)
    (n k : ℕ) (q : ℝ × Vec d) : ‖mollifiedTwoTimeFlow hV hC ψ t n k q‖ ≤ M :=
  norm_convolution_lsmul_le_of_forall_norm_le
    (R := (bumpR k).rOut + (bumpE (d := d) n).rOut) (fun z hz ↦ by
      obtain ⟨h1, h2⟩ := (spaceTimeBump_props (d := d) n k).2.1 hz
      rw [mem_ball_zero_iff] at h1 h2; rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt_iff.2 ⟨h1.trans (lt_add_of_pos_right _ (bumpE (d := d) n).rOut_pos),
        h2.trans (lt_add_of_pos_left _ (bumpR k).rOut_pos)⟩)
    (spaceTimeBump_props (d := d) n k).2.2.2.1
    (spaceTimeBump_props (d := d) n k).2.2.2.2 fun _ _ ↦ hM _

private lemma conv_sub_eq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {φ u : E → ℝ} (hφc : HasCompactSupport φ) (hφ : Continuous φ) (hu : Continuous u) (p q : E) :
    (φ ⋆[lsmulR, μ] u) p - (φ ⋆[lsmulR, μ] u) q = ∫ z, φ z * (u (p - z) - u (q - z)) ∂μ := by
  have hi (x : E) : Integrable (fun z ↦ φ z * u (x - z)) μ := by
    obtain ⟨M, hM⟩ := hφc.isCompact.exists_bound_of_continuousOn
      (hu.comp (continuous_const.sub continuous_id)).continuousOn
    refine ((hφ.integrable_of_hasCompactSupport hφc).norm.mul_const M).mono'
      (hφ.mul (hu.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_); rw [norm_mul]; by_cases hz : z ∈ tsupport φ
    · exact mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub (hi p) (hi q)]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private lemma tendsto_dirDeriv_abs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} (hw : ContDiff ℝ 1 w) (q v : E) {hj : ℕ → ℝ} (hhj : ∀ j, 0 < hj j)
    (hj0 : Tendsto hj atTop (𝓝 0)) :
    Tendsto (fun j ↦ (hj j)⁻¹ * |w (q + hj j • v) - w q|) atTop (𝓝 |fderiv ℝ w q v|) := by
  have hline : HasDerivAt (fun h : ℝ ↦ q + h • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hfw : HasFDerivAt w (fderiv ℝ w q) (q + (0 : ℝ) • v) := by
    simpa using (hw.differentiable one_ne_zero q).hasFDerivAt
  refine ((continuous_abs.tendsto _).comp ((hasDerivAt_iff_tendsto_slope.1
    (hfw.comp_hasDerivAt 0 hline)).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hj0
      (Eventually.of_forall fun j ↦ (hhj j).ne')))).congr fun j ↦ ?_
  simp only [Function.comp_apply, slope_def_field, zero_smul, add_zero, sub_zero, div_eq_inv_mul,
    abs_mul, abs_inv, abs_of_pos (hhj j)]

private lemma moll_fderiv_le {d : ℕ} {V : VF d} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T) {t : ℝ} (ht0 : 0 < t)
    (htT : t ≤ T) {ψ : Vec d → ℝ} {Kψ : ℝ} (hKψ0 : 0 ≤ Kψ)
    (hψ_lip : LipschitzWith ⟨Kψ, hKψ0⟩ ψ) (n k : ℕ) (q : ℝ × Vec d) :
    ‖fderiv ℝ (mollifiedTwoTimeFlow hV hC ψ t n k) q‖ ≤
      Kψ * (Real.exp (lipConst hV * T) * (boundConst hC + 1)) := by
  let Lu := Kψ * (Real.exp (lipConst hV * T) * (boundConst hC + 1))
  have hu_lip := clamped_lip hV hC ht0 htT hKψ0 hψ_lip
  have hL0 := (lipConst hV).coe_nonneg; have hC0 := boundConst_nonneg hC
  obtain ⟨hφ_cd, _, hφ_csupp, hφ_nn, hφ_int⟩ := spaceTimeBump_props (d := d) n k
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let hj : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
  have hj0 : Tendsto hj atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [Real.norm_eq_abs]; refine le_of_tendsto' (tendsto_dirDeriv_abs
    (moll_cd hV hC ht0 htT hKψ0 hψ_lip n k) q v (fun j ↦ by positivity) hj0) fun j ↦ ?_
  have hle : |mollifiedTwoTimeFlow hV hC ψ t n k (q + hj j • v) -
      mollifiedTwoTimeFlow hV hC ψ t n k q| ≤ Lu * (hj j * ‖v‖) := by
    rw [mollifiedTwoTimeFlow, conv_sub_eq hφ_csupp hφ_cd.continuous hu_lip.continuous]
    refine (norm_integral_le_of_norm_le
      (f := fun z ↦ spaceTimeBump n k z *
        (clampedTwoTimeFlow hV hC ψ t (q + hj j • v - z) -
          clampedTwoTimeFlow hV hC ψ t (q - z)))
      ((hφ_cd.continuous.integrable_of_hasCompactSupport
        hφ_csupp).mul_const (Lu * (hj j * ‖v‖))) (Eventually.of_forall fun z ↦ ?_)).trans_eq
      (by rw [integral_mul_const (Lu * (hj j * ‖v‖)), hφ_int, one_mul])
    rw [norm_mul, Real.norm_of_nonneg (hφ_nn z)]; refine mul_le_mul_of_nonneg_left ?_ (hφ_nn z)
    have hd := hu_lip.dist_le_mul (q + hj j • v - z) (q - z)
    change _ ≤ Lu * dist _ _ at hd
    simpa [dist_eq_norm, add_sub_add_right_eq_sub, norm_smul,
      Real.norm_of_nonneg (show 0 ≤ hj j by positivity)] using hd
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by
    dsimp only [hj]; field_simp [(by positivity : (j : ℝ) + 1 ≠ 0)]; ring)

private lemma intWindow_bd {g : ℝ → ℝ} (hg_nn : ∀ s, 0 ≤ g s) {B : ℝ} (hg_bdd : ∀ s, g s ≤ B)
    (r : ℝ) {h : ℝ} (hh : 0 ≤ h) (τ : ℝ) :
    0 ≤ ∫ σ in (r - τ)..(r - τ + h), g σ ∧ ∫ σ in (r - τ)..(r - τ + h), g σ ≤ B * h := by
  have hnn : 0 ≤ ∫ σ in (r - τ)..(r - τ + h), g σ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ hg_nn _
  have hb := normIntBdd (a := r - τ) (b := r - τ + h) (by linarith) fun σ _ ↦ by
    rw [Real.norm_of_nonneg (hg_nn σ)]; exact hg_bdd σ
  rw [Real.norm_of_nonneg hnn, add_sub_cancel_left] at hb; exact ⟨hnn, hb⟩

private lemma duhamel_fderiv_bd {d : ℕ} {V : VF d} {T : ℝ} (hT : 0 < T)
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) {ψ : Vec d → ℝ} {Kψ : ℝ}
    (hKψ0 : 0 ≤ Kψ) (hψ_lip : LipschitzWith ⟨Kψ, hKψ0⟩ ψ) (n k : ℕ) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) t) (hRk : (bumpR k).rOut < min r (t - r)) (x : Vec d) :
    |fderiv ℝ (mollifiedTwoTimeFlow hV hC ψ t n k) (r, x) (1, V r x)| ≤
      Kψ * Real.exp (lipConst hV * T) * ((lipConst hV) * (bumpE (d := d) n).rOut +
        ((bumpR k).rOut)⁻¹ * ∫ σ in (-(bumpR k).rOut)..(bumpR k).rOut,
          ‖V r x - if r - σ ∈ Icc (0 : ℝ) T then V (r - σ) x else 0‖) := by
  let w := mollifiedTwoTimeFlow hV hC ψ t n k; let u := clampedTwoTimeFlow hV hC ψ t
  let L : ℝ := lipConst hV; let C : ℝ := boundConst hC; let RE := (bumpE (d := d) n).rOut
  have hL0 : 0 ≤ L := (lipConst hV).coe_nonneg; have hC0 : 0 ≤ C := boundConst_nonneg hC
  have hRE0 : 0 ≤ RE := (bumpE (d := d) n).rOut_pos.le
  have hr_Icc : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le.trans htT⟩
  have hu_lip := clamped_lip hV hC ht0 htT hKψ0 hψ_lip
  have hv := measurable_uncurry_ite_Icc_of_isCaratheodoryUniformLip hV
  obtain ⟨hφ_cd, hφ_supp, hφ_csupp, hφ_nn, _⟩ := spaceTimeBump_props (d := d) n k
  let f0 (σ : ℝ) : ℝ := ‖V r x - if σ ∈ Icc (0 : ℝ) T then V σ x else 0‖
  have hf0_nn (σ : ℝ) : 0 ≤ f0 σ := norm_nonneg _
  have hf0_le (σ : ℝ) : f0 σ ≤ 2 * C := norm_sub_ite_le hC hr_Icc x x σ
  have hf0_meas : Measurable f0 :=
    (measurable_const.sub ((hV.1 x).ite measurableSet_Icc measurable_const)).norm
  have hf0_nbdd (σ : ℝ) : ‖f0 σ‖ ≤ 2 * C := (Real.norm_of_nonneg (hf0_nn σ)).trans_le (hf0_le σ)
  let δ : ℝ := min r (t - r) - (bumpR k).rOut; have hδ : 0 < δ := sub_pos.2 hRk
  let hj : ℕ → ℝ := fun j ↦ δ / ((j : ℝ) + 2); have hhj_pos (j : ℕ) : 0 < hj j := by positivity
  have hj0 : Tendsto hj atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hbr_int := (bumpR k).continuous_normed.integrable_of_hasCompactSupport (μ := volume)
    ((bumpR k).hasCompactSupport_normed (μ := volume))
  have hbe_int : Integrable (bEN n) Measure.addHaar :=
    (bumpE (d := d) n).continuous_normed.integrable_of_hasCompactSupport
      (bumpE (d := d) n).hasCompactSupport_normed
  have hstep (j : ℕ) : (hj j)⁻¹ * |w ((r, x) + hj j • (1, V r x)) - w (r, x)| ≤
      Kψ * Real.exp (L * T) * (L * RE + L * C * hj j +
        ∫ τ, bRN k τ * ((hj j)⁻¹ * ∫ σ in (r - τ)..(r - τ + hj j), f0 σ)) := by
    let h := hj j; have hh0 : 0 < h := hhj_pos j; let J (τ : ℝ) := ∫ σ in (r - τ)..(r - τ + h), f0 σ
    let a₀ := h * (L * RE + L * C * h)
    let F₁ (τ : ℝ) := bRN k τ * (Kψ * Real.exp (L * T) * (a₀ + J τ))
    have hJ_bd (τ : ℝ) := intWindow_bd hf0_nn hf0_le r hh0.le τ
    have hint_w {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
        Integrable (fun τ ↦ bRN k τ * (a + b * J τ)) volume :=
      (hbr_int.mul_const (a + b * (2 * C * h))).mono'
        ((bumpR k).continuous_normed.mul (continuous_const.add (continuous_const.mul
          (cont_intWindow hf0_meas hf0_nbdd r h)))).aestronglyMeasurable
        (Eventually.of_forall fun τ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg ((bumpR k).nonneg_normed τ) (add_nonneg ha
            (mul_nonneg hb (hJ_bd τ).1)))]
          refine mul_le_mul_of_nonneg_left ?_ ((bumpR k).nonneg_normed τ)
          gcongr
          exact (hJ_bd τ).2)
    have hF₁_int : Integrable F₁ volume := by
      simpa only [F₁, mul_add] using hint_w (mul_nonneg (mul_nonneg hKψ0 (Real.exp_nonneg _))
        (mul_nonneg hh0.le (by positivity))) (mul_nonneg hKψ0 (Real.exp_nonneg _))
    have hpt (z : ℝ × Vec d) : ‖spaceTimeBump n k z *
        (u ((r, x) + h • (1, V r x) - z) - u ((r, x) - z))‖ ≤ F₁ z.1 * bEN n z.2 := by
      rw [Real.norm_eq_abs, show F₁ z.1 * bEN n z.2 = spaceTimeBump n k z * (Kψ * Real.exp (L * T)
        * (a₀ + J z.1)) from by simp only [F₁, spaceTimeBump]; ring]
      by_cases hz : z ∈ Function.support (spaceTimeBump n k)
      · rw [abs_mul, abs_of_nonneg (hφ_nn z)]; refine mul_le_mul_of_nonneg_left ?_ (hφ_nn z)
        obtain ⟨hz1, hz2⟩ := hφ_supp hz; rw [mem_ball_zero_iff, Real.norm_eq_abs] at hz1
        rw [mem_ball_zero_iff] at hz2
        have hhj_lt : h < δ := div_lt_self hδ (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
        have hr'0 : 0 ≤ r - z.1 := by linarith [hr.1, (abs_lt.1 hz1).2, min_le_left r (t - r)]
        have hr'h_t : r - z.1 + h ≤ t := by
          linarith [hr.2, (abs_lt.1 hz1).1, min_le_right r (t - r)]
        dsimp only [u, clampedTwoTimeFlow]
        rw [show (r, x) + h • (1, V r x) - z = (r - z.1 + h, (x - z.2) + h • V r x) from
              Prod.ext (by simp [sub_add_eq_add_sub]) (by simp [sub_add_eq_add_sub]),
            show (r, x) - z = (r - z.1, x - z.2) from rfl,
            clamp_eq ⟨by linarith, hr'h_t⟩, clamp_eq ⟨hr'0, by linarith⟩,
            ← caratheodoryTwoTimeFlow_cocycle hV hC hr'0 (by linarith) hr'h_t htT (x - z.2)]
        generalize hΦ : caratheodoryTwoTimeFlow hV hC = Φ
        have hcont_Φ : Continuous fun σ ↦ Φ (r - z.1) σ (x - z.2) :=
          hΦ ▸ cont_twoFlow_snd hV hC ⟨hr'0, by linarith⟩ (x - z.2)
        have hode : (x - z.2 + h • V r x) - Φ (r - z.1) (r - z.1 + h) (x - z.2) =
            ∫ σ in (r - z.1)..(r - z.1 + h), (V r x - V σ (Φ (r - z.1) σ (x - z.2))) := by
          rw [← hΦ, caratheodoryTwoTimeFlow_eq_add_intervalIntegral hV hC hr'0 (by linarith)
              (hr'h_t.trans htT) _, hΦ, intervalIntegral.integral_sub intervalIntegrable_const
              (intVComp hT.le hV hC hcont_Φ.continuousOn ⟨hr'0, by linarith⟩
                ⟨by linarith, hr'h_t.trans htT⟩),
            intervalIntegral.integral_const, add_sub_cancel_left]; abel
        have hint_n := intNormSubConst hV hC hr_Icc (by linarith) hr'0 (hr'h_t.trans htT) x x
        have hint_lhs : IntervalIntegrable (fun σ ↦ ‖V r x - V σ (Φ (r - z.1) σ (x - z.2))‖)
            volume (r - z.1) (r - z.1 + h) :=
          (intMeasBdd (C := 2 * C) ((measurable_const.sub (hv.comp
            (measurable_id.prodMk hcont_Φ.measurable))).norm) fun σ ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact norm_sub_ite_le hC hr_Icc x _ σ).congr_ae
            ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun σ hσ ↦ by
              rw [uIoc_of_le (by linarith)] at hσ
              have hσ_icc : σ ∈ Icc (0 : ℝ) T := ⟨by linarith [hσ.1], by linarith [hσ.2, hr'h_t]⟩
              change ‖V r x - if σ ∈ Icc (0 : ℝ) T then V σ (Φ (r - z.1) σ (x - z.2)) else 0‖ = _
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ_icc h]))
        have hint_bd : ‖∫ σ in (r - z.1)..(r - z.1 + h),
            (V r x - V σ (Φ (r - z.1) σ (x - z.2)))‖ ≤ a₀ + J z.1 := by
          refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
            ((intervalIntegral.integral_mono_on (by linarith) hint_lhs
              (intervalIntegrable_const.add hint_n) fun σ hσ ↦ ?_).trans_eq (by
                rw [intervalIntegral.integral_add intervalIntegrable_const hint_n,
                  intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
                refine congrArg (a₀ + ·) (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
                rw [uIcc_of_le (by linarith)] at hτ; dsimp only [f0]
                rw [ite_eq_left_iff.mpr fun h ↦
                  absurd ⟨by linarith [hτ.1], by linarith [hτ.2, hr'h_t]⟩ h]))
          have hσ_Icc : σ ∈ Icc (0 : ℝ) T := ⟨by linarith [hσ.1], by linarith [hσ.2, hr'h_t]⟩
          have hl1 : ‖V σ x - V σ (x - z.2)‖ ≤ L * RE := by
            simpa [dist_eq_norm] using ((lipConst_spec hV σ hσ_Icc).dist_le_mul x (x - z.2)).trans
              (mul_le_mul_of_nonneg_left (by simpa using hz2.le) hL0)
          have hd_σ : ‖(x - z.2) - Φ (r - z.1) σ (x - z.2)‖ ≤ C * h := by
            rw [norm_sub_rev, ← hΦ]; exact (norm_caratheodoryTwoTimeFlow_sub_le hV hC
              (boundConst_spec hC) hr'0 hσ.1 (hσ.2.trans (hr'h_t.trans htT)) _).trans
              (mul_le_mul_of_nonneg_left (by linarith [hσ.2]) hC0)
          have hl2 : ‖V σ (x - z.2) - V σ (Φ (r - z.1) σ (x - z.2))‖ ≤ L * (C * h) := by
            simpa [dist_eq_norm] using ((lipConst_spec hV σ hσ_Icc).dist_le_mul (x - z.2) _).trans
              (mul_le_mul_of_nonneg_left hd_σ hL0)
          linarith [norm_sub_le_norm_sub_add_norm_sub (V r x) (V σ x)
            (V σ (Φ (r - z.1) σ (x - z.2))), norm_sub_le_norm_sub_add_norm_sub (V σ x)
            (V σ (x - z.2)) (V σ (Φ (r - z.1) σ (x - z.2)))]
        rw [← Real.dist_eq, mul_assoc]; refine (hψ_lip.dist_le_mul _ _).trans
          (mul_le_mul_of_nonneg_left ?_ hKψ0); rw [dist_eq_norm, ← hΦ]
        refine (norm_caratheodoryTwoTimeFlow_sub_flow_le hV hC (lipConst_spec hV)
          (by linarith) hr'h_t htT _ _).trans (mul_le_mul (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (by linarith) hL0)) (by rwa [hΦ, hode]) (norm_nonneg _)
            (Real.exp_nonneg _))
      · simp only [Function.mem_support, ne_eq, not_not] at hz; simp [hz]
    rw [show w = mollifiedTwoTimeFlow hV hC ψ t n k from rfl, mollifiedTwoTimeFlow,
      conv_sub_eq hφ_csupp hφ_cd.continuous hu_lip.continuous]
    refine (mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le
      (f := fun z ↦ spaceTimeBump n k z * (u ((r, x) + h • (1, V r x) - z) - u ((r, x) - z)))
      (hF₁_int.mul_prod hbe_int) (Eventually.of_forall hpt)).trans_eq (by
        rw [integral_prod_mul, (bumpE (d := d) n).integral_normed (μ := Measure.addHaar), mul_one]))
      (inv_nonneg.2 hh0.le)).trans_eq ?_
    rw [← integral_const_mul (hj j)⁻¹]
    have hsplit (τ : ℝ) : (hj j)⁻¹ * F₁ τ = Kψ * Real.exp (L * T) * (bRN k τ *
        (L * RE + L * C * hj j) + bRN k τ * (0 + (hj j)⁻¹ * J τ)) := by
      dsimp only [F₁, a₀, h]; field_simp [(hhj_pos j).ne']; ring
    simp_rw [hsplit, integral_const_mul]
    rw [integral_add (hbr_int.mul_const _) (hint_w le_rfl (inv_nonneg.2 hh0.le)),
      integral_mul_const, (bumpR k).integral_normed (μ := volume), one_mul]
    simp only [zero_add]; rfl
  have hwin : Tendsto (fun j ↦ ∫ τ, bRN k τ *
      ((hj j)⁻¹ * ∫ σ in (r - τ)..(r - τ + hj j), f0 σ)) atTop
      (𝓝 (∫ τ, bRN k τ * f0 (r - τ))) :=
    tendsto_integral_of_dominated_convergence (fun τ ↦ bRN k τ * (2 * C))
      (fun j ↦ ((bumpR k).continuous_normed.mul (continuous_const.mul
        (cont_intWindow hf0_meas hf0_nbdd r (hj j)))).aestronglyMeasurable)
      (hbr_int.mul_const _) (fun j ↦ Eventually.of_forall fun τ ↦ by
        obtain ⟨hnn, hb⟩ := intWindow_bd hf0_nn hf0_le r (hhj_pos j).le τ
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((bumpR k).nonneg_normed τ),
          abs_of_nonneg (mul_nonneg (inv_nonneg.2 (hhj_pos j).le) hnn)]
        refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hb
          (inv_nonneg.2 (hhj_pos j).le)).trans_eq ?_) ((bumpR k).nonneg_normed τ)
        rw [mul_comm (2 * C), ← mul_assoc, inv_mul_cancel₀ (hhj_pos j).ne', one_mul])
      (by filter_upwards [(Measure.measurePreserving_sub_left volume r).quasiMeasurePreserving.ae
            (ae_tendsto_right_of_bdd hf0_meas hf0_nbdd)] with τ hτ
          exact tendsto_const_nhds.mul (hτ.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
              _ hj0 (Eventually.of_forall hhj_pos))))
  refine (le_of_tendsto_of_tendsto' (tendsto_dirDeriv_abs
    (moll_cd hV hC ht0 htT hKψ0 hψ_lip n k) (r, x) (1, V r x) hhj_pos hj0) (by
    simpa using tendsto_const_nhds.mul ((tendsto_const_nhds.add (tendsto_const_nhds.mul hj0)).add
      hwin)) hstep).trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity))
  let Rk := (bumpR k).rOut; have hint_τ := intMeasBdd (a := -Rk) (b := Rk) (C := 2 * C)
    (hf0_meas.comp (measurable_const.sub measurable_id)) fun τ ↦ hf0_nbdd (r - τ)
  have heq_set : (∫ τ, bRN k τ * f0 (r - τ)) = ∫ τ in (-Rk)..Rk, bRN k τ * f0 (r - τ) := by
    rw [intervalIntegral.integral_of_le (by linarith [(bumpR k).rOut_pos]),
      (MeasureTheory.integral_Icc_eq_integral_Ioc (μ := volume)).symm]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ by_contra fun hne ↦ hτ (by
      simp only [mul_eq_zero, not_or] at hne
      have h1 : τ ∈ ball (0 : ℝ) Rk := ((bumpR k).support_normed_eq (μ := volume)) ▸ hne.1
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at h1; exact abs_le.1 h1.le)).symm
  rw [heq_set]; exact (intervalIntegral.integral_mono_on (by linarith [(bumpR k).rOut_pos])
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [(bumpR k).rOut_pos])).2
      (hint_τ.1.bdd_mul ((bumpR k).continuous_normed.aestronglyMeasurable)
        (Eventually.of_forall fun τ ↦ by
          rw [Real.norm_of_nonneg ((bumpR k).nonneg_normed τ)]; exact bumpR_normed_le k τ)))
    (hint_τ.const_mul _) fun τ _ ↦ mul_le_mul_of_nonneg_right (bumpR_normed_le k τ)
      (norm_nonneg _)).trans_eq (intervalIntegral.integral_const_mul _ _)

private lemma tendsto_moll_k {d : ℕ} {V : VF d} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T) {t : ℝ} (ht0 : 0 < t)
    (htT : t ≤ T) {ψ : Vec d → ℝ} {Kψ : ℝ} (hKψ0 : 0 ≤ Kψ)
    (hψ_lip : LipschitzWith ⟨Kψ, hKψ0⟩ ψ) {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) (n : ℕ) (P : Prob d)
    (r₀ : ℝ) :
    Tendsto (fun k ↦ ∫ x, mollifiedTwoTimeFlow hV hC ψ t n k (r₀, x) ∂(P : Meas d))
      atTop (𝓝 (∫ x, mollifyE n (fun y ↦ clampedTwoTimeFlow hV hC ψ t (r₀, y)) x
        ∂(P : Meas d))) := by
  let u := clampedTwoTimeFlow hV hC ψ t; have hu_lip := clamped_lip hV hC ht0 htT hKψ0 hψ_lip
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun k ↦ ((moll_cd hV hC ht0 htT hKψ0 hψ_lip n k).continuous.comp
      (Continuous.prodMk_right r₀)).aestronglyMeasurable) (integrable_const M)
    (fun k ↦ Eventually.of_forall fun _ ↦ moll_bd hV hC ψ hM t n k _)
    (Eventually.of_forall fun x ↦ ?_)
  let g : ℝ → ℝ := fun s ↦ mollifyE n (fun y ↦ u (s, y)) x
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun s₀ ↦
    tendsto_integral_filter_of_dominated_convergence (fun y ↦ bEN n y * M)
      (Eventually.of_forall fun s ↦ ((bumpE n).continuous_normed.mul (hu_lip.continuous.comp
        (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun y ↦ by
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul,
          Real.norm_of_nonneg ((bumpE (d := d) n).nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (hM _) ((bumpE (d := d) n).nonneg_normed y))
      (((bumpE n).continuous_normed.integrable_of_hasCompactSupport
        (bumpE n).hasCompactSupport_normed).mul_const M)
      (Eventually.of_forall fun y ↦ tendsto_const_nhds.mul
        ((hu_lip.continuous.comp (continuous_id.prodMk continuous_const)).tendsto s₀))
  have hconv_eq (k : ℕ) : mollifiedTwoTimeFlow hV hC ψ t n k (r₀, x) =
      (bRN k ⋆[lsmulR, volume] g) r₀ := by
    obtain ⟨hφ_cd', _, hφ_csupp', hφ_nn', _⟩ := spaceTimeBump_props (d := d) n k
    dsimp only [mollifiedTwoTimeFlow, g, mollifyE, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, spaceTimeBump, mul_assoc]
    change ∫ z : ℝ × Vec d, bRN k z.1 * (bEN n z.2 * u (r₀ - z.1, x - z.2))
      ∂volume.prod Measure.addHaar = _
    rw [integral_prod (f := fun z : ℝ × Vec d ↦ bRN k z.1 * (bEN n z.2 * u (r₀ - z.1, x - z.2)))
      (((hφ_cd'.continuous.integrable_of_hasCompactSupport
        hφ_csupp').mul_const M).mono' (((bumpR k).continuous_normed.comp continuous_fst).mul
        (((bumpE n).continuous_normed.comp continuous_snd).mul (hu_lip.continuous.comp
          ((continuous_const.sub continuous_fst).prodMk
            (continuous_const.sub continuous_snd))))).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          dsimp only [spaceTimeBump]
          rw [norm_mul, norm_mul, Real.norm_of_nonneg ((bumpR k).nonneg_normed z.1),
            Real.norm_of_nonneg ((bumpE n).nonneg_normed z.2), ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hM _) (hφ_nn' z)))]
    exact integral_congr_ae (Eventually.of_forall fun τ ↦ by
      dsimp only; exact integral_const_mul (bRN k τ) _)
  simp_rw [hconv_eq]
  exact ContDiffBump.convolution_tendsto_right_of_continuous tendsto_bumpR_rOut hg_cont r₀

private lemma duhamel_spatial_diff_of_transport {d : ℕ} {V : VF d} {T : ℝ}
    (hT : 0 < T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {μ : ℝ → W2 d} (hμ_meas : Measurable fun t ↦ ((μ t : Prob d) : Meas d))
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) {ψ : Vec d → ℝ} {Kψ : ℝ} (hKψ0 : 0 ≤ Kψ)
    (hψ_lip : LipschitzWith ⟨Kψ, hKψ0⟩ ψ) {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) (n : ℕ)
    (hCE : ∀ k : ℕ,
      (∫ r in (0 : ℝ)..t, ∫ x, fderiv ℝ (mollifiedTwoTimeFlow hV hC ψ t n k) (r, x) (1, V r x)
        ∂((μ r : Prob d) : Meas d)) =
      (∫ x, mollifiedTwoTimeFlow hV hC ψ t n k (t, x) ∂((μ t : Prob d) : Meas d)) -
        ∫ x, mollifiedTwoTimeFlow hV hC ψ t n k (0, x) ∂((μ 0 : Prob d) : Meas d)) :
    |(∫ x, mollifyE n (fun x ↦ clampedTwoTimeFlow hV hC ψ t (t, x)) x ∂(μ t : Prob d)) -
      ∫ x, mollifyE n (fun x ↦ clampedTwoTimeFlow hV hC ψ t (0, x)) x ∂(μ 0 : Prob d)| ≤
      Kψ * Real.exp (lipConst hV * T) * ((lipConst hV) * (bumpE (d := d) n).rOut) * t := by
  let w (k : ℕ) := mollifiedTwoTimeFlow hV hC ψ t n k
  let L : ℝ := lipConst hV; let C : ℝ := boundConst hC
  have hL0 : 0 ≤ L := (lipConst hV).coe_nonneg; have hC0 : 0 ≤ C := boundConst_nonneg hC
  let Lu : ℝ := Kψ * (Real.exp (L * T) * (C + 1))
  let ν : ℝ → FiniteMeasure (Vec d) := fun r ↦ (μ r : Prob d).toFiniteMeasure
  have hν_app (r : ℝ) : (ν r : Meas d) = ((μ r : Prob d) : Meas d) :=
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure _
  have hν_prob (r : ℝ) : IsProbabilityMeasure (ν r : Meas d) := by rw [hν_app]; infer_instance
  have hdom_x {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (k : ℕ) (x : Vec d) :
      |fderiv ℝ (w k) (r, x) (1, V r x)| ≤ Lu * (1 + C) := by
    rw [← Real.norm_eq_abs]; refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (moll_fderiv_le hV hC ht0 htT hKψ0 hψ_lip n k (r, x)) ?_ (norm_nonneg _) (by positivity))
    rw [Prod.norm_def, Real.norm_of_nonneg zero_le_one]
    exact max_le (by linarith) ((boundConst_spec hC r hr x).trans (by linarith))
  let G (k : ℕ) (r : ℝ) (x : Vec d) : ℝ :=
    if (bumpR k).rOut < min r (t - r) then Kψ * Real.exp (L * T) * (L * (bumpE (d := d) n).rOut +
      ((bumpR k).rOut)⁻¹ * ∫ σ in (-(bumpR k).rOut)..(bumpR k).rOut,
        ‖(if r ∈ Icc (0 : ℝ) T then V r x else 0) -
          if r - σ ∈ Icc (0 : ℝ) T then V (r - σ) x else 0‖)
    else Lu * (1 + C)
  let M_G : ℝ :=
    Kψ * Real.exp (L * T) * (L * (bumpE (d := d) n).rOut + 4 * C) + Lu * (1 + C)
  have hG_meas (k : ℕ) : Measurable (uncurry (G k)) := by
    dsimp only [G]
    have hRk_le : -(bumpR k).rOut ≤ (bumpR k).rOut := by linarith [(bumpR k).rOut_pos]
    have hv_ite := measurable_uncurry_ite_Icc_of_isCaratheodoryUniformLip hV
    have hI : Measurable fun p : ℝ × Vec d ↦
        ∫ σ in (-(bumpR k).rOut)..(bumpR k).rOut,
          ‖(if p.1 ∈ Icc (0 : ℝ) T then V p.1 p.2 else 0) -
            if p.1 - σ ∈ Icc (0 : ℝ) T then V (p.1 - σ) p.2 else 0‖ := by
      simp_rw [intervalIntegral.integral_of_le hRk_le]
      exact (((hv_ite.comp measurable_fst).sub
        (hv_ite.comp (((measurable_fst.comp measurable_fst).sub measurable_snd).prodMk
          (measurable_snd.comp measurable_fst)))).norm
        |>.stronglyMeasurable.integral_prod_right'.measurable)
    exact (measurable_const.mul (measurable_const.add (measurable_const.mul hI))).ite
      (measurableSet_lt measurable_const (measurable_fst.min (measurable_const.sub measurable_fst)))
      measurable_const
  have hG_bdd {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) t) (k : ℕ) (x : Vec d) :
      0 ≤ G k r x ∧ G k r x ≤ M_G := by
    have hrE := (bumpE (d := d) n).rOut_pos.le; have hRk := (bumpR k).rOut_pos
    have hpe : 0 ≤ Kψ * Real.exp (L * T) := mul_nonneg hKψ0 (Real.exp_nonneg _)
    have hr_Icc : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le.trans htT⟩
    dsimp only [G, M_G]; simp only [hr_Icc, ↓reduceIte]; split_ifs with hk
    · have hnn : 0 ≤ ∫ σ in (-(bumpR k).rOut)..(bumpR k).rOut,
          ‖V r x - if r - σ ∈ Icc 0 T then V (r - σ) x else 0‖ :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
      have h1 := normIntBdd (f := fun σ ↦ ‖V r x - if r - σ ∈ Icc 0 T then V (r - σ) x else 0‖)
        (a := -(bumpR k).rOut) (b := (bumpR k).rOut) (by linarith) fun σ _ ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact norm_sub_ite_le hC hr_Icc x x (r - σ)
      rw [Real.norm_of_nonneg hnn] at h1
      have hle : ((bumpR k).rOut)⁻¹ * ∫ σ in (-(bumpR k).rOut)..(bumpR k).rOut,
          ‖V r x - if r - σ ∈ Icc 0 T then V (r - σ) x else 0‖ ≤ 4 * C := by
        rw [inv_mul_le_iff₀ hRk]; nlinarith
      exact ⟨mul_nonneg hpe (add_nonneg (mul_nonneg hL0 hrE)
        (mul_nonneg (inv_nonneg.2 hRk.le) hnn)),
        (mul_le_mul_of_nonneg_left (add_le_add_right hle _) hpe).trans
          (le_add_of_nonneg_right (by positivity))⟩
    · exact ⟨by positivity, by
        have := mul_nonneg hpe (by nlinarith : 0 ≤ L * (bumpE (d := d) n).rOut + 4 * C); linarith⟩
  have hIoc_oo : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) t), r ∈ Ioo (0 : ℝ) t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton t)]
      with r hr hroc; exact ⟨hroc.1, lt_of_le_of_ne hroc.2 (mem_compl_singleton_iff.1 hr)⟩
  have hG_int_x {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) t) (k : ℕ) :
      Integrable (fun x ↦ G k r x) (ν r : Meas d) :=
    (integrable_const M_G).mono' (hG_meas k).of_uncurry_left.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hG_bdd hr k x).1]; exact (hG_bdd hr k x).2)
  have hG_outer_bdd (k : ℕ) :
      ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) t), ‖∫ x, G k r x ∂(ν r : Meas d)‖ ≤ M_G := by
    filter_upwards [hIoc_oo] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ (hG_bdd hr k x).1)]
    exact (integral_mono (hG_int_x hr k) (integrable_const _) fun x ↦ (hG_bdd hr k x).2).trans_eq
      (by simp)
  have hG_outer_int (k : ℕ) : IntegrableOn (fun r ↦ ∫ x, G k r x ∂(ν r : Meas d)) (Ioc (0 : ℝ) t) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).mono' (by
      simpa only [hν_app] using (hG_meas k).stronglyMeasurable.aestronglyMeasurable_integral_measure
        hμ_meas (Eventually.of_forall fun _ ↦ measure_ne_top _ _)) (hG_outer_bdd k)
  refine le_of_tendsto_of_tendsto' (((tendsto_moll_k hV hC ht0 htT hKψ0 hψ_lip hM n (μ t) t).sub
      (tendsto_moll_k hV hC ht0 htT hKψ0 hψ_lip hM n (μ 0) 0)).abs)
    (by
      rw [show Kψ * Real.exp (L * T) * (L * (bumpE (d := d) n).rOut) * t =
        ∫ _ in Ioc (0 : ℝ) t, Kψ * Real.exp (L * T) * (L * (bumpE (d := d) n).rOut) by
          simp [ht0.le, mul_comm]]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_G)
        (fun k ↦ (hG_outer_int k).aestronglyMeasurable)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hG_outer_bdd ?_
      have hleb_Ioc : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) t), ∀ x : Vec d, Tendsto
          (fun h : ℝ ↦ h⁻¹ * ∫ σ in (r - h)..(r + h), ‖V r x - V σ x‖) (𝓝[>] 0) (𝓝 0) := by
        rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards
          [(ae_restrict_iff' measurableSet_Ioo).1 (ae_two_sided_zero hV hC),
           compl_mem_ae_iff.2 (measure_singleton t)] with r hr hrt hroc
        exact hr (Ioo_subset_Ioo_right htT ⟨hroc.1, lt_of_le_of_ne hroc.2 hrt⟩)
      filter_upwards [hIoc_oo, hleb_Ioc] with r hr hr_leb
      suffices Tendsto (fun k ↦ ∫ x, G k r x ∂(ν r : Meas d)) atTop
          (𝓝 (∫ _ : Vec d, Kψ * Real.exp (L * T) * (L * (bumpE (d := d) n).rOut)
            ∂(ν r : Meas d))) by simpa using this
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_G)
        (fun k ↦ (hG_meas k).of_uncurry_left.aestronglyMeasurable) (integrable_const M_G)
        (fun k ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hG_bdd hr k x).1]; exact (hG_bdd hr k x).2)
        (Eventually.of_forall fun x ↦ ?_)
      have h2 := (tendsto_const_nhds (x := Kψ * Real.exp (L * T))).mul
        ((tendsto_const_nhds (x := L * (bumpE (d := d) n).rOut)).add ((hr_leb x).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun k ↦ (bumpR k).rOut)
            tendsto_bumpR_rOut (Eventually.of_forall fun k ↦ (bumpR k).rOut_pos))))
      rw [add_zero] at h2; refine h2.congr' ?_
      filter_upwards [(Metric.tendsto_nhds.1 tendsto_bumpR_rOut (min r (t - r))
        (lt_min hr.1 (sub_pos.2 hr.2))).mono fun k hk ↦ by
          rwa [Real.dist_eq, sub_zero, abs_of_pos (bumpR k).rOut_pos] at hk] with k hk
      have hr_Icc : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le.trans htT⟩
      dsimp only [G]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      simp only [hr_Icc, ↓reduceIte]; congr 2
      rw [intervalIntegral.integral_comp_sub_left (E := ℝ) (fun σ ↦ ‖V r x -
        if σ ∈ Icc 0 T then V σ x else 0‖) r, sub_neg_eq_add]; dsimp only [Function.comp_apply]
      congr 1; refine intervalIntegral.integral_congr (E := ℝ) fun σ hσ ↦ ?_
      rw [uIcc_of_le (by linarith [(bumpR k).rOut_pos])] at hσ; have := lt_min_iff.1 hk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by linarith [hσ.1], by linarith [hσ.2, htT]⟩ h])
    fun k ↦ ?_
  rw [← hCE k]
  refine (intervalIntegral.abs_integral_le_integral_abs ht0.le).trans ?_
  rw [intervalIntegral.integral_of_le ht0.le]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) (hG_outer_int k) ?_
  filter_upwards [hIoc_oo] with r hr
  have hr_Icc : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le.trans htT⟩
  refine abs_integral_le_integral_abs.trans (integral_mono ((integrable_const (Lu * (1 + C))).mono'
    ((((moll_cd hV hC ht0 htT hKψ0 hψ_lip n k).continuous_fderiv
      one_ne_zero).comp (Continuous.prodMk_right r)).clm_apply
      (continuous_const.prodMk (lipConst_spec hV r hr_Icc).continuous)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hdom_x hr_Icc k x)).abs
    (hG_int_x hr k) fun x ↦ ?_)
  dsimp only [G]; split_ifs with hk
  · exact duhamel_fderiv_bd hT hV hC ht0 htT hKψ0 hψ_lip n k hr hk x
  · exact hdom_x hr_Icc k x

/-- Localized Duhamel identity: if `Vc` is bounded and agrees with `V` on `closedBall 0 (R₁ + 2)`
for all `r ∈ [0, t]`, and the `Vc`-flow from `closedBall 0 R₁`ᶜ exits `closedBall 0 M₀`, then every
weak solution `μ` for `V` integrates compactly supported `C¹` functions `ψ` (supported in
`closedBall 0 M₀`) via pullback along `caratheodoryFlow` of `Vc`. -/
theorem eq_integral_caratheodoryFlow_of_agree_on_ball {d : ℕ}
    {V Vc : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 < T) (hVc : IsCaratheodoryUniformLip Vc T) (hBc : IsUniformlyBoundedOn Vc T)
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    {μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hμ : IsWeakContinuitySolution V T μ₀ μ)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) {M₀ R₁ : ℝ}
    (hagree : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R₁ + 2 → Vc r x = V r x)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψ_out : ∀ y : EuclideanSpace ℝ (Fin d), M₀ < ‖y‖ → ψ y = 0)
    (hexit : ∀ s ∈ Icc (0 : ℝ) t, ∀ x : EuclideanSpace ℝ (Fin d), R₁ < ‖x‖ →
      M₀ < ‖caratheodoryTwoTimeFlow hVc hBc s t x‖) :
    ∫ x, ψ x ∂((μ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) =
      ∫ x, ψ (caratheodoryFlow hT.le hVc hBc t x)
        ∂((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨Kψ, hKψ⟩ :=
    (hψ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hψc.fderiv ℝ)
  have hKψ0 : 0 ≤ Kψ := (norm_nonneg _).trans (hKψ 0)
  have hψ_lip : LipschitzWith ⟨Kψ, hKψ0⟩ ψ := lipschitzWith_of_nnNorm_fderiv_le
    (hψ.differentiable one_ne_zero) fun x ↦ NNReal.coe_le_coe.1 (hKψ x)
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  let u := clampedTwoTimeFlow hVc hBc ψ t
  have hu_vanish : ∀ p : ℝ × Vec d, R₁ < ‖p.2‖ → u p = 0 := fun ⟨r', x'⟩ hx' ↦
    hψ_out _ (hexit (max 0 (min t r')) (clamp_mem ht0.le r') x' hx')
  have hw_vanish (n k : ℕ) : ∀ p : ℝ × Vec d, R₁ + 2 < ‖p.2‖ →
      mollifiedTwoTimeFlow hVc hBc ψ t n k p = 0 := by
    intro ⟨r', x'⟩ hx'
    dsimp only [mollifiedTwoTimeFlow, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : ‖z.2‖ < 1
    · have hx'_sub : R₁ < ‖x' - z.2‖ := by
        have := norm_sub_norm_le x' z.2; change R₁ + 2 < ‖x'‖ at hx'; linarith
      have hu0 : u ((r', x') - z) = 0 := hu_vanish (r' - z.1, x' - z.2) hx'_sub
      simp only [u] at hu0; simp [hu0]
    · push Not at hz
      have hb_out : (bumpE (d := d) n).rOut ≤ 1 := by
        rw [bumpE, ContDiffBump.rOut_shrinking]
        exact div_le_self zero_le_one (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      have hbe0 : bEN n z.2 = 0 := by
        by_contra hne
        have hz_mem : z.2 ∈ ball (0 : Vec d) (bumpE (d := d) n).rOut :=
          ((bumpE (d := d) n).support_normed_eq (μ := Measure.addHaar)) ▸ hne
        rw [mem_ball_zero_iff] at hz_mem; linarith [hb_out.trans hz]
      simp [spaceTimeBump, hbe0]
  have hDf_eq (n k : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (x : Vec d) :
      fderiv ℝ (mollifiedTwoTimeFlow hVc hBc ψ t n k) (r, x) (1, Vc r x) =
        fderiv ℝ (mollifiedTwoTimeFlow hVc hBc ψ t n k) (r, x) (1, V r x) := by
    by_cases hx : ‖x‖ ≤ R₁ + 2
    · rw [hagree r hr x hx]
    · push Not at hx
      have hev : mollifiedTwoTimeFlow hVc hBc ψ t n k =ᶠ[𝓝 (r, x)] 0 :=
        Filter.eventually_of_mem
          ((isOpen_lt continuous_const continuous_snd.norm).mem_nhds hx)
          fun p hp ↦ hw_vanish n k p hp
      have hdf0 : fderiv ℝ (mollifiedTwoTimeFlow hVc hBc ψ t n k) (r, x) = 0 := by
        simpa using hev.fderiv_eq
      simp [hdf0]
  have h0 : Tendsto (fun n ↦ Kψ * Real.exp (lipConst hVc * T) *
      ((lipConst hVc) * (bumpE (d := d) n).rOut) * t) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = Kψ * Real.exp (lipConst hVc * T) * ((lipConst hVc) * 0) * t by ring]
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (ContDiffBump.tendsto_rOut_shrinking (c := (0 : Vec d)) one_pos))).mul tendsto_const_nhds
  have hlim_u (r₀ : ℝ) := integral_mollifyE_tendsto (μ r₀)
    ((clamped_lip hVc hBc ht0 htT hKψ0 hψ_lip).continuous.comp (Continuous.prodMk_right r₀))
    (fun _ ↦ hM _) continuous_id
  have hduhamel (n : ℕ) :
      |(∫ x, mollifyE n (fun x ↦ u (t, x)) x ∂(μ t : Prob d)) -
        ∫ x, mollifyE n (fun x ↦ u (0, x)) x ∂(μ 0 : Prob d)| ≤
        Kψ * Real.exp (lipConst hVc * T) * ((lipConst hVc) * (bumpE (d := d) n).rOut) * t := by
    refine duhamel_spatial_diff_of_transport hT hVc hBc hμ.2.1.measurable ht0 htT hKψ0 hψ_lip hM
      n fun k ↦ ?_
    let ν : ℝ → FiniteMeasure (Vec d) := fun r ↦ (μ r : Prob d).toFiniteMeasure
    have hν_app (r : ℝ) : (ν r : Meas d) = ((μ r : Prob d) : Meas d) :=
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure _
    have hc_ν : MeasureTheory.IsContinuityEquationWithSource (fun r ↦ (ν r : Meas d))
        (fun r x ↦ if r ∈ Icc (0 : ℝ) T then V r x else 0) 0 0 T := by
      simpa only [hν_app] using MeasureTheory.isContinuityEquationWithSource_zero_iff.2 hμ.2.1
    have heq_fderiv := hc_ν.intervalIntegral_integral_fderiv_eq_sub
      ((ProbabilityMeasure.toFiniteMeasure_continuous.comp
        TauCeti.WassersteinSpace.continuous_toProbabilityMeasure).comp_continuousOn hμ.1)
      (moll_cd hVc hBc ht0 htT hKψ0 hψ_lip n k) (moll_bd hVc hBc ψ hM t n k)
      (moll_fderiv_le hVc hBc ht0 htT hKψ0 hψ_lip n k) (left_mem_Icc.2 hT.le) ⟨ht0.le, htT⟩
    simp only [Pi.zero_apply, integral_zero_measure, intervalIntegral.integral_zero, add_zero,
      hν_app] at heq_fderiv
    rw [← heq_fderiv]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht0.le] at hr
    have hr_Icc : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans htT⟩
    simp only [hr_Icc, ↓reduceIte]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ hDf_eq n k hr_Icc x)
  have heq_u : ∫ x, u (t, x) ∂(μ t : Prob d) = ∫ x, u (0, x) ∂(μ 0 : Prob d) :=
    sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_tendsto_of_tendsto'
      ((hlim_u t).sub (hlim_u 0)).abs h0 hduhamel))
  have hut (x : Vec d) : u (t, x) = ψ x := by simp [u, clampedTwoTimeFlow, ht0.le]
  have hu0 (x : Vec d) : u (0, x) = ψ (caratheodoryFlow hT.le hVc hBc t x) := by
    simp [u, clampedTwoTimeFlow, ht0.le, caratheodoryTwoTimeFlow_zero hT.le hVc hBc t]
  simpa [hut, hu0, hμ.2.2] using heq_u

/-- Uniqueness of weak continuity-equation solutions in $\mathcal{P}_2(\mathbb{R}^d)$ for
uniformly spatially Lipschitz, uniformly bounded Carathéodory vector fields. -/
theorem eq_caratheodoryMeasureCurve_of_isWeakContinuitySolution {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 < T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    {μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hμ : IsWeakContinuitySolution V T μ₀ μ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    μ t = caratheodoryMeasureCurve hT.le hV hC μ₀ t := by
  refine TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [hμ.2.2, caratheodoryMeasureCurve_coe,
      show caratheodoryFlow hT.le hV hC 0 = id from funext (caratheodoryFlow_zero hT.le hV hC),
      Measure.map_id]
  · have hfc := (lipschitzWith_caratheodoryFlow hT.le hV hC (lipConst_spec hV) t).continuous
    let bumpB : ℕ → ContDiffBump (0 : Vec d) :=
      fun m ↦ ⟨(m : ℝ) + 1, (m : ℝ) + 2, by positivity, by linarith⟩
    have hball_tend (P : Prob d) {g : Vec d → ℝ} (hgc : Continuous g) {M : ℝ} (hgb : ∀ x, ‖g x‖ ≤ M)
        {Tmap : Vec d → Vec d} (hTm : Continuous Tmap) :
        Tendsto (fun m ↦ ∫ x, ((bumpB m : Vec d → ℝ) * g) (Tmap x) ∂(P : Meas d))
          atTop (𝓝 (∫ x, g (Tmap x) ∂(P : Meas d))) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ M)
        (fun m ↦ (((bumpB m).continuous.mul hgc).comp hTm).aestronglyMeasurable)
        (integrable_const _) (fun m ↦ Eventually.of_forall fun x ↦ by
          simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
          have h1 : |bumpB m (Tmap x)| ≤ 1 :=
            (abs_of_nonneg (bumpB m).nonneg).trans_le (bumpB m).le_one
          have h2 := hgb (Tmap x); rw [Real.norm_eq_abs] at h2
          nlinarith [abs_nonneg (bumpB m (Tmap x)), abs_nonneg (g (Tmap x))])
        (Eventually.of_forall fun x ↦ by
          obtain ⟨m₀, hm₀⟩ := exists_nat_gt ‖Tmap x‖; refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop m₀] with m hm
          have hm' : Tmap x ∈ closedBall (0 : Vec d) (bumpB m).rIn := by
            rw [mem_closedBall_zero_iff]; have : (m₀ : ℝ) ≤ m := Nat.cast_le.2 hm
            dsimp only [bumpB]; linarith
          simp [(bumpB m).one_of_mem_closedBall hm'])
    have hduh {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
        ∫ x, ψ x ∂((μ t : Prob d) : Meas d) = ∫ x, ψ (caratheodoryFlow hT.le hV hC t x)
            ∂((μ₀ : Prob d) : Meas d) := by
      obtain ⟨M₀', hM₀'⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : Vec d)
      let M₀ : ℝ := max M₀' (0 : ℝ)
      refine eq_integral_caratheodoryFlow_of_agree_on_ball hT hV hC hμ ht0 ht.2
        (M₀ := M₀) (R₁ := M₀ + boundConst hC * T) (fun _ _ _ _ ↦ rfl) hψ hψc
        (fun y hy ↦ image_eq_zero_of_notMem_tsupport fun hys ↦
          not_le_of_gt hy ((mem_closedBall_zero_iff.1 (hM₀' hys)).trans (le_max_left _ (0 : ℝ))))
        fun s hs x hx ↦ ?_
      have hdisp := norm_caratheodoryTwoTimeFlow_sub_le hV hC (boundConst_spec hC) hs.1 hs.2 ht.2 x
      have htri := norm_le_insert' x (caratheodoryTwoTimeFlow hV hC s t x)
      rw [norm_sub_rev x _] at htri
      have hct : boundConst hC * (t - s) ≤ boundConst hC * T :=
        mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) (boundConst_nonneg hC)
      linarith
    have hfin : (μ t : Prob d).toFiniteMeasure =
        (caratheodoryMeasureCurve hT.le hV hC μ₀ t : Prob d).toFiniteMeasure := by
      refine MeasureTheory.FiniteMeasure.ext_of_forall_integral_eq fun f ↦ ?_
      have hm_cd (n : ℕ) : ContDiff ℝ 1 (mollifyE n f) :=
        (bumpE n).hasCompactSupport_normed.contDiff_convolution_left (lsmulR)
          (bumpE n).contDiff_normed f.continuous.locallyIntegrable
      have hm_bd (n : ℕ) (x : Vec d) : ‖mollifyE n f x‖ ≤ ‖f‖ :=
        (bumpE n).norm_normed_convolution_le (μ := Measure.addHaar) f.norm_coe_le_norm x
      have hg_eq (n : ℕ) : ∫ x, mollifyE n f x ∂(μ t : Prob d) =
          ∫ x, mollifyE n f (caratheodoryFlow hT.le hV hC t x) ∂(μ₀ : Prob d) :=
        tendsto_nhds_unique (hball_tend (μ t) (hm_cd n).continuous (hm_bd n) continuous_id)
          ((hball_tend μ₀ (hm_cd n).continuous (hm_bd n) hfc).congr'
            (Eventually.of_forall fun m ↦ (hduh (((bumpB m).contDiff (n := 1)).mul (hm_cd n))
              ((bumpB m).hasCompactSupport.mul_right)).symm))
      have heq_f : ∫ x, f x ∂(μ t : Prob d) =
          ∫ x, f (caratheodoryFlow hT.le hV hC t x) ∂(μ₀ : Prob d) :=
        tendsto_nhds_unique (integral_mollifyE_tendsto (μ t) f.continuous f.norm_coe_le_norm
            continuous_id)
          ((integral_mollifyE_tendsto μ₀ f.continuous f.norm_coe_le_norm hfc).congr'
            (Eventually.of_forall fun n ↦ (hg_eq n).symm))
      simp only [ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        caratheodoryMeasureCurve_coe]
      rw [heq_f, integral_map hfc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    exact congrArg (fun ν : FiniteMeasure (Vec d) ↦ (ν : Meas d)) hfin

end ContinuityEquationPushforward

end Papers.arxiv_2205_09241
