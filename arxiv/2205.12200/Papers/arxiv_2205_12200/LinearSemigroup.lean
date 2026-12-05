module

public import Papers.arxiv_2205_12200.LinearOperator

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Multiplier Identity, Boundary-Trace Regularity, and Kato Smoothing for the Kawahara Semigroup

Exact `x u` multiplier identity, classical `H⁵_α(I)` semigroup orbits, continuous extensions of
the left-endpoint second-derivative trace `u_{xx}(0, ·) ∈ L²(0, T)` and the `H²`-valued orbit
`S(·) u₀ ∈ L²(0, T; H²_α(I))` to arbitrary initial data `u₀ ∈ L²(I)`, exact energy identity, and
dispersive Kato smoothing bounds for the linear Kawahara contraction semigroup `{S(t)}_{t ≥ 0}`,
following Roberto de A. Capistrano-Filho and Isadora Maria de Jesus, *Massera's theorems for a
higher order dispersive system* (`arXiv:2205.12200v1`, *Acta Applicandae Mathematicae* 185, 5
(2023)).

## Main declarations

* `kawaharaOp_inner_mul_x`: exact spatial multiplier identity
  `2 ∫_0^1 x u (A u) dx = -3 ‖u_x‖_{L²(I)}² - 5 ‖u_{xx}‖_{L²(I)}² + α² u_{xx}(0)²` on `H⁵_α(I)`.
* `hk5ToHk2L`, `classicalOrbit`, `classicalOrbitH2`: continuous `H⁵_α(I)` and `H²_α(I)` orbits for
  classical initial data via `kawaharaResolventOne`.
* `boundaryTraceZeroXX`, `boundaryTraceZeroXX_of_domain`, `energy_identity_l2`,
  `boundaryTraceZeroXX_restrict`, `boundaryTraceZeroXX_shift`: continuous linear extension of
  `u₀ ↦ u_{xx}(0, ·) ∈ L²(0, T)` to all `u₀ ∈ L²(I)`, exact energy-dissipation identity, and
  interval restriction / semigroup shift compatibility.
* `orbitL2H2`, `orbitL2H2_of_domain`, `orbitL2H2_mem_hkAlphaSubmodule_ae`,
  `valueHkL_orbitL2H2_ae`: continuous linear extension of `u₀ ↦ S(·) u₀ ∈ L²(0, T; H²(I))` to all
  `u₀ ∈ L²(I)`, taking values almost everywhere in `H²_α(I)` and lifting `S(t) u₀`.
* `proposition_2_2_contraction`, `proposition_2_2_boundary_trace`,
  `proposition_2_2_boundary_trace_integral`, `proposition_2_2_boundary_trace_of_domain`,
  `proposition_2_2_h2_integrability`, `proposition_2_2_h2_integrability_of_domain`: contraction,
  boundary-trace `L²(0, T)` bound, and `L²(0, T; H²(I))` Kato smoothing estimate.

## Source correspondence

* Section 2.1, Proposition 2.2 (`main.tex` L266–301): `kawaharaOp_inner_mul_x`,
  `boundaryTraceZeroXX`, `energy_identity_l2`,
  `orbitL2H2`, `proposition_2_2_contraction`, `proposition_2_2_boundary_trace`,
  `proposition_2_2_h2_integrability`.

## Formalization Notes

None in this module. All results are proved under standard Lean axioms.
-/

public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace ContDiff Interval

namespace Papers.arxiv_2205_12200

/-! ### 1. Exact `x u` spatial multiplier identity on `H⁵_α(I)` -/

private lemma inner_l2Space_eq_setIntegral' (f g : L2Space) :
    ⟪f, g⟫_ℝ = ∫ x in (unitIntervalOpen : Set ℝ), f x * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])

private lemma norm_sq_l2Space_eq_setIntegral' (f : L2Space) :
    ‖f‖ ^ 2 = ∫ x in (unitIntervalOpen : Set ℝ), (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_l2Space_eq_setIntegral']
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

private lemma memLp_mul_x_l2Space (f : L2Space) :
    MemLp (fun x : ℝ ↦ x * (f : ℝ → ℝ) x) 2 (volume.restrict (unitIntervalOpen : Set ℝ)) := by
  have hx : MemLp (fun x : ℝ ↦ x) ∞ (volume.restrict (unitIntervalOpen : Set ℝ)) :=
    memLp_top_of_bound aestronglyMeasurable_id 1 <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2.le
  exact MemLp.mul (p := ∞) (q := 2) (r := 2) hx (Lp.memLp f)

private def mulXL2 : L2Space →L[ℝ] L2Space :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_mul_x_l2Space f).toLp (fun x ↦ x * (f : ℝ → ℝ) x)
      map_add' := fun f g ↦ by
        apply Lp.ext_iff.mpr
        filter_upwards [(memLp_mul_x_l2Space (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_x_l2Space f).toLp _) ((memLp_mul_x_l2Space g).toLp _),
          (memLp_mul_x_l2Space f).coeFn_toLp, (memLp_mul_x_l2Space g).coeFn_toLp,
          Lp.coeFn_add f g] with x hfg hadd hf hg hfg_in
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg_in, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext_iff.mpr
        filter_upwards [(memLp_mul_x_l2Space (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_x_l2Space f).toLp _),
          (memLp_mul_x_l2Space f).coeFn_toLp, Lp.coeFn_smul c f] with x hcf hsm hf hcf_in
        rw [RingHom.id_apply, hcf, hsm, Pi.smul_apply, smul_eq_mul, hf, hcf_in,
          Pi.smul_apply, smul_eq_mul]
        ring }
    1
    (fun f ↦ by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      change ‖(memLp_mul_x_l2Space f).toLp _‖ ^ 2 ≤ (1 * ‖f‖) ^ 2
      rw [one_mul, (memLp_mul_x_l2Space f).norm_toLp_sq, ← Lp.integral_norm_sq_eq_norm_sq f]
      refine integral_mono_ae ((memLp_mul_x_l2Space f).integrable_norm_pow two_ne_zero)
        ((Lp.memLp f).integrable_norm_pow two_ne_zero) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos hx.1, mul_pow]
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      exact mul_le_of_le_one_left (sq_nonneg _) hx2)

private lemma mulXL2_ae (f : L2Space) :
    (mulXL2 f : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
      fun x ↦ x * (f : ℝ → ℝ) x :=
  (memLp_mul_x_l2Space f).coeFn_toLp

private lemma inner_mulXL2_eq (f g : L2Space) :
    ⟪mulXL2 f, g⟫_ℝ = ∫ x in (unitIntervalOpen : Set ℝ), x * f x * g x := by
  rw [inner_l2Space_eq_setIntegral']
  refine integral_congr_ae ?_
  filter_upwards [mulXL2_ae f] with x hx
  rw [hx]

private lemma inner_mulXL2_symm (f g : L2Space) :
    ⟪mulXL2 f, g⟫_ℝ = ⟪f, mulXL2 g⟫_ℝ := by
  rw [real_inner_comm (mulXL2 g) f, inner_mulXL2_eq, inner_mulXL2_eq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

private lemma inner_mulXL2_self_bounds (f : L2Space) :
    0 ≤ ⟪mulXL2 f, f⟫_ℝ ∧ ⟪mulXL2 f, f⟫_ℝ ≤ ‖f‖ ^ 2 := by
  rw [inner_mulXL2_eq, norm_sq_l2Space_eq_setIntegral']
  refine ⟨setIntegral_nonneg measurableSet_Ioo fun x hx ↦ by
    nlinarith [hx.1, sq_nonneg (f x)], ?_⟩
  have hint1 : Integrable (fun x : ℝ ↦ x * f x * f x)
      (volume.restrict (unitIntervalOpen : Set ℝ)) := by
    have h := (memLp_mul_x_l2Space f).integrable_mul (Lp.memLp f)
    exact h.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hint2 : Integrable (fun x : ℝ ↦ (f x) ^ 2)
      (volume.restrict (unitIntervalOpen : Set ℝ)) := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp f).integrable_norm_pow two_ne_zero
  refine integral_mono_ae hint1 hint2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  nlinarith [hx.2, sq_nonneg (f x)]

/-- Exact `x u` spatial multiplier identity for the linear Kawahara operator on `H⁵_α(I)`. -/
theorem kawaharaOp_inner_mul_x {α : ℝ} {u : HkSpace 5} (hu : u ∈ hkAlphaSubmodule α 5) :
    2 * ∫ x in (unitIntervalOpen : Set ℝ), x * (valueHkL 5 u x) * (kawaharaDiffL u x) =
      -3 * ‖iteratedDerivLpL 1 5 (by decide) u‖ ^ 2 -
        5 * ‖iteratedDerivLpL 2 5 (by decide) u‖ ^ 2 +
        α ^ 2 * (traceZeroL 2 5 (by decide) u) ^ 2 := by
  obtain ⟨hu0, hu1, hu0', hu1', hu2⟩ :=
    (mem_hkAlphaSubmodule_of_three_le_of_le_five (by decide) le_rfl).mp hu
  have hsplit : ∫ x in (unitIntervalOpen : Set ℝ), x * (valueHkL 5 u x) * (kawaharaDiffL u x) =
      -(∫ x in (unitIntervalOpen : Set ℝ),
          x * (iteratedDerivLpL 3 5 (by decide) u x) * (iteratedDerivLpL 0 5 (by decide) u x)) +
        ∫ x in (unitIntervalOpen : Set ℝ),
          x * (iteratedDerivLpL 5 5 le_rfl u x) * (iteratedDerivLpL 0 5 (by decide) u x) := by
    rw [← inner_mulXL2_eq, kawaharaDiffL_apply, inner_add_right, inner_neg_right,
      inner_mulXL2_symm, inner_mulXL2_symm,
      real_inner_comm (mulXL2 _) (valueHkL 5 u), real_inner_comm (mulXL2 _) (valueHkL 5 u),
      inner_mulXL2_eq, inner_mulXL2_eq, iteratedDerivLpL_zero]
  have hc01 : ∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL 0 5 (by decide) u x) * (iteratedDerivLpL 1 5 (by decide) u x) = 0 := by
    have h := integral_iteratedDerivLpL_mul_eq (j := 0) (m := 0) (by decide) (by decide) u u
    have hcomm : ∫ x in (unitIntervalOpen : Set ℝ),
          (iteratedDerivLpL 1 5 (by decide) u x) * (iteratedDerivLpL 0 5 (by decide) u x) =
        ∫ x in (unitIntervalOpen : Set ℝ),
          (iteratedDerivLpL 0 5 (by decide) u x) * (iteratedDerivLpL 1 5 (by decide) u x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [hu1, hu0, mul_zero, sub_zero, hcomm] at h
    linarith
  have hc12 : ∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL 1 5 (by decide) u x) * (iteratedDerivLpL 2 5 (by decide) u x) = 0 := by
    have h := integral_iteratedDerivLpL_mul_eq (j := 1) (m := 1) (by decide) (by decide) u u
    have hcomm : ∫ x in (unitIntervalOpen : Set ℝ),
          (iteratedDerivLpL 2 5 (by decide) u x) * (iteratedDerivLpL 1 5 (by decide) u x) =
        ∫ x in (unitIntervalOpen : Set ℝ),
          (iteratedDerivLpL 1 5 (by decide) u x) * (iteratedDerivLpL 2 5 (by decide) u x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [hu1', hu0', mul_zero, sub_zero, hcomm] at h
    linarith
  have hx3_1 :=
    integral_mul_x_iteratedDerivLpL_mul_eq (j := 2) (m := 0) (by decide) (by decide) u u
  have hx3_2 := integral_iteratedDerivLpL_mul_eq (j := 1) (m := 0) (by decide) (by decide) u u
  have hx3_3 :=
    integral_mul_x_iteratedDerivLpL_mul_eq (j := 1) (m := 1) (by decide) (by decide) u u
  rw [hu1, mul_zero] at hx3_1
  rw [hu1', hu0', zero_mul, zero_mul, sub_zero] at hx3_2
  rw [hu1', mul_zero] at hx3_3
  have hx12_comm : ∫ x in (unitIntervalOpen : Set ℝ),
        x * (iteratedDerivLpL 1 5 (by decide) u x) * (iteratedDerivLpL 2 5 (by decide) u x) =
      ∫ x in (unitIntervalOpen : Set ℝ),
        x * (iteratedDerivLpL 2 5 (by decide) u x) * (iteratedDerivLpL 1 5 (by decide) u x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [hx12_comm] at hx3_3
  have hx5_1 :=
    integral_mul_x_iteratedDerivLpL_mul_eq (j := 4) (m := 0) (by decide) (by decide) u u
  have hx5_2 := integral_iteratedDerivLpL_mul_eq (j := 3) (m := 0) (by decide) (by decide) u u
  have hx5_3 :=
    integral_mul_x_iteratedDerivLpL_mul_eq (j := 3) (m := 1) (by decide) (by decide) u u
  have hx5_4 := integral_iteratedDerivLpL_mul_eq (j := 2) (m := 1) (by decide) (by decide) u u
  have hx5_5 :=
    integral_mul_x_iteratedDerivLpL_mul_eq (j := 2) (m := 2) (by decide) (by decide) u u
  rw [hu1, mul_zero] at hx5_1
  rw [hu1, hu0, mul_zero, mul_zero, sub_zero] at hx5_2
  rw [hu1', mul_zero] at hx5_3
  rw [hu1', hu0', mul_zero, mul_zero, sub_zero] at hx5_4
  have hx23_comm : ∫ x in (unitIntervalOpen : Set ℝ),
        x * (iteratedDerivLpL 2 5 (by decide) u x) * (iteratedDerivLpL 3 5 (by decide) u x) =
      ∫ x in (unitIntervalOpen : Set ℝ),
        x * (iteratedDerivLpL 3 5 (by decide) u x) * (iteratedDerivLpL 2 5 (by decide) u x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [hx23_comm, hu2] at hx5_5
  have hsq1 : ∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL 1 5 (by decide) u x) * (iteratedDerivLpL 1 5 (by decide) u x) =
      ‖iteratedDerivLpL 1 5 (by decide) u‖ ^ 2 := by
    rw [norm_sq_l2Space_eq_setIntegral']
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hsq2 : ∫ x in (unitIntervalOpen : Set ℝ),
        (iteratedDerivLpL 2 5 (by decide) u x) * (iteratedDerivLpL 2 5 (by decide) u x) =
      ‖iteratedDerivLpL 2 5 (by decide) u‖ ^ 2 := by
    rw [norm_sq_l2Space_eq_setIntegral']
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [hsplit]
  rw [hsq1] at hx3_2 hx3_3
  rw [hsq2] at hx5_4 hx5_5
  nlinarith

/-! ### 2. Classical `H⁵_α(I)` and `H²_α(I)` semigroup orbits -/

/-- Canonical continuous linear lowering map `H⁵(I) →L[ℝ] H²(I)`. -/
def hk5ToHk2L : HkSpace 5 →L[ℝ] HkSpace 2 :=
  (lowerOrderHkL 2).comp ((lowerOrderHkL 3).comp (lowerOrderHkL 4))

/-- Evaluation of `hk5ToHk2L` as iterated `lowerOrderHkL` lowering. -/
theorem hk5ToHk2L_apply (u : HkSpace 5) :
    hk5ToHk2L u = lowerOrderHkL 2 (lowerOrderHkL 3 (lowerOrderHkL 4 u)) := by
  rfl

/-- Iterated `L²` derivatives of `hk5ToHk2L u` agree with those of `u`. -/
theorem iteratedDerivLpL_hk5ToHk2L (j : ℕ) (hj : j ≤ 2) (u : HkSpace 5) :
    iteratedDerivLpL j 2 hj (hk5ToHk2L u) =
      iteratedDerivLpL j 5 (hj.trans (by decide)) u := by
  dsimp only [hk5ToHk2L, ContinuousLinearMap.comp_apply]
  rw [iteratedDerivLpL_lowerOrderHkL, iteratedDerivLpL_lowerOrderHkL,
    iteratedDerivLpL_lowerOrderHkL]

private lemma traceZeroL_hk5ToHk2L (j : ℕ) (hj : j < 2) (u : HkSpace 5) :
    traceZeroL j 2 hj (hk5ToHk2L u) = traceZeroL j 5 (hj.trans (by decide)) u := by
  have hrep : iteratedRepL j 2 hj (hk5ToHk2L u) =
      iteratedRepL j 5 (hj.trans (by decide)) u := by
    rw [iteratedRepL_def, TauCeti.W1p.intervalRepresentativeL_eq_iff, value_iteratedH1L,
      iteratedDerivLpL_hk5ToHk2L j hj.le u]
    exact iteratedDerivLpL_ae_eq_iteratedRepL j 5 (hj.trans (by decide)) u
  rw [traceZeroL_apply, hrep, ← traceZeroL_apply]

private lemma traceOneL_hk5ToHk2L (j : ℕ) (hj : j < 2) (u : HkSpace 5) :
    traceOneL j 2 hj (hk5ToHk2L u) = traceOneL j 5 (hj.trans (by decide)) u := by
  have hrep : iteratedRepL j 2 hj (hk5ToHk2L u) =
      iteratedRepL j 5 (hj.trans (by decide)) u := by
    rw [iteratedRepL_def, TauCeti.W1p.intervalRepresentativeL_eq_iff, value_iteratedH1L,
      iteratedDerivLpL_hk5ToHk2L j hj.le u]
    exact iteratedDerivLpL_ae_eq_iteratedRepL j 5 (hj.trans (by decide)) u
  rw [traceOneL_apply, hrep, ← traceOneL_apply]

private lemma hk5ToHk2L_mem_hkAlphaSubmodule {α : ℝ} {u : HkSpace 5}
    (hu : u ∈ hkAlphaSubmodule α 5) :
    hk5ToHk2L u ∈ hkAlphaSubmodule α 2 := by
  obtain ⟨hu0, hu1, hu0', hu1', _⟩ :=
    (mem_hkAlphaSubmodule_of_three_le_of_le_five (by decide) le_rfl).mp hu
  rw [mem_hkAlphaSubmodule_two_iff]
  exact ⟨(traceZeroL_hk5ToHk2L 0 (by decide) u).trans hu0,
    (traceOneL_hk5ToHk2L 0 (by decide) u).trans hu1,
    (traceZeroL_hk5ToHk2L 1 (by decide) u).trans hu0',
    (traceOneL_hk5ToHk2L 1 (by decide) u).trans hu1'⟩

/-- Classical `H⁵(I)`-valued trajectory `t ↦ (I - A)⁻¹ S(t) (w₀ - A w₀)` associated with
`w₀ : H⁵(I)`. -/
def classicalOrbit (α : ℝ) (hα : |α| < 1) (w₀ : HkSpace 5) (t : ℝ) : HkSpace 5 :=
  kawaharaResolventOne α hα
    ((kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t
      (valueHkL 5 w₀ - kawaharaDiffL w₀))

/-- Lowered `H²(I)`-valued classical trajectory associated with `w₀ : H⁵(I)`. -/
def classicalOrbitH2 (α : ℝ) (hα : |α| < 1) (w₀ : HkSpace 5) (t : ℝ) : HkSpace 2 :=
  hk5ToHk2L (classicalOrbit α hα w₀ t)

/-- Evaluation of `classicalOrbitH2` via `hk5ToHk2L` applied to `classicalOrbit`. -/
@[simp]
theorem classicalOrbitH2_apply (α : ℝ) (hα : |α| < 1) (w₀ : HkSpace 5) (t : ℝ) :
    classicalOrbitH2 α hα w₀ t = hk5ToHk2L (classicalOrbit α hα w₀ t) := by
  rfl

/-- Every value of `classicalOrbit α hα w₀` lies in `H⁵_α(I)`. -/
theorem classicalOrbit_mem_hkAlphaSubmodule {α : ℝ} (hα : |α| < 1) (w₀ : HkSpace 5) (t : ℝ) :
    classicalOrbit α hα w₀ t ∈ hkAlphaSubmodule α 5 :=
  kawaharaResolventOne_mem_hkAlphaSubmodule hα _

/-- Continuity of `t ↦ classicalOrbit α hα w₀ t` in `H⁵(I)`. -/
theorem continuous_classicalOrbit {α : ℝ} (hα : |α| < 1) (w₀ : HkSpace 5) :
    Continuous (classicalOrbit α hα w₀) :=
  (kawaharaResolventOne α hα).continuous.comp
    ((kawaharaSemigroup α hα).toStronglyContinuousSemigroup.continuous_realOperator_apply _)

private lemma mem_semigroup_domain_of_hkAlpha {α : ℝ} (hα : |α| < 1) {w : HkSpace 5}
    (hw : w ∈ hkAlphaSubmodule α 5) :
    valueHkL 5 w ∈ (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.domain := by
  have hdom : valueHkL 5 w ∈ (kawaharaOp α).domain := valueHkL_mem_kawaharaOp_domain hw
  rwa [← kawaharaSemigroup_generator α hα,
    (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.generator_domain] at hdom

private lemma linearPMap_eq_apply {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {P Q : E →ₗ.[ℝ] F} (hPQ : P = Q) (x : E)
    (hxP : x ∈ P.domain) (hxQ : x ∈ Q.domain) :
    P ⟨x, hxP⟩ = Q ⟨x, hxQ⟩ := by
  cases hPQ
  rfl

private lemma semigroup_generator_eq_kawaharaOp {α : ℝ} (hα : |α| < 1) (x : L2Space)
    (hxS : x ∈ (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.generator.domain)
    (hxA : x ∈ (kawaharaOp α).domain) :
    (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.generator ⟨x, hxS⟩ =
      kawaharaOp α ⟨x, hxA⟩ :=
  linearPMap_eq_apply (kawaharaSemigroup_generator α hα) x hxS hxA

/-- For `w₀ ∈ H⁵_α(I)`, `classicalOrbit α hα w₀ t` lifts `S(t)(valueHkL 5 w₀)` at every real
time `t`. -/
theorem valueHkL_classicalOrbit {α : ℝ} (hα : |α| < 1) {w₀ : HkSpace 5}
    (hw₀ : w₀ ∈ hkAlphaSubmodule α 5) (t : ℝ) :
    valueHkL 5 (classicalOrbit α hα w₀ t) =
      (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t (valueHkL 5 w₀) := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  have hx0 : valueHkL 5 w₀ ∈ S.domain := mem_semigroup_domain_of_hkAlpha hα hw₀
  have hxt_S : S.realOperator t (valueHkL 5 w₀) ∈ S.domain := S.realOperator_mem_domain hx0
  have hxt_A : S.realOperator t (valueHkL 5 w₀) ∈ kawaharaDomain α := by
    have hxt_G : S.realOperator t (valueHkL 5 w₀) ∈ S.generator.domain := by
      rwa [S.generator_domain]
    rwa [kawaharaSemigroup_generator α hα, kawaharaOp_domain] at hxt_G
  obtain ⟨u, hu, hval_u⟩ := mem_kawaharaDomain_iff.mp hxt_A
  have hcomm := S.realOperator_generator_map (s := t) ⟨valueHkL 5 w₀, hx0⟩
  have hgen0 : S.generator ⟨valueHkL 5 w₀, by rw [S.generator_domain]; exact hx0⟩ =
      kawaharaDiffL w₀ :=
    (semigroup_generator_eq_kawaharaOp hα _ _ (valueHkL_mem_kawaharaOp_domain hw₀)).trans
      (kawaharaOp_apply_of_mem w₀ (valueHkL_mem_kawaharaOp_domain hw₀))
  have hgent : S.generator ⟨S.realOperator t (valueHkL 5 w₀),
        by rw [S.generator_domain]; exact hxt_S⟩ = kawaharaDiffL u := by
    have h1 := semigroup_generator_eq_kawaharaOp hα (S.realOperator t (valueHkL 5 w₀))
      (by rw [S.generator_domain]; exact hxt_S)
      (by rw [← hval_u]; exact valueHkL_mem_kawaharaOp_domain hu)
    rw [h1]
    have hsub : (⟨S.realOperator t (valueHkL 5 w₀),
          by rw [← hval_u]; exact valueHkL_mem_kawaharaOp_domain hu⟩ : (kawaharaOp α).domain) =
        ⟨valueHkL 5 u, valueHkL_mem_kawaharaOp_domain hu⟩ := Subtype.ext hval_u.symm
    rw [hsub, kawaharaOp_apply_of_mem]
  rw [hgen0, hgent] at hcomm
  have heq : classicalOrbit α hα w₀ t = u := by
    rw [classicalOrbit, map_sub, ← hcomm, ← hval_u]
    exact kawaharaResolventOne_left_inv hα hu
  rw [heq, hval_u]

/-- Differential action `kawaharaDiffL (classicalOrbit α hα w₀ t) = S(t)(kawaharaDiffL w₀)` for
`w₀ ∈ H⁵_α(I)`. -/
theorem kawaharaDiffL_classicalOrbit {α : ℝ} (hα : |α| < 1) {w₀ : HkSpace 5}
    (hw₀ : w₀ ∈ hkAlphaSubmodule α 5) (t : ℝ) :
    kawaharaDiffL (classicalOrbit α hα w₀ t) =
      (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t
        (kawaharaDiffL w₀) := by
  have hright := kawaharaResolventOne_right_inv hα
    ((kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t
      (valueHkL 5 w₀ - kawaharaDiffL w₀))
  change valueHkL 5 (classicalOrbit α hα w₀ t) - kawaharaDiffL (classicalOrbit α hα w₀ t) = _
    at hright
  rw [valueHkL_classicalOrbit hα hw₀ t, map_sub] at hright
  exact sub_eq_zero.mp <| (by abel : _ = _).trans (sub_eq_zero_of_eq hright.symm)

/-- Semigroup flow property for `classicalOrbit` at nonnegative times. -/
theorem classicalOrbit_add {α : ℝ} (hα : |α| < 1) {w₀ : HkSpace 5}
    (hw₀ : w₀ ∈ hkAlphaSubmodule α 5) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    classicalOrbit α hα w₀ (r + t) =
      classicalOrbit α hα (classicalOrbit α hα w₀ r) t := by
  apply valueHkL_injective 5
  rw [valueHkL_classicalOrbit hα hw₀ (r + t),
    valueHkL_classicalOrbit hα (classicalOrbit_mem_hkAlphaSubmodule hα w₀ r) t,
    valueHkL_classicalOrbit hα hw₀ r, add_comm r t,
    (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator_add_apply t r ht hr]

private lemma classicalOrbit_map_add {α : ℝ} (hα : |α| < 1) (u v : HkSpace 5) (t : ℝ) :
    classicalOrbit α hα (u + v) t = classicalOrbit α hα u t + classicalOrbit α hα v t := by
  rw [classicalOrbit, classicalOrbit, classicalOrbit, map_add, map_add, add_sub_add_comm,
    map_add, map_add]

/-! ### 3. Contraction, boundary-trace extension `boundaryTraceZeroXX`, and energy identity -/

/-- Contraction bound `‖S(T) u₀‖_{L²(I)} ≤ ‖u₀‖_{L²(I)}` for every `T ≥ 0` and `u₀ ∈ L²(I)`. -/
theorem proposition_2_2_contraction {α : ℝ} (hα : |α| < 1) {T : ℝ} (_hT : 0 ≤ T) (u₀ : L2Space) :
    ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator T u₀‖ ≤ ‖u₀‖ := by
  calc ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator T u₀‖
      ≤ ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator T‖ * ‖u₀‖ :=
        ((kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator T).le_opNorm u₀
    _ ≤ 1 * ‖u₀‖ :=
        mul_le_mul_of_nonneg_right ((kawaharaSemigroup α hα).contracting_real T) (norm_nonneg u₀)
    _ = ‖u₀‖ := one_mul _

private def domainEmbedₗ (α : ℝ) : HkAlphaSpace α 5 →ₗ[ℝ] L2Space :=
  (valueHkL 5).toLinearMap.comp (hkAlphaSubmodule α 5).subtype

private lemma denseRange_domainEmbedₗ (α : ℝ) : DenseRange (domainEmbedₗ α) := by
  have hrange : Set.range (domainEmbedₗ α) = ((kawaharaOp α).domain : Set L2Space) := by
    ext f
    simp only [Set.mem_range, domainEmbedₗ, LinearMap.comp_apply, Submodule.coe_subtype,
      ContinuousLinearMap.coe_coe, kawaharaOp_domain, Subtype.exists, SetLike.mem_coe]
    exact ⟨fun ⟨a, ha, hfa⟩ ↦ mem_kawaharaDomain_iff.mpr ⟨a, ha, hfa⟩,
      fun hf ↦ let ⟨a, ha, hfa⟩ := mem_kawaharaDomain_iff.mp hf; ⟨a, ha, hfa⟩⟩
  rw [DenseRange, hrange]
  exact kawaharaOp_dense_domain α

private lemma memLp_continuous_Ioo {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) (T : ℝ) :
    MemLp f 2 (volume.restrict (Set.Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) := Real.isFiniteMeasure_restrict_Ioo 0 T
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Set.Icc 0 (max T 0)))
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t ⟨ht.1.le, ht.2.le.trans (le_max_left T 0)⟩

private lemma classical_orbit_hasDerivAt {α : ℝ} (hα : |α| < 1) {w₀ : HkSpace 5}
    (hw₀ : w₀ ∈ hkAlphaSubmodule α 5) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator s
        (valueHkL 5 w₀))
      (kawaharaOp α ⟨valueHkL 5 (classicalOrbit α hα w₀ t),
        valueHkL_mem_kawaharaOp_domain (classicalOrbit_mem_hkAlphaSubmodule hα w₀ t)⟩)
      t := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  have hx0 : valueHkL 5 w₀ ∈ S.domain := mem_semigroup_domain_of_hkAlpha hα hw₀
  have hd : HasDerivAt (fun s ↦ S.realOperator s (valueHkL 5 w₀))
      (S.generator ⟨S.realOperator t (valueHkL 5 w₀),
        by rw [S.generator_domain]; exact S.realOperator_mem_domain hx0⟩) t :=
    (S.realOperator_hasDerivWithinAt_Ici ⟨valueHkL 5 w₀, hx0⟩ ht.le).hasDerivAt
      (Ici_mem_nhds ht)
  have hval := valueHkL_classicalOrbit hα hw₀ t
  have hdomt : S.realOperator t (valueHkL 5 w₀) ∈ (kawaharaOp α).domain := by
    rw [← hval]
    exact valueHkL_mem_kawaharaOp_domain (classicalOrbit_mem_hkAlphaSubmodule hα w₀ t)
  have hgen : S.generator ⟨S.realOperator t (valueHkL 5 w₀),
        by rw [S.generator_domain]; exact S.realOperator_mem_domain hx0⟩ =
      kawaharaOp α ⟨valueHkL 5 (classicalOrbit α hα w₀ t),
        valueHkL_mem_kawaharaOp_domain (classicalOrbit_mem_hkAlphaSubmodule hα w₀ t)⟩ := by
    refine (semigroup_generator_eq_kawaharaOp hα (S.realOperator t (valueHkL 5 w₀))
      (by rw [S.generator_domain]; exact S.realOperator_mem_domain hx0) hdomt).trans ?_
    congr 1
    exact Subtype.ext hval.symm
  rwa [hgen] at hd

private lemma classical_energy_identity {α : ℝ} (hα : |α| < 1) {w₀ : HkSpace 5}
    (hw₀ : w₀ ∈ hkAlphaSubmodule α 5) {T : ℝ} (hT : 0 < T) :
    ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator T (valueHkL 5 w₀)‖ ^ 2 -
        ‖valueHkL 5 w₀‖ ^ 2 =
      (α ^ 2 - 1) * ∫ t in Set.Ioo 0 T,
        (traceZeroL 2 5 (by decide) (classicalOrbit α hα w₀ t)) ^ 2 := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  let F : ℝ → ℝ := fun t ↦ ‖S.realOperator t (valueHkL 5 w₀)‖ ^ 2
  let F' : ℝ → ℝ :=
    fun t ↦ (α ^ 2 - 1) * (traceZeroL 2 5 (by decide) (classicalOrbit α hα w₀ t)) ^ 2
  have hF_cont : Continuous F := ((S.continuous_realOperator_apply _).norm).pow 2
  have hF'_cont : Continuous F' :=
    continuous_const.mul (((traceZeroL 2 5 (by decide)).continuous.comp
      (continuous_classicalOrbit hα w₀)).pow 2)
  have hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt F (F' t) t := fun t ht ↦ by
    have hd := (classical_orbit_hasDerivAt hα hw₀ ht.1).norm_sq
    have hval := valueHkL_classicalOrbit hα hw₀ t
    have dinner : 2 * ⟪S.realOperator t (valueHkL 5 w₀),
          kawaharaOp α ⟨valueHkL 5 (classicalOrbit α hα w₀ t),
            valueHkL_mem_kawaharaOp_domain (classicalOrbit_mem_hkAlphaSubmodule hα w₀ t)⟩⟫_ℝ =
        F' t := by
      rw [← hval, real_inner_comm,
        kawaharaOp_inner_self (classicalOrbit_mem_hkAlphaSubmodule hα w₀ t)]
      dsimp only [F']; ring
    rwa [dinner] at hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT hderiv
    (hF'_cont.intervalIntegrable 0 T)
    (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  have hmul : ∫ t in Set.Ioo 0 T, F' t =
      (α ^ 2 - 1) * ∫ t in Set.Ioo 0 T,
        (traceZeroL 2 5 (by decide) (classicalOrbit α hα w₀ t)) ^ 2 :=
    integral_const_mul (α ^ 2 - 1) _
  have hF0 : F 0 = ‖valueHkL 5 w₀‖ ^ 2 := by
    dsimp only [F]; rw [S.realOperator_zero_apply]
  rw [hmul, hF0] at hftc
  exact hftc.symm

private lemma cont_trace_classicalOrbit {α : ℝ} (hα : |α| < 1) (w : HkSpace 5) :
    Continuous (fun t ↦ traceZeroL 2 5 (by decide) (classicalOrbit α hα w t)) :=
  (traceZeroL 2 5 (by decide)).continuous.comp (continuous_classicalOrbit hα w)

private def rawBoundaryTraceₗ (α : ℝ) (hα : |α| < 1) (T : ℝ) :
    HkAlphaSpace α 5 →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo 0 T)) where
  toFun w := (memLp_continuous_Ioo (cont_trace_classicalOrbit hα w.1) T).toLp
    (fun t ↦ traceZeroL 2 5 (by decide) (classicalOrbit α hα w.1 t))
  map_add' u v := by
    apply Lp.ext_iff.mpr
    have hmu := memLp_continuous_Ioo (cont_trace_classicalOrbit hα u.1) T
    have hmv := memLp_continuous_Ioo (cont_trace_classicalOrbit hα v.1) T
    have hmuv := memLp_continuous_Ioo (cont_trace_classicalOrbit hα (u + v).1) T
    filter_upwards [hmuv.coeFn_toLp, Lp.coeFn_add (hmu.toLp _) (hmv.toLp _),
      hmu.coeFn_toLp, hmv.coeFn_toLp] with t h1 hadd hu hv
    rw [h1, hadd, Pi.add_apply, hu, hv, Submodule.coe_add, classicalOrbit_map_add, map_add]
  map_smul' c u := by
    apply Lp.ext_iff.mpr
    have hmu := memLp_continuous_Ioo (cont_trace_classicalOrbit hα u.1) T
    have hmcu := memLp_continuous_Ioo (cont_trace_classicalOrbit hα (c • u).1) T
    filter_upwards [hmcu.coeFn_toLp, Lp.coeFn_smul c (hmu.toLp _), hmu.coeFn_toLp]
      with t h1 hsm hu
    rw [RingHom.id_apply, h1, hsm, Pi.smul_apply, smul_eq_mul, hu]
    simp only [SetLike.val_smul, classicalOrbit, map_smul, ← smul_sub, smul_eq_mul]

private lemma norm_rawBoundaryTraceₗ_le {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T)
    (w : HkAlphaSpace α 5) :
    ‖rawBoundaryTraceₗ α hα T w‖ ≤ (1 / Real.sqrt (1 - α ^ 2)) * ‖domainEmbedₗ α w‖ := by
  have h1α : 0 < 1 - α ^ 2 := by nlinarith [abs_lt.mp hα]
  have hsq : (1 - α ^ 2) * ‖rawBoundaryTraceₗ α hα T w‖ ^ 2 ≤ ‖domainEmbedₗ α w‖ ^ 2 := by
    have hnorm : ‖rawBoundaryTraceₗ α hα T w‖ ^ 2 =
        ∫ t in Set.Ioo 0 T, (traceZeroL 2 5 (by decide) (classicalOrbit α hα w.1 t)) ^ 2 := by
      rw [rawBoundaryTraceₗ, LinearMap.coe_mk, AddHom.coe_mk, MemLp.norm_toLp_sq]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, sq_abs])
    have henergy := classical_energy_identity hα w.2 hT
    have hpos_T : 0 ≤ ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator T
        (valueHkL 5 w.1)‖ ^ 2 := sq_nonneg _
    change (1 - α ^ 2) * _ ≤ ‖valueHkL 5 w.1‖ ^ 2
    rw [hnorm]
    linarith
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt h1α.le, one_div_mul_eq_div, le_div_iff₀ h1α,
    mul_comm]
  exact hsq

/-- Continuous linear extension of the left-endpoint second-derivative trace
`u₀ ↦ u_{xx}(0, ·) ∈ L²(0, T)` from `D(A)` to all `u₀ ∈ L²(I)` for `|α| < 1` and `T > 0`. -/
def boundaryTraceZeroXX (α : ℝ) (hα : |α| < 1) (T : ℝ) (_hT : 0 < T) :
    L2Space →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo 0 T)) :=
  (rawBoundaryTraceₗ α hα T).extendOfNorm (domainEmbedₗ α)

/-- On classical data `w₀ ∈ H⁵_α(I)`, `boundaryTraceZeroXX` agrees almost everywhere on `(0, T)`
with `t ↦ traceZeroL 2 5 _ (classicalOrbit α hα w₀ t)`. -/
theorem boundaryTraceZeroXX_of_domain {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T)
    {w₀ : HkSpace 5} (hw₀ : w₀ ∈ hkAlphaSubmodule α 5) :
    (boundaryTraceZeroXX α hα T hT (valueHkL 5 w₀) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ traceZeroL 2 5 (by decide) (classicalOrbit α hα w₀ t) := by
  have heq : boundaryTraceZeroXX α hα T hT (domainEmbedₗ α ⟨w₀, hw₀⟩) =
      rawBoundaryTraceₗ α hα T ⟨w₀, hw₀⟩ :=
    LinearMap.extendOfNorm_eq (denseRange_domainEmbedₗ α)
      ⟨1 / Real.sqrt (1 - α ^ 2), norm_rawBoundaryTraceₗ_le hα hT⟩ ⟨w₀, hw₀⟩
  change (boundaryTraceZeroXX α hα T hT (domainEmbedₗ α ⟨w₀, hw₀⟩) : ℝ → ℝ) =ᵐ[_] _
  rw [heq]
  exact (memLp_continuous_Ioo (cont_trace_classicalOrbit hα w₀) T).coeFn_toLp

/-- Exact `L²(I)` energy-dissipation identity on `(0, T)` for arbitrary `u₀ ∈ L²(I)`. -/
theorem energy_identity_l2 {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T) (u₀ : L2Space) :
    ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator T u₀‖ ^ 2 - ‖u₀‖ ^ 2 =
      (α ^ 2 - 1) * ‖boundaryTraceZeroXX α hα T hT u₀‖ ^ 2 := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  have hclosed : IsClosed { u : L2Space |
      ‖S.realOperator T u‖ ^ 2 - ‖u‖ ^ 2 =
        (α ^ 2 - 1) * ‖boundaryTraceZeroXX α hα T hT u‖ ^ 2 } :=
    isClosed_eq ((((S.realOperator T).continuous.norm).pow 2).sub (continuous_norm.pow 2))
      (continuous_const.mul ((boundaryTraceZeroXX α hα T hT).continuous.norm.pow 2))
  refine (denseRange_domainEmbedₗ α).induction_on u₀ hclosed fun w ↦ ?_
  change ‖S.realOperator T (valueHkL 5 w.1)‖ ^ 2 - ‖valueHkL 5 w.1‖ ^ 2 =
    (α ^ 2 - 1) * ‖boundaryTraceZeroXX α hα T hT (domainEmbedₗ α w)‖ ^ 2
  have heq : boundaryTraceZeroXX α hα T hT (domainEmbedₗ α w) = rawBoundaryTraceₗ α hα T w :=
    LinearMap.extendOfNorm_eq (denseRange_domainEmbedₗ α)
      ⟨1 / Real.sqrt (1 - α ^ 2), norm_rawBoundaryTraceₗ_le hα hT⟩ w
  rw [heq]
  have hnorm : ‖rawBoundaryTraceₗ α hα T w‖ ^ 2 =
      ∫ t in Set.Ioo 0 T, (traceZeroL 2 5 (by decide) (classicalOrbit α hα w.1 t)) ^ 2 := by
    rw [rawBoundaryTraceₗ, LinearMap.coe_mk, AddHom.coe_mk, MemLp.norm_toLp_sq]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  rw [hnorm]
  exact classical_energy_identity hα w.2 hT

private lemma memLp_restrict_subIoo {a₁ b₁ a₂ b₂ : ℝ} (hsub : Set.Ioo a₁ b₁ ⊆ Set.Ioo a₂ b₂)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo a₂ b₂))) :
    MemLp (f : ℝ → ℝ) 2 (volume.restrict (Set.Ioo a₁ b₁)) := by
  simpa [Measure.restrict_restrict_of_subset hsub] using (Lp.memLp f).restrict (Set.Ioo a₁ b₁)

private def restrictSubIooLpL {a₁ b₁ a₂ b₂ : ℝ} (hsub : Set.Ioo a₁ b₁ ⊆ Set.Ioo a₂ b₂) :
    Lp ℝ 2 (volume.restrict (Set.Ioo a₂ b₂)) →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo a₁ b₁)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_restrict_subIoo hsub f).toLp (f : ℝ → ℝ)
      map_add' := fun f g ↦ by
        apply Lp.ext_iff.mpr
        have hf := memLp_restrict_subIoo hsub f
        have hg := memLp_restrict_subIoo hsub g
        have hfg := memLp_restrict_subIoo hsub (f + g)
        filter_upwards [hfg.coeFn_toLp, Lp.coeFn_add (hf.toLp _) (hg.toLp _),
          hf.coeFn_toLp, hg.coeFn_toLp,
          ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add f g)] with t h1 ha h2 h3 h4
        rw [h1, ha, Pi.add_apply, h2, h3, h4, Pi.add_apply]
      map_smul' := fun c f ↦ by
        apply Lp.ext_iff.mpr
        have hf := memLp_restrict_subIoo hsub f
        have hcf := memLp_restrict_subIoo hsub (c • f)
        filter_upwards [hcf.coeFn_toLp, Lp.coeFn_smul c (hf.toLp _), hf.coeFn_toLp,
          ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_smul c f)] with t h1 hs h2 h3
        rw [RingHom.id_apply, h1, hs, Pi.smul_apply, h2, h3, Pi.smul_apply] }
    1
    (fun f ↦ by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have hf := memLp_restrict_subIoo hsub f
      change ‖hf.toLp (f : ℝ → ℝ)‖ ^ 2 ≤ (1 * ‖f‖) ^ 2
      rw [one_mul, hf.norm_toLp_sq]
      exact Lp.setIntegral_norm_sq_le_norm_sq f hsub)

private lemma norm_sq_restrictSubIooLpL {a₁ b₁ a₂ b₂ : ℝ} (hsub : Set.Ioo a₁ b₁ ⊆ Set.Ioo a₂ b₂)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo a₂ b₂))) :
    ‖restrictSubIooLpL hsub f‖ ^ 2 = ∫ t in Set.Ioo a₁ b₁, (f t) ^ 2 := by
  have hf := memLp_restrict_subIoo hsub f
  change ‖hf.toLp (f : ℝ → ℝ)‖ ^ 2 = _
  rw [hf.norm_toLp_sq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [Real.norm_eq_abs, sq_abs])

/-- Restriction compatibility of `boundaryTraceZeroXX` across nested time intervals
`(0, T₁) ⊆ (0, T₂)`. -/
theorem boundaryTraceZeroXX_restrict {α : ℝ} (hα : |α| < 1) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂) (u₀ : L2Space) :
    ∫ t in Set.Ioo 0 T₁, (boundaryTraceZeroXX α hα T₂ (hT₁.trans_le hT₁₂) u₀ t) ^ 2 =
      ‖boundaryTraceZeroXX α hα T₁ hT₁ u₀‖ ^ 2 := by
  have hsub : Set.Ioo 0 T₁ ⊆ Set.Ioo 0 T₂ := Set.Ioo_subset_Ioo_right hT₁₂
  rw [← norm_sq_restrictSubIooLpL hsub]
  congr 2
  have hclosed : IsClosed { u : L2Space |
      restrictSubIooLpL hsub (boundaryTraceZeroXX α hα T₂ (hT₁.trans_le hT₁₂) u) =
        boundaryTraceZeroXX α hα T₁ hT₁ u } :=
    isClosed_eq ((restrictSubIooLpL hsub).continuous.comp
      (boundaryTraceZeroXX α hα T₂ (hT₁.trans_le hT₁₂)).continuous)
      (boundaryTraceZeroXX α hα T₁ hT₁).continuous
  refine (denseRange_domainEmbedₗ α).induction_on u₀ hclosed fun w ↦ ?_
  apply Lp.ext_iff.mpr
  let f2 := boundaryTraceZeroXX α hα T₂ (hT₁.trans_le hT₁₂) (valueHkL 5 w.1)
  have hf2 := memLp_restrict_subIoo hsub f2
  filter_upwards [hf2.coeFn_toLp,
    ae_restrict_of_ae_restrict_of_subset hsub
      (boundaryTraceZeroXX_of_domain hα (hT₁.trans_le hT₁₂) w.2),
    boundaryTraceZeroXX_of_domain hα hT₁ w.2] with t ht1 ht2 ht3
  exact (ht1.trans ht2).trans ht3.symm

/-- Semigroup time-shift identity for `boundaryTraceZeroXX`: evolving `u₀` by `S(r)` shifts the
boundary-trace `L²` norm from `(0, T)` to `(r, r + T)`. -/
theorem boundaryTraceZeroXX_shift {α : ℝ} (hα : |α| < 1) {r T : ℝ}
    (hr : 0 ≤ r) (hT : 0 < T) (u₀ : L2Space) :
    ‖boundaryTraceZeroXX α hα T hT
        ((kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator r u₀)‖ ^ 2 =
      ∫ t in Set.Ioo r (r + T),
        (boundaryTraceZeroXX α hα (r + T) (by linarith) u₀ t) ^ 2 := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  have h1α_ne : α ^ 2 - 1 ≠ 0 := by nlinarith [abs_lt.mp hα]
  rcases hr.eq_or_lt with rfl | hr_pos
  · have he1 := energy_identity_l2 hα hT (S.realOperator 0 u₀)
    have he2 := energy_identity_l2 hα (show 0 < (0 : ℝ) + T by linarith) u₀
    have hS0 : S.realOperator 0 u₀ = u₀ := S.realOperator_zero_apply u₀
    have hST0 : S.realOperator (0 + T) u₀ = S.realOperator T u₀ := by rw [zero_add]
    rw [hS0] at he1
    rw [hST0] at he2
    have hnorm_eq : ‖boundaryTraceZeroXX α hα T hT (S.realOperator 0 u₀)‖ ^ 2 =
        ‖boundaryTraceZeroXX α hα (0 + T) (by linarith) u₀‖ ^ 2 := by
      rw [hS0]
      exact mul_left_cancel₀ h1α_ne (by linarith)
    rw [hnorm_eq, ← Lp.integral_norm_sq_eq_norm_sq
      (boundaryTraceZeroXX α hα (0 + T) (by linarith) u₀)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  · have he1 := energy_identity_l2 hα hT (S.realOperator r u₀)
    rw [← S.realOperator_add_apply T r hT.le hr_pos.le, add_comm T r] at he1
    have he2 := energy_identity_l2 hα (show 0 < r + T by linarith) u₀
    have he3 := energy_identity_l2 hα hr_pos u₀
    have hnorm_diff : ‖boundaryTraceZeroXX α hα T hT (S.realOperator r u₀)‖ ^ 2 =
        ‖boundaryTraceZeroXX α hα (r + T) (by linarith) u₀‖ ^ 2 -
          ‖boundaryTraceZeroXX α hα r hr_pos u₀‖ ^ 2 := by
      apply mul_left_cancel₀ h1α_ne
      linarith
    rw [hnorm_diff, ← boundaryTraceZeroXX_restrict hα hr_pos (by linarith : r ≤ r + T) u₀]
    let g := boundaryTraceZeroXX α hα (r + T) (by linarith) u₀
    have hg_sq : ‖g‖ ^ 2 = ∫ t in Set.Ioo 0 (r + T), (g t) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq g]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, sq_abs])
    have hint : IntegrableOn (fun t ↦ (g t) ^ 2) (Set.Ioo 0 (r + T)) volume := by
      simpa [IntegrableOn, Real.norm_eq_abs, sq_abs] using
        (Lp.memLp g).integrable_norm_pow two_ne_zero
    have hsub1 : Set.Ioo 0 r ⊆ Set.Ioo 0 (r + T) := Set.Ioo_subset_Ioo_right (by linarith)
    have hsub2 : Set.Ioo r (r + T) ⊆ Set.Ioo 0 (r + T) := Set.Ioo_subset_Ioo_left hr_pos.le
    have hdisj : Disjoint (Set.Ioo 0 r) (Set.Ioo r (r + T)) :=
      Set.disjoint_left.mpr fun _ ht1 ht2 ↦ lt_irrefl _ (ht1.2.trans ht2.1)
    have hunion : ∫ t in Set.Ioo 0 (r + T), (g t) ^ 2 =
        (∫ t in Set.Ioo 0 r, (g t) ^ 2) + ∫ t in Set.Ioo r (r + T), (g t) ^ 2 := by
      rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioo (hint.mono_set hsub1)
          (hint.mono_set hsub2),
        Set.Ioo_union_Ioo_eq_Ioo_sdiff_singleton hr_pos.le (by linarith)]
      exact (MeasureTheory.setIntegral_congr_set
        (MeasureTheory.sdiff_null_ae_eq_self (MeasureTheory.measure_singleton r))).symm
    change ‖g‖ ^ 2 - ∫ t in Set.Ioo 0 r, (g t) ^ 2 = ∫ t in Set.Ioo r (r + T), (g t) ^ 2
    rw [hg_sq, hunion, add_sub_cancel_left]

/-- Boundary-trace `L²(0, T)` regularity bound
`(1 - α²) ‖u_{xx}(0, ·)‖_{L²(0, T)}² ≤ ‖u₀‖_{L²(I)}²` for arbitrary `u₀ ∈ L²(I)`. -/
theorem proposition_2_2_boundary_trace {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T)
    (u₀ : L2Space) :
    (1 - α ^ 2) * ‖boundaryTraceZeroXX α hα T hT u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by
  have he := energy_identity_l2 hα hT u₀
  have hnn : 0 ≤ ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator T u₀‖ ^ 2 :=
    sq_nonneg _
  linarith

/-- Integral form of the boundary-trace `L²(0, T)` bound for arbitrary `u₀ ∈ L²(I)`. -/
theorem proposition_2_2_boundary_trace_integral {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T)
    (u₀ : L2Space) :
    (1 - α ^ 2) * ∫ t in Set.Ioo 0 T, (boundaryTraceZeroXX α hα T hT u₀ t) ^ 2 ≤ ‖u₀‖ ^ 2 := by
  have hsq : ∫ t in Set.Ioo 0 T, (boundaryTraceZeroXX α hα T hT u₀ t) ^ 2 =
      ‖boundaryTraceZeroXX α hα T hT u₀‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (boundaryTraceZeroXX α hα T hT u₀)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  rw [hsq]
  exact proposition_2_2_boundary_trace hα hT u₀

/-- Classical pointwise boundary-trace `L²(0, T)` bound for `w₀ ∈ H⁵_α(I)`. -/
theorem proposition_2_2_boundary_trace_of_domain {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T)
    {w₀ : HkSpace 5} (hw₀ : w₀ ∈ hkAlphaSubmodule α 5) :
    (1 - α ^ 2) * ∫ t in Set.Ioo 0 T,
        (traceZeroL 2 5 (by decide) (classicalOrbit α hα w₀ t)) ^ 2 ≤
      ‖valueHkL 5 w₀‖ ^ 2 := by
  have he := classical_energy_identity hα hw₀ hT
  have hnn : 0 ≤ ‖(kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator T
      (valueHkL 5 w₀)‖ ^ 2 := sq_nonneg _
  linarith

/-! ### 4. Dispersive Kato smoothing `orbitL2H2 : L²(I) →L[ℝ] L²(0, T; H²(I))` -/

/-- Classical `L²(0, T; H²(I))` Kato smoothing estimate for `w₀ ∈ H⁵_α(I)`. -/
theorem proposition_2_2_h2_integrability_of_domain {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T)
    {w₀ : HkSpace 5} (hw₀ : w₀ ∈ hkAlphaSubmodule α 5) :
    ∫ t in Set.Ioo 0 T, ‖classicalOrbitH2 α hα w₀ t‖ ^ 2 ≤
      (1 / 3) * (1 / (1 - α ^ 2) + 4 * T) * ‖valueHkL 5 w₀‖ ^ 2 := by
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  let u : ℝ → HkSpace 5 := classicalOrbit α hα w₀
  let G : ℝ → ℝ := fun t ↦ ⟪mulXL2 (S.realOperator t (valueHkL 5 w₀)),
    S.realOperator t (valueHkL 5 w₀)⟫_ℝ
  let G' : ℝ → ℝ := fun t ↦
    -3 * ‖iteratedDerivLpL 1 5 (by decide) (u t)‖ ^ 2 -
      5 * ‖iteratedDerivLpL 2 5 (by decide) (u t)‖ ^ 2 +
      α ^ 2 * (traceZeroL 2 5 (by decide) (u t)) ^ 2
  have hu_cont : Continuous u := continuous_classicalOrbit hα w₀
  have hS_cont : Continuous (fun t ↦ S.realOperator t (valueHkL 5 w₀)) :=
    S.continuous_realOperator_apply _
  have hG_cont : Continuous G := (mulXL2.continuous.comp hS_cont).inner hS_cont
  have hG'_cont : Continuous G' :=
    ((continuous_const.mul
        ((((iteratedDerivLpL 1 5 (by decide)).continuous.comp hu_cont).norm).pow 2)).sub
      (continuous_const.mul
        ((((iteratedDerivLpL 2 5 (by decide)).continuous.comp hu_cont).norm).pow 2))).add
      (continuous_const.mul
        (((traceZeroL 2 5 (by decide)).continuous.comp hu_cont).pow 2))
  have hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt G (G' t) t := fun t ht ↦ by
    have hdS := classical_orbit_hasDerivAt hα hw₀ ht.1
    have hdM : HasDerivAt (fun s ↦ mulXL2 (S.realOperator s (valueHkL 5 w₀)))
        (mulXL2 (kawaharaOp α ⟨valueHkL 5 (u t),
          valueHkL_mem_kawaharaOp_domain (classicalOrbit_mem_hkAlphaSubmodule hα w₀ t)⟩)) t :=
      mulXL2.hasFDerivAt.comp_hasDerivAt t hdS
    have hd := hdM.inner ℝ hdS
    have hval := valueHkL_classicalOrbit hα hw₀ t
    have hsymm : ⟪mulXL2 (S.realOperator t (valueHkL 5 w₀)),
          kawaharaOp α ⟨valueHkL 5 (u t),
            valueHkL_mem_kawaharaOp_domain (classicalOrbit_mem_hkAlphaSubmodule hα w₀ t)⟩⟫_ℝ +
        ⟪mulXL2 (kawaharaOp α ⟨valueHkL 5 (u t),
          valueHkL_mem_kawaharaOp_domain (classicalOrbit_mem_hkAlphaSubmodule hα w₀ t)⟩),
          S.realOperator t (valueHkL 5 w₀)⟫_ℝ = G' t := by
      rw [kawaharaOp_apply_of_mem, ← hval, inner_mulXL2_symm (kawaharaDiffL (u t)),
        real_inner_comm (mulXL2 (valueHkL 5 (u t))) (kawaharaDiffL (u t)),
        ← two_mul, inner_mulXL2_eq]
      exact kawaharaOp_inner_mul_x (classicalOrbit_mem_hkAlphaSubmodule hα w₀ t)
    rwa [hsymm] at hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT hderiv
    (hG'_cont.intervalIntegrable 0 T)
    (hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  have hG0 : G 0 ≤ ‖valueHkL 5 w₀‖ ^ 2 := by
    dsimp only [G]; rw [S.realOperator_zero_apply]
    exact (inner_mulXL2_self_bounds _).2
  have hGT : 0 ≤ G T := (inner_mulXL2_self_bounds _).1
  have hint_u0 : IntegrableOn (fun t ↦ ‖iteratedDerivLpL 0 5 (by decide) (u t)‖ ^ 2)
      (Set.Ioo 0 T) volume :=
    ((((iteratedDerivLpL 0 5 (by decide)).continuous.comp hu_cont).norm.pow
      2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hint_u1 : IntegrableOn (fun t ↦ ‖iteratedDerivLpL 1 5 (by decide) (u t)‖ ^ 2)
      (Set.Ioo 0 T) volume :=
    ((((iteratedDerivLpL 1 5 (by decide)).continuous.comp hu_cont).norm.pow
      2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hint_u2 : IntegrableOn (fun t ↦ ‖iteratedDerivLpL 2 5 (by decide) (u t)‖ ^ 2)
      (Set.Ioo 0 T) volume :=
    ((((iteratedDerivLpL 2 5 (by decide)).continuous.comp hu_cont).norm.pow
      2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hint_tr : IntegrableOn (fun t ↦ (traceZeroL 2 5 (by decide) (u t)) ^ 2)
      (Set.Ioo 0 T) volume :=
    ((((traceZeroL 2 5 (by decide)).continuous.comp hu_cont).pow
      2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hG'_int_eq : ∫ t in Set.Ioo 0 T, G' t =
      -3 * (∫ t in Set.Ioo 0 T, ‖iteratedDerivLpL 1 5 (by decide) (u t)‖ ^ 2) -
        5 * (∫ t in Set.Ioo 0 T, ‖iteratedDerivLpL 2 5 (by decide) (u t)‖ ^ 2) +
        α ^ 2 * ∫ t in Set.Ioo 0 T, (traceZeroL 2 5 (by decide) (u t)) ^ 2 := by
    have ha := integral_add
      (f := fun t ↦ -3 * ‖iteratedDerivLpL 1 5 (by decide) (u t)‖ ^ 2 -
        5 * ‖iteratedDerivLpL 2 5 (by decide) (u t)‖ ^ 2)
      (g := fun t ↦ α ^ 2 * (traceZeroL 2 5 (by decide) (u t)) ^ 2)
      ((Integrable.const_mul hint_u1 (-3)).sub (Integrable.const_mul hint_u2 5))
      (Integrable.const_mul hint_tr (α ^ 2))
    have hs := integral_sub
      (f := fun t ↦ -3 * ‖iteratedDerivLpL 1 5 (by decide) (u t)‖ ^ 2)
      (g := fun t ↦ 5 * ‖iteratedDerivLpL 2 5 (by decide) (u t)‖ ^ 2)
      (Integrable.const_mul hint_u1 (-3)) (Integrable.const_mul hint_u2 5)
    dsimp only [G', Pi.add_apply, Pi.sub_apply] at ha hs ⊢
    rw [ha, hs, integral_const_mul, integral_const_mul, integral_const_mul]
  have hu0_bound : ∫ t in Set.Ioo 0 T, ‖iteratedDerivLpL 0 5 (by decide) (u t)‖ ^ 2 ≤
      T * ‖valueHkL 5 w₀‖ ^ 2 := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ ‖valueHkL 5 w₀‖ ^ 2) (Set.Ioo 0 T) volume :=
      integrableOn_const (hs := by simp)
    have hle : ∫ t in Set.Ioo 0 T, ‖iteratedDerivLpL 0 5 (by decide) (u t)‖ ^ 2 ≤
        ∫ _ in Set.Ioo 0 T, ‖valueHkL 5 w₀‖ ^ 2 := by
      refine setIntegral_mono_on hint_u0 hconst measurableSet_Ioo fun t ht ↦ ?_
      rw [iteratedDerivLpL_zero, valueHkL_classicalOrbit hα hw₀ t]
      exact pow_le_pow_left₀ (norm_nonneg _) (proposition_2_2_contraction hα ht.1.le _) 2
    simpa [Real.volume_real_Ioo, le_of_lt hT] using hle
  have hH2_eq : ∫ t in Set.Ioo 0 T, ‖classicalOrbitH2 α hα w₀ t‖ ^ 2 =
      (∫ t in Set.Ioo 0 T, ‖iteratedDerivLpL 0 5 (by decide) (u t)‖ ^ 2) +
        (∫ t in Set.Ioo 0 T, ‖iteratedDerivLpL 1 5 (by decide) (u t)‖ ^ 2) +
        ∫ t in Set.Ioo 0 T, ‖iteratedDerivLpL 2 5 (by decide) (u t)‖ ^ 2 := by
    have hpt : ∀ t, ‖classicalOrbitH2 α hα w₀ t‖ ^ 2 =
        ‖iteratedDerivLpL 0 5 (by decide) (u t)‖ ^ 2 +
          ‖iteratedDerivLpL 1 5 (by decide) (u t)‖ ^ 2 +
          ‖iteratedDerivLpL 2 5 (by decide) (u t)‖ ^ 2 := fun t ↦ by
      rw [norm_hkSpace_sq_eq_sum 2 (classicalOrbitH2 α hα w₀ t), Fin.sum_univ_three]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, classicalOrbitH2]
      rw [iteratedDerivLpL_hk5ToHk2L 0 (by decide), iteratedDerivLpL_hk5ToHk2L 1 (by decide),
        iteratedDerivLpL_hk5ToHk2L 2 (by decide)]
    simp_rw [hpt]
    have ha1 := integral_add
      (f := fun t ↦ ‖iteratedDerivLpL 0 5 (by decide) (u t)‖ ^ 2 +
        ‖iteratedDerivLpL 1 5 (by decide) (u t)‖ ^ 2)
      (g := fun t ↦ ‖iteratedDerivLpL 2 5 (by decide) (u t)‖ ^ 2)
      (Integrable.add hint_u0 hint_u1) hint_u2
    have ha2 := integral_add
      (f := fun t ↦ ‖iteratedDerivLpL 0 5 (by decide) (u t)‖ ^ 2)
      (g := fun t ↦ ‖iteratedDerivLpL 1 5 (by decide) (u t)‖ ^ 2)
      hint_u0 hint_u1
    rw [ha1, ha2]
  have h1α : 0 < 1 - α ^ 2 := by nlinarith [abs_lt.mp hα]
  have htr_bound := proposition_2_2_boundary_trace_of_domain hα hT hw₀
  have htr_mul : α ^ 2 * ∫ t in Set.Ioo 0 T, (traceZeroL 2 5 (by decide) (u t)) ^ 2 ≤
      (α ^ 2 / (1 - α ^ 2)) * ‖valueHkL 5 w₀‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1α]
    have := mul_le_mul_of_nonneg_left htr_bound (sq_nonneg α)
    linarith
  have halg : 1 + α ^ 2 / (1 - α ^ 2) = 1 / (1 - α ^ 2) := by
    field_simp [h1α.ne']; ring
  have hnonneg2 : 0 ≤ ∫ t in Set.Ioo 0 T, ‖iteratedDerivLpL 2 5 (by decide) (u t)‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [hG'_int_eq] at hftc
  rw [hH2_eq]
  nlinarith [sq_nonneg ‖valueHkL 5 w₀‖]

private lemma cont_classicalOrbitH2 {α : ℝ} (hα : |α| < 1) (w : HkSpace 5) :
    Continuous (classicalOrbitH2 α hα w) :=
  hk5ToHk2L.continuous.comp (continuous_classicalOrbit hα w)

private def rawOrbitH2ₗ (α : ℝ) (hα : |α| < 1) (T : ℝ) :
    HkAlphaSpace α 5 →ₗ[ℝ] Lp (HkSpace 2) 2 (volume.restrict (Set.Ioo 0 T)) where
  toFun w := (memLp_continuous_Ioo (cont_classicalOrbitH2 hα w.1) T).toLp
    (classicalOrbitH2 α hα w.1)
  map_add' u v := by
    apply Lp.ext_iff.mpr
    have hmu := memLp_continuous_Ioo (cont_classicalOrbitH2 hα u.1) T
    have hmv := memLp_continuous_Ioo (cont_classicalOrbitH2 hα v.1) T
    have hmuv := memLp_continuous_Ioo (cont_classicalOrbitH2 hα (u + v).1) T
    filter_upwards [hmuv.coeFn_toLp, Lp.coeFn_add (hmu.toLp _) (hmv.toLp _),
      hmu.coeFn_toLp, hmv.coeFn_toLp] with t h1 hadd hu hv
    rw [h1, hadd, Pi.add_apply, hu, hv, Submodule.coe_add, classicalOrbitH2, classicalOrbitH2,
      classicalOrbitH2, classicalOrbit_map_add, map_add]
  map_smul' c u := by
    apply Lp.ext_iff.mpr
    have hmu := memLp_continuous_Ioo (cont_classicalOrbitH2 hα u.1) T
    have hmcu := memLp_continuous_Ioo (cont_classicalOrbitH2 hα (c • u).1) T
    filter_upwards [hmcu.coeFn_toLp, Lp.coeFn_smul c (hmu.toLp _), hmu.coeFn_toLp]
      with t h1 hsm hu
    rw [RingHom.id_apply, h1, hsm, Pi.smul_apply, hu]
    simp only [SetLike.val_smul, classicalOrbitH2, classicalOrbit, map_smul, ← smul_sub]

private lemma norm_rawOrbitH2ₗ_le {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T)
    (w : HkAlphaSpace α 5) :
    ‖rawOrbitH2ₗ α hα T w‖ ≤
      Real.sqrt ((1 / 3) * (1 / (1 - α ^ 2) + 4 * T)) * ‖domainEmbedₗ α w‖ := by
  have h1α : 0 < 1 - α ^ 2 := by nlinarith [abs_lt.mp hα]
  have hC : 0 ≤ (1 / 3 : ℝ) * (1 / (1 - α ^ 2) + 4 * T) := by positivity
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt hC, rawOrbitH2ₗ, LinearMap.coe_mk, AddHom.coe_mk, MemLp.norm_toLp_sq]
  exact proposition_2_2_h2_integrability_of_domain hα hT w.2

/-- Continuous linear extension of the `H²`-valued Kawahara orbit
`u₀ ↦ S(·) u₀ ∈ L²(0, T; H²(I))` from `D(A)` to all `u₀ ∈ L²(I)` for `|α| < 1` and `T > 0`. -/
def orbitL2H2 (α : ℝ) (hα : |α| < 1) (T : ℝ) (_hT : 0 < T) :
    L2Space →L[ℝ] Lp (HkSpace 2) 2 (volume.restrict (Set.Ioo 0 T)) :=
  (rawOrbitH2ₗ α hα T).extendOfNorm (domainEmbedₗ α)

/-- On classical data `w₀ ∈ H⁵_α(I)`, `orbitL2H2` agrees almost everywhere on `(0, T)` with
`classicalOrbitH2 α hα w₀`. -/
theorem orbitL2H2_of_domain {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T)
    {w₀ : HkSpace 5} (hw₀ : w₀ ∈ hkAlphaSubmodule α 5) :
    (orbitL2H2 α hα T hT (valueHkL 5 w₀) : ℝ → HkSpace 2) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      classicalOrbitH2 α hα w₀ := by
  have heq : orbitL2H2 α hα T hT (domainEmbedₗ α ⟨w₀, hw₀⟩) = rawOrbitH2ₗ α hα T ⟨w₀, hw₀⟩ :=
    LinearMap.extendOfNorm_eq (denseRange_domainEmbedₗ α)
      ⟨_, norm_rawOrbitH2ₗ_le hα hT⟩ ⟨w₀, hw₀⟩
  change (orbitL2H2 α hα T hT (domainEmbedₗ α ⟨w₀, hw₀⟩) : ℝ → HkSpace 2) =ᵐ[_] _
  rw [heq]
  exact (memLp_continuous_Ioo (cont_classicalOrbitH2 hα w₀) T).coeFn_toLp

/-- Dispersive `L²(0, T; H²(I))` Kato smoothing bound for arbitrary `u₀ ∈ L²(I)`. -/
theorem proposition_2_2_h2_integrability {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T)
    (u₀ : L2Space) :
    ‖orbitL2H2 α hα T hT u₀‖ ≤
      Real.sqrt ((1 / 3) * (1 / (1 - α ^ 2) + 4 * T)) * ‖u₀‖ :=
  LinearMap.norm_extendOfNorm_apply_le (denseRange_domainEmbedₗ α) _
    (norm_rawOrbitH2ₗ_le hα hT) u₀

/-- Almost everywhere on `(0, T)`, `orbitL2H2 α hα T hT u₀ t` belongs to `H²_α(I)`. -/
theorem orbitL2H2_mem_hkAlphaSubmodule_ae {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T)
    (u₀ : L2Space) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      orbitL2H2 α hα T hT u₀ t ∈ hkAlphaSubmodule α 2 := by
  let μ := volume.restrict (Set.Ioo 0 T)
  have htrace_zero : ∀ L : HkSpace 2 →L[ℝ] ℝ,
      (∀ w : HkAlphaSpace α 5, ∀ t, L (classicalOrbitH2 α hα w.1 t) = 0) →
        ∀ᵐ t ∂μ, L (orbitL2H2 α hα T hT u₀ t) = 0 := fun L hL ↦ by
    have hclm_eq : L.compLpL 2 μ (orbitL2H2 α hα T hT u₀) = 0 := by
      have hclosed : IsClosed { u : L2Space | L.compLpL 2 μ (orbitL2H2 α hα T hT u) = 0 } :=
        isClosed_eq ((L.compLpL 2 μ).continuous.comp (orbitL2H2 α hα T hT).continuous)
          continuous_const
      refine (denseRange_domainEmbedₗ α).induction_on u₀ hclosed fun w ↦ ?_
      apply Lp.ext_iff.mpr
      filter_upwards [L.coeFn_compLpL (orbitL2H2 α hα T hT (domainEmbedₗ α w)),
        orbitL2H2_of_domain hα hT w.2, Lp.coeFn_zero ℝ 2 μ] with t ht1 ht2 hz
      have ht2' : orbitL2H2 α hα T hT (domainEmbedₗ α w) t = classicalOrbitH2 α hα w.1 t := ht2
      rw [ht1, ht2', hL w t, hz, Pi.zero_apply]
    filter_upwards [L.coeFn_compLpL (orbitL2H2 α hα T hT u₀), Lp.coeFn_zero ℝ 2 μ] with t ht hz
    have ht' : (L.compLpL 2 μ (orbitL2H2 α hα T hT u₀)) t = L (orbitL2H2 α hα T hT u₀ t) := ht
    rw [← ht', hclm_eq, hz, Pi.zero_apply]
  have h00 : ∀ᵐ t ∂μ, traceZeroL 0 2 (by decide) (orbitL2H2 α hα T hT u₀ t) = 0 :=
    htrace_zero _ fun w t ↦
      (mem_hkAlphaSubmodule_two_iff.mp (hk5ToHk2L_mem_hkAlphaSubmodule
        (classicalOrbit_mem_hkAlphaSubmodule hα w.1 t))).1
  have h01 : ∀ᵐ t ∂μ, traceOneL 0 2 (by decide) (orbitL2H2 α hα T hT u₀ t) = 0 :=
    htrace_zero _ fun w t ↦
      (mem_hkAlphaSubmodule_two_iff.mp (hk5ToHk2L_mem_hkAlphaSubmodule
        (classicalOrbit_mem_hkAlphaSubmodule hα w.1 t))).2.1
  have h10 : ∀ᵐ t ∂μ, traceZeroL 1 2 (by decide) (orbitL2H2 α hα T hT u₀ t) = 0 :=
    htrace_zero _ fun w t ↦
      (mem_hkAlphaSubmodule_two_iff.mp (hk5ToHk2L_mem_hkAlphaSubmodule
        (classicalOrbit_mem_hkAlphaSubmodule hα w.1 t))).2.2.1
  have h11 : ∀ᵐ t ∂μ, traceOneL 1 2 (by decide) (orbitL2H2 α hα T hT u₀ t) = 0 :=
    htrace_zero _ fun w t ↦
      (mem_hkAlphaSubmodule_two_iff.mp (hk5ToHk2L_mem_hkAlphaSubmodule
        (classicalOrbit_mem_hkAlphaSubmodule hα w.1 t))).2.2.2
  filter_upwards [h00, h01, h10, h11] with t ha hb hc hd
  exact mem_hkAlphaSubmodule_two_iff.mpr ⟨ha, hb, hc, hd⟩

private def rawL2OrbitL (α : ℝ) (hα : |α| < 1) (T : ℝ) (hT : 0 < T) :
    L2Space →L[ℝ] Lp L2Space 2 (volume.restrict (Set.Ioo 0 T)) :=
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  LinearMap.mkContinuous
    { toFun := fun u₀ ↦
        (memLp_continuous_Ioo (S.continuous_realOperator_apply u₀) T).toLp
          (fun t ↦ S.realOperator t u₀)
      map_add' := fun u v ↦ by
        apply Lp.ext_iff.mpr
        have hmu := memLp_continuous_Ioo (S.continuous_realOperator_apply u) T
        have hmv := memLp_continuous_Ioo (S.continuous_realOperator_apply v) T
        have hmuv := memLp_continuous_Ioo (S.continuous_realOperator_apply (u + v)) T
        filter_upwards [hmuv.coeFn_toLp, Lp.coeFn_add (hmu.toLp _) (hmv.toLp _),
          hmu.coeFn_toLp, hmv.coeFn_toLp] with t h1 ha hu hv
        rw [h1, ha, Pi.add_apply, hu, hv, map_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext_iff.mpr
        have hmu := memLp_continuous_Ioo (S.continuous_realOperator_apply u) T
        have hmcu := memLp_continuous_Ioo (S.continuous_realOperator_apply (c • u)) T
        filter_upwards [hmcu.coeFn_toLp, Lp.coeFn_smul c (hmu.toLp _), hmu.coeFn_toLp]
          with t h1 hs hu
        rw [RingHom.id_apply, h1, hs, Pi.smul_apply, hu, map_smul] }
    (Real.sqrt T)
    (fun u₀ ↦ by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have hmu := memLp_continuous_Ioo (S.continuous_realOperator_apply u₀) T
      change ‖hmu.toLp _‖ ^ 2 ≤ (Real.sqrt T * ‖u₀‖) ^ 2
      rw [mul_pow, Real.sq_sqrt hT.le, hmu.norm_toLp_sq]
      have hconst : IntegrableOn (fun _ : ℝ ↦ ‖u₀‖ ^ 2) (Set.Ioo 0 T) volume :=
        integrableOn_const (hs := by simp)
      have hle : ∫ t in Set.Ioo 0 T, ‖S.realOperator t u₀‖ ^ 2 ≤
          ∫ _ in Set.Ioo 0 T, ‖u₀‖ ^ 2 := by
        refine setIntegral_mono_on
          ((((S.continuous_realOperator_apply u₀).norm.pow
            2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
          hconst measurableSet_Ioo fun t ht ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (proposition_2_2_contraction hα ht.1.le u₀) 2
      simpa [Real.volume_real_Ioo, hT.le] using hle)

/-- Almost everywhere on `(0, T)`, `valueHkL 2 (orbitL2H2 α hα T hT u₀ t) = S(t) u₀`. -/
theorem valueHkL_orbitL2H2_ae {α : ℝ} (hα : |α| < 1) {T : ℝ} (hT : 0 < T) (u₀ : L2Space) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      valueHkL 2 (orbitL2H2 α hα T hT u₀ t) =
        (kawaharaSemigroup α hα).toStronglyContinuousSemigroup.realOperator t u₀ := by
  let μ := volume.restrict (Set.Ioo 0 T)
  let S := (kawaharaSemigroup α hα).toStronglyContinuousSemigroup
  have heq : (valueHkL 2).compLpL 2 μ (orbitL2H2 α hα T hT u₀) = rawL2OrbitL α hα T hT u₀ := by
    have hclosed : IsClosed { u : L2Space |
        (valueHkL 2).compLpL 2 μ (orbitL2H2 α hα T hT u) = rawL2OrbitL α hα T hT u } :=
      isClosed_eq (((valueHkL 2).compLpL 2 μ).continuous.comp (orbitL2H2 α hα T hT).continuous)
        (rawL2OrbitL α hα T hT).continuous
    refine (denseRange_domainEmbedₗ α).induction_on u₀ hclosed fun w ↦ ?_
    apply Lp.ext_iff.mpr
    have hmw := memLp_continuous_Ioo (S.continuous_realOperator_apply (domainEmbedₗ α w)) T
    filter_upwards [(valueHkL 2).coeFn_compLpL (orbitL2H2 α hα T hT (domainEmbedₗ α w)),
      orbitL2H2_of_domain hα hT w.2, hmw.coeFn_toLp] with t ht1 ht2 ht3
    have ht2' : orbitL2H2 α hα T hT (domainEmbedₗ α w) t = classicalOrbitH2 α hα w.1 t := ht2
    have ht3' : rawL2OrbitL α hα T hT (domainEmbedₗ α w) t =
        S.realOperator t (domainEmbedₗ α w) := ht3
    rw [ht1, ht2', ht3']
    change valueHkL 2 (hk5ToHk2L (classicalOrbit α hα w.1 t)) = _
    rw [← iteratedDerivLpL_zero 2, iteratedDerivLpL_hk5ToHk2L 0 (Nat.zero_le 2),
      iteratedDerivLpL_zero]
    exact valueHkL_classicalOrbit hα w.2 t
  have hmu := memLp_continuous_Ioo (S.continuous_realOperator_apply u₀) T
  filter_upwards [(valueHkL 2).coeFn_compLpL (orbitL2H2 α hα T hT u₀), hmu.coeFn_toLp]
    with t ht1 ht2
  have ht1' : ((valueHkL 2).compLpL 2 μ (orbitL2H2 α hα T hT u₀)) t =
      valueHkL 2 (orbitL2H2 α hα T hT u₀ t) := ht1
  have ht2' : rawL2OrbitL α hα T hT u₀ t = S.realOperator t u₀ := ht2
  rw [← ht1', heq, ht2']

end Papers.arxiv_2205_12200
