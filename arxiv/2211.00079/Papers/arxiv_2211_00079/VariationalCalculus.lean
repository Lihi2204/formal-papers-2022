module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amit Acharya, "A dual variational principle for nonlinear dislocation dynamics",
arXiv:2211.00079 (2022-10-27), https://arxiv.org/abs/2211.00079. Original paper copyright
(c) 2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Papers.arxiv_2211_00079.SpacetimePartials

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Spacetime Variational Calculus on $\mathbb{R}^d \times \mathbb{R}$

This module develops the spacetime integration-by-parts, parametric integral differentiation,
calculus-of-variations fundamental lemmas, and concrete full-support Gauss--Green boundary domain
realizations on $\mathbb{R}^d \times \mathbb{R}$ (`EuclideanSpace ℝ (Fin d) × ℝ`) used across the
dual variational formulations of nonlinear dislocation mechanics, linear dislocation mechanics, and
initial-boundary value PDE systems in `arXiv:2211.00079`.

## Main declarations

* `integral_prod_timePartial_add`, `integral_prod_spacePartial_add`,
  `integral_prod_mul_timePartial`, `integral_prod_mul_spacePartial`: spacetime integration-by-parts
  identities on $\Omega \times (0, T)$ for $C^1$ fields on open product neighborhoods
  $U \times J \supseteq \overline{\Omega} \times [0, T]$ over bounded Gauss--Green domains, along
  with endpoint-vanishing, boundary-vanishing, and compact-support specializations and parametric
  integral differentiation (`hasDerivAt_integral_prod_of_continuousOn`).
* `eq_zero_on_of_integral_contDiff_mul_eq_zero`, `eq_zero_on_prod_of_integral_contDiff_mul_eq_zero`,
  `HasFullSupportBoundaryMeasure`, `eq_zero_on_frontier_prod_of_integral_mul_eq_zero`,
  `eq_zero_of_forall_mul_outwardNormal_eq_zero`: spatial, spacetime interior, and lateral boundary
  fundamental lemmas of the calculus of variations against smooth compactly supported test
  functions.
* `IooGaussGreenBundle`, `isGaussGreenBoundaryDomain_Ioo`, `hasFullSupportBoundaryMeasure_Ioo`,
  `hasFullSupportBoundaryMeasure_ball3`: concrete Gauss--Green boundary domains with full-support
  boundary measures in dimensions $d = 1$ (open intervals) and $d = 3$ (Euclidean balls).

## Source correspondence

Supports the spacetime first-variation and Euler--Lagrange derivations in
`Dislocations_dual.tex`:
* `\label{sec:dual_finite_disloc}`, `\label{eq:var_SH}`: spacetime integration by
  parts and interior fundamental lemma for boundary-vanishing dual variations.
* `\label{sec:dual_lin_disloc}`, `\label{eq:lin_FDM}`: Legendre-dual first variation and
  Euler--Lagrange recovery for linear dislocation mechanics.
* `\label{sec:nonlin_bc}`, `\label{eq:S_ibvp}`: spacetime
  and boundary integration by parts on $\Omega \times (0, T)$ for $1 \le d \le 3$, initial-time
  and lateral-boundary Euler--Lagrange extraction, and concrete domain realizations.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2211_00079

/-! ### Spacetime Divergence and Integration by Parts on `Ω ×ˢ Ioo 0 T` -/

section SpacetimeIntegrationByParts

variable {d : ℕ}

private lemma ae_restrict_mem_closure {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) (s : Set E) : ∀ᵐ x ∂(μ.restrict s), x ∈ closure s := by
  have hemp : (closure s)ᶜ ∩ s = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨hxc, hxs⟩ ↦ hxc (subset_closure hxs)
  rw [ae_iff, show {x | x ∉ closure s} = (closure s)ᶜ from rfl,
    Measure.restrict_apply isClosed_closure.measurableSet.compl, hemp, measure_empty]

private lemma exists_global_contDiff_extension_prod {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {J : Set ℝ} {T : ℝ} (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hJ : IsOpen J)
    (hsub : closure Ω ×ˢ Icc 0 T ⊆ U ×ˢ J)
    {u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (U ×ˢ J)) :
    ∃ uExt : EuclideanSpace ℝ (Fin d) × ℝ → ℝ, ContDiff ℝ 1 uExt ∧ HasCompactSupport uExt ∧
      ∀ p ∈ closure Ω ×ˢ Icc 0 T, uExt =ᶠ[𝓝 p] u := by
  obtain ⟨χ, hχ_smooth, _, hχ_one, hχ_cpt, hχ_supp⟩ :=
    (hΩ_bdd.isCompact_closure.prod isCompact_Icc).exists_contDiff_cutoff (hU.prod hJ) hsub
  refine ⟨fun p ↦ χ p • u p, hu.contDiff_smul_of_tsupport_subset (hU.prod hJ)
    (hχ_smooth.of_le (by simp)).contDiffOn hχ_supp, hχ_cpt.smul_right, fun p hp ↦ ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp (hχ_one hp)] with q (hq : χ q = 1); simp [hq]

/-- Continuous functions on `closure Ω ×ˢ Icc 0 T` for bounded `Ω` are integrable over
`Ω ×ˢ Ioo 0 T`. -/
theorem integrableOn_prod_of_continuousOn {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 T)) : IntegrableOn f (Ω ×ˢ Ioo 0 T) volume :=
  (hf.integrableOn_compact (hΩ_bdd.isCompact_closure.prod isCompact_Icc)).mono_set
    (prod_mono subset_closure Ioo_subset_Icc_self)

/-- Continuous functions on `closure Ω` for bounded `Ω` are integrable over `Ω`. -/
theorem integrableOn_of_continuousOn_closure {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn g (closure Ω)) : IntegrableOn g Ω volume :=
  (hg.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure

/-- On a bounded `IsGaussGreenBoundaryDomain`, continuous functions on `frontier Ω ×ˢ Icc 0 T`
multiplied by `D.outwardNormal y i` have integrable boundary slice integrals over `Ioo 0 T`. -/
theorem integrableOn_Ioo_integral_frontier_normal {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {D : MeasureTheory.GaussGreenBundle d} (hΩ_bdd : Bornology.IsBounded Ω)
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D) {T : ℝ} (i : Fin d)
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hg : ContinuousOn g (frontier Ω ×ˢ Icc 0 T)) :
    IntegrableOn (fun t ↦ ∫ y in frontier Ω, g (y, t) * D.outwardNormal y i ∂D.boundaryMeasure)
      (Ioo 0 T) volume := by
  obtain ⟨_, _, _, hfin_bd, _, hmeas_ν, hunit_ν, _⟩ :=
    MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hD
  obtain ⟨C, hC⟩ := ((hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).prod isCompact_Icc).exists_bound_of_continuousOn hg
  let μ_fr := D.boundaryMeasure.restrict (frontier Ω)
  let ν_t := (volume : Measure ℝ).restrict (Ioo 0 T)
  have : IsFiniteMeasure μ_fr := inferInstance
  have : IsFiniteMeasure ν_t := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  have hjoint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      g p * D.outwardNormal p.1 i) (μ_fr.prod ν_t) := by
    have hg_meas : AEStronglyMeasurable g (μ_fr.prod ν_t) := by
      rw [Measure.prod_restrict]
      exact (hg.aestronglyMeasurable (isClosed_frontier.measurableSet.prod measurableSet_Icc)
        ).mono_set (prod_mono subset_rfl Ioo_subset_Icc_self)
    refine Integrable.mono' (integrable_const C) (hg_meas.mul
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hmeas_ν).comp
        measurable_fst).aestronglyMeasurable)) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (isClosed_frontier.measurableSet.prod measurableSet_Ioo)]
      with p hp
    have hni := (PiLp.norm_apply_le (D.outwardNormal p.1) i).trans_eq (hunit_ν p.1 hp.1)
    calc ‖g p * D.outwardNormal p.1 i‖ = ‖g p‖ * ‖D.outwardNormal p.1 i‖ := norm_mul _ _
      _ ≤ ‖g p‖ * 1 := mul_le_mul_of_nonneg_left hni (norm_nonneg _)
      _ ≤ C := by rw [mul_one]; exact hC p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
  exact hjoint.integral_prod_right

/-- **Spacetime temporal integration by parts (product-derivative form)** on `Ω ×ˢ Ioo 0 T` for
functions of class `C¹` on an open product neighborhood `U ×ˢ J ⊇ closure Ω ×ˢ Icc 0 T`. -/
theorem integral_prod_timePartial_add {Ω U : Set (EuclideanSpace ℝ (Fin d))} {J : Set ℝ} {T : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 < T) (hU : IsOpen U) (hJ : IsOpen J)
    (hsub : closure Ω ×ˢ Icc 0 T ⊆ U ×ˢ J) {u v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (U ×ˢ J)) (hv : ContDiffOn ℝ 1 v (U ×ˢ J)) :
    ∫ p in Ω ×ˢ Ioo 0 T, (u p * timePartial v p + timePartial u p * v p) =
      (∫ x in Ω, u (x, T) * v (x, T)) - ∫ x in Ω, u (x, 0) * v (x, 0) := by
  obtain ⟨uExt, huExt, _, huEq⟩ := exists_global_contDiff_extension_prod hΩ_bdd hU hJ hsub hu
  obtain ⟨vExt, hvExt, _, hvEq⟩ := exists_global_contDiff_extension_prod hΩ_bdd hU hJ hsub hv
  have hcl_sub : closure (Ω ×ˢ Ioo 0 T) ⊆ closure Ω ×ˢ Icc 0 T :=
    closure_prod_eq.subset.trans (prod_mono subset_rfl (closure_Ioo hT.ne).subset)
  have hlhs_eq : ∫ p in Ω ×ˢ Ioo 0 T, (u p * timePartial v p + timePartial u p * v p) =
      ∫ p in Ω ×ˢ Ioo 0 T, (uExt p * timePartial vExt p + timePartial uExt p * vExt p) := by
    refine integral_congr_ae ((ae_restrict_mem_closure volume _).mono fun p hp ↦ ?_)
    dsimp only; have hpK := hcl_sub hp
    rw [(huEq p hpK).self_of_nhds, (hvEq p hpK).self_of_nhds,
      timePartial_congr_nhds (huEq p hpK), timePartial_congr_nhds (hvEq p hpK)]
  have hrhs_T : ∫ x in Ω, u (x, T) * v (x, T) = ∫ x in Ω, uExt (x, T) * vExt (x, T) :=
    integral_congr_ae ((ae_restrict_mem_closure volume Ω).mono fun x hx ↦ by
      dsimp only; have hxK : (x, T) ∈ closure Ω ×ˢ Icc 0 T := ⟨hx, right_mem_Icc.mpr hT.le⟩
      rw [(huEq (x, T) hxK).self_of_nhds, (hvEq (x, T) hxK).self_of_nhds])
  have hrhs_0 : ∫ x in Ω, u (x, 0) * v (x, 0) = ∫ x in Ω, uExt (x, 0) * vExt (x, 0) :=
    integral_congr_ae ((ae_restrict_mem_closure volume Ω).mono fun x hx ↦ by
      dsimp only; have hxK : (x, 0) ∈ closure Ω ×ˢ Icc 0 T := ⟨hx, left_mem_Icc.mpr hT.le⟩
      rw [(huEq (x, 0) hxK).self_of_nhds, (hvEq (x, 0) hxK).self_of_nhds])
  rw [hlhs_eq, hrhs_T, hrhs_0]
  let g := fun p ↦ uExt p * timePartial vExt p + timePartial uExt p * vExt p
  have hg_cont : Continuous g :=
    (huExt.continuous.mul (contDiff_timePartial hvExt (m := 0) (by norm_num)).continuous).add
      ((contDiff_timePartial huExt (m := 0) (by norm_num)).continuous.mul hvExt.continuous)
  have hg_int := integrableOn_prod_of_continuousOn (Ω := Ω) (T := T) hΩ_bdd hg_cont.continuousOn
  rw [Measure.volume_eq_prod, setIntegral_prod g (by rwa [← Measure.volume_eq_prod])]
  have hslice : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ t in Ioo 0 T, g (x, t) = uExt (x, T) * vExt (x, T) - uExt (x, 0) * vExt (x, 0) := fun x ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ uExt (x, s) * vExt (x, s))
      (f' := fun s ↦ g (x, s)) (fun t _ ↦ ?_)
      ((hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 T)
    have hdu : HasDerivAt (fun s ↦ uExt (x, s)) (timePartial uExt (x, t)) t := by
      rw [timePartial_apply]
      exact (differentiableAt_timeSlice (huExt.differentiable one_ne_zero (x, t))).hasDerivAt
    have hdv : HasDerivAt (fun s ↦ vExt (x, s)) (timePartial vExt (x, t)) t := by
      rw [timePartial_apply]
      exact (differentiableAt_timeSlice (hvExt.differentiable one_ne_zero (x, t))).hasDerivAt
    simpa only [g, add_comm (timePartial uExt (x, t) * vExt (x, t))] using hdu.fun_mul hdv
  simp_rw [hslice]
  exact integral_sub
    (integrableOn_of_continuousOn_closure hΩ_bdd ((huExt.continuous.mul hvExt.continuous).comp
      (continuous_id.prodMk continuous_const)).continuousOn)
    (integrableOn_of_continuousOn_closure hΩ_bdd ((huExt.continuous.mul hvExt.continuous).comp
      (continuous_id.prodMk continuous_const)).continuousOn)

/-- **Spacetime spatial integration by parts (product-derivative form)** on `Ω ×ˢ Ioo 0 T` for
functions of class `C¹` on an open product neighborhood `U ×ˢ J ⊇ closure Ω ×ˢ Icc 0 T` over a
bounded `IsGaussGreenBoundaryDomain`. -/
theorem integral_prod_spacePartial_add {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {D : MeasureTheory.GaussGreenBundle d} {J : Set ℝ} {T : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (hT : 0 < T) (hU : IsOpen U) (hJ : IsOpen J) (hsub : closure Ω ×ˢ Icc 0 T ⊆ U ×ˢ J)
    (i : Fin d) {u v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (U ×ˢ J)) (hv : ContDiffOn ℝ 1 v (U ×ˢ J)) :
    ∫ p in Ω ×ˢ Ioo 0 T, (u p * spacePartial i v p + spacePartial i u p * v p) =
      ∫ t in Ioo 0 T, ∫ y in frontier Ω,
        u (y, t) * v (y, t) * D.outwardNormal y i ∂D.boundaryMeasure := by
  obtain ⟨uExt, huExt, _, huEq⟩ := exists_global_contDiff_extension_prod hΩ_bdd hU hJ hsub hu
  obtain ⟨vExt, hvExt, _, hvEq⟩ := exists_global_contDiff_extension_prod hΩ_bdd hU hJ hsub hv
  have hcl_sub : closure (Ω ×ˢ Ioo 0 T) ⊆ closure Ω ×ˢ Icc 0 T :=
    closure_prod_eq.subset.trans (prod_mono subset_rfl (closure_Ioo hT.ne).subset)
  have hlhs_eq : ∫ p in Ω ×ˢ Ioo 0 T, (u p * spacePartial i v p + spacePartial i u p * v p) =
      ∫ p in Ω ×ˢ Ioo 0 T, (uExt p * spacePartial i vExt p + spacePartial i uExt p * vExt p) := by
    refine integral_congr_ae ((ae_restrict_mem_closure volume _).mono fun p hp ↦ ?_)
    dsimp only; have hpK := hcl_sub hp
    rw [(huEq p hpK).self_of_nhds, (hvEq p hpK).self_of_nhds,
      spacePartial_congr_nhds i (huEq p hpK), spacePartial_congr_nhds i (hvEq p hpK)]
  have hrhs_eq : (∫ t in Ioo 0 T, ∫ y in frontier Ω,
        u (y, t) * v (y, t) * D.outwardNormal y i ∂D.boundaryMeasure) =
      ∫ t in Ioo 0 T, ∫ y in frontier Ω,
        uExt (y, t) * vExt (y, t) * D.outwardNormal y i ∂D.boundaryMeasure :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ by
        have hyK : (y, t) ∈ closure Ω ×ˢ Icc 0 T :=
          ⟨frontier_subset_closure hy, Ioo_subset_Icc_self ht⟩
        rw [(huEq (y, t) hyK).self_of_nhds, (hvEq (y, t) hyK).self_of_nhds]
  rw [hlhs_eq, hrhs_eq]
  let g := fun p ↦ uExt p * spacePartial i vExt p + spacePartial i uExt p * vExt p
  have hg_cont : Continuous g :=
    (huExt.continuous.mul (contDiff_spacePartial hvExt (m := 0) (by norm_num) i).continuous).add
      ((contDiff_spacePartial huExt (m := 0) (by norm_num) i).continuous.mul hvExt.continuous)
  have hg_int : Integrable g ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact integrableOn_prod_of_continuousOn hΩ_bdd hg_cont.continuousOn
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm g hg_int]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (uExt (x, t) * vExt (x, t)) • EuclideanSpace.single i 1
  have hF_cd : ContDiff ℝ 1 F :=
    (((huExt.mul hvExt).comp (contDiff_id.prodMk contDiff_const)).smul contDiff_const)
  have hGG_F := ((MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2 F hF_cd).2.2
  have hdiv_eq : ∀ x, MeasureTheory.fderivDivergence F x = g (x, t) := fun x ↦ by
    rw [MeasureTheory.fderivDivergence_apply]
    have hterm : ∀ j : Fin d, fderiv ℝ (fun y ↦ F y j) x (EuclideanSpace.single j 1) =
        if j = i then g (x, t) else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        have hfun : (fun y ↦ F y j) = fun y ↦ uExt (y, t) * vExt (y, t) := funext fun y ↦ by
          change (uExt (y, t) * vExt (y, t)) * Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) j = _; simp
        rw [hfun]; simp only [ite_true]
        have hm := spacePartial_mul (p := (x, t)) j
          (differentiableAt_spaceSlice (huExt.differentiable one_ne_zero (x, t)))
          (differentiableAt_spaceSlice (hvExt.differentiable one_ne_zero (x, t)))
        rw [spacePartial_apply] at hm
        simpa only [g, add_comm (spacePartial j uExt (x, t) * vExt (x, t))] using hm
      · have hfun : (fun y ↦ F y j) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by
          change (uExt (y, t) * vExt (y, t)) * Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) j = 0
          simp [Pi.single_eq_of_ne hji]
        simp [hfun, hji]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hflux_eq : ∀ y, ⟪F y, D.outwardNormal y⟫_ℝ = uExt (y, t) * vExt (y, t) * D.outwardNormal y i
    := fun y ↦ by simp [F, PiLp.inner_apply, PiLp.single_apply]; ring
  simpa only [hdiv_eq, hflux_eq] using hGG_F

/-- **Spacetime temporal integration by parts (transferring `timePartial` from `v` to `u`)** on
`Ω ×ˢ Ioo 0 T`. -/
theorem integral_prod_mul_timePartial {Ω U : Set (EuclideanSpace ℝ (Fin d))} {J : Set ℝ} {T : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 < T) (hU : IsOpen U) (hJ : IsOpen J)
    (hsub : closure Ω ×ˢ Icc 0 T ⊆ U ×ˢ J) {u v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (U ×ˢ J)) (hv : ContDiffOn ℝ 1 v (U ×ˢ J)) :
    ∫ p in Ω ×ˢ Ioo 0 T, u p * timePartial v p =
      (∫ x in Ω, u (x, T) * v (x, T)) - (∫ x in Ω, u (x, 0) * v (x, 0)) -
        ∫ p in Ω ×ˢ Ioo 0 T, timePartial u p * v p := by
  have hint1 : IntegrableOn (fun p ↦ u p * timePartial v p) (Ω ×ˢ Ioo 0 T) volume :=
    integrableOn_prod_of_continuousOn hΩ_bdd
      ((hu.continuousOn.mul (continuousOn_timePartial hU hJ hv)).mono hsub)
  have hint2 : IntegrableOn (fun p ↦ timePartial u p * v p) (Ω ×ˢ Ioo 0 T) volume :=
    integrableOn_prod_of_continuousOn hΩ_bdd
      (((continuousOn_timePartial hU hJ hu).mul hv.continuousOn).mono hsub)
  have hadd := integral_prod_timePartial_add hΩ_bdd hT hU hJ hsub hu hv
  rw [integral_add hint1 hint2] at hadd; linarith

/-- **Spacetime spatial integration by parts (transferring `spacePartial i` from `v` to `u`)** on
`Ω ×ˢ Ioo 0 T`. -/
theorem integral_prod_mul_spacePartial {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {D : MeasureTheory.GaussGreenBundle d} {J : Set ℝ} {T : ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (hT : 0 < T) (hU : IsOpen U) (hJ : IsOpen J) (hsub : closure Ω ×ˢ Icc 0 T ⊆ U ×ˢ J)
    (i : Fin d) {u v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (U ×ˢ J)) (hv : ContDiffOn ℝ 1 v (U ×ˢ J)) :
    ∫ p in Ω ×ˢ Ioo 0 T, u p * spacePartial i v p =
      (∫ t in Ioo 0 T, ∫ y in frontier Ω,
          u (y, t) * v (y, t) * D.outwardNormal y i ∂D.boundaryMeasure) -
        ∫ p in Ω ×ˢ Ioo 0 T, spacePartial i u p * v p := by
  have hint1 : IntegrableOn (fun p ↦ u p * spacePartial i v p) (Ω ×ˢ Ioo 0 T) volume :=
    integrableOn_prod_of_continuousOn hΩ_bdd
      ((hu.continuousOn.mul (continuousOn_spacePartial i hU hJ hv)).mono hsub)
  have hint2 : IntegrableOn (fun p ↦ spacePartial i u p * v p) (Ω ×ˢ Ioo 0 T) volume :=
    integrableOn_prod_of_continuousOn hΩ_bdd
      (((continuousOn_spacePartial i hU hJ hu).mul hv.continuousOn).mono hsub)
  have hadd := integral_prod_spacePartial_add hΩ_bdd hD hT hU hJ hsub i hu hv
  rw [integral_add hint1 hint2] at hadd; linarith

/-- Temporal integration by parts when `v` vanishes at `t = T` on `closure Ω`. -/
theorem integral_prod_mul_timePartial_of_eq_zero_top {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {J : Set ℝ} {T : ℝ} (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 < T) (hU : IsOpen U)
    (hJ : IsOpen J) (hsub : closure Ω ×ˢ Icc 0 T ⊆ U ×ˢ J) {u v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (U ×ˢ J)) (hv : ContDiffOn ℝ 1 v (U ×ˢ J))
    (hvT : ∀ x ∈ closure Ω, v (x, T) = 0) :
    ∫ p in Ω ×ˢ Ioo 0 T, u p * timePartial v p =
      -(∫ x in Ω, u (x, 0) * v (x, 0)) - ∫ p in Ω ×ˢ Ioo 0 T, timePartial u p * v p := by
  rw [integral_prod_mul_timePartial hΩ_bdd hT hU hJ hsub hu hv,
    integral_eq_zero_of_ae ((ae_restrict_mem_closure volume Ω).mono fun x hx ↦ by simp [hvT x hx]),
    zero_sub]

/-- Temporal integration by parts when `v` vanishes at both `t = 0` and `t = T` on `closure Ω`. -/
theorem integral_prod_mul_timePartial_of_eq_zero_endpoints {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {J : Set ℝ} {T : ℝ} (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 < T) (hU : IsOpen U)
    (hJ : IsOpen J) (hsub : closure Ω ×ˢ Icc 0 T ⊆ U ×ˢ J) {u v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (U ×ˢ J)) (hv : ContDiffOn ℝ 1 v (U ×ˢ J))
    (hv0 : ∀ x ∈ closure Ω, v (x, 0) = 0) (hvT : ∀ x ∈ closure Ω, v (x, T) = 0) :
    ∫ p in Ω ×ˢ Ioo 0 T, u p * timePartial v p = -∫ p in Ω ×ˢ Ioo 0 T, timePartial u p * v p := by
  rw [integral_prod_mul_timePartial_of_eq_zero_top hΩ_bdd hT hU hJ hsub hu hv hvT,
    integral_eq_zero_of_ae ((ae_restrict_mem_closure volume Ω).mono fun x hx ↦ by simp [hv0 x hx]),
    neg_zero, zero_sub]

/-- Spatial integration by parts when `v` vanishes on `frontier Ω ×ˢ Ioo 0 T`. -/
theorem integral_prod_mul_spacePartial_of_eq_zero_frontier {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    {D : MeasureTheory.GaussGreenBundle d} {J : Set ℝ} {T : ℝ} (hΩ_bdd : Bornology.IsBounded Ω)
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D) (hT : 0 < T) (hU : IsOpen U) (hJ : IsOpen J)
    (hsub : closure Ω ×ˢ Icc 0 T ⊆ U ×ˢ J) (i : Fin d) {u v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (U ×ˢ J)) (hv : ContDiffOn ℝ 1 v (U ×ˢ J))
    (hvb : ∀ y ∈ frontier Ω, ∀ t ∈ Ioo 0 T, v (y, t) = 0) :
    ∫ p in Ω ×ˢ Ioo 0 T, u p * spacePartial i v p =
      -∫ p in Ω ×ˢ Ioo 0 T, spacePartial i u p * v p := by
  rw [integral_prod_mul_spacePartial hΩ_bdd hD hT hU hJ hsub i hu hv,
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ setIntegral_eq_zero_of_forall_eq_zero
      fun y hy ↦ by simp [hvb y hy t ht], zero_sub]

private lemma tsupport_timePartial_subset (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    tsupport (timePartial φ) ⊆ tsupport φ :=
  closure_minimal (fun p hp ↦ by
    by_contra h; exact hp ((timePartial_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp h)).trans
      (timePartial_zero p))) (isClosed_tsupport φ)

private lemma tsupport_spacePartial_subset (i : Fin d) (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    tsupport (spacePartial i φ) ⊆ tsupport φ :=
  closure_minimal (fun p hp ↦ by
    by_contra h
    exact hp ((spacePartial_congr_nhds i (notMem_tsupport_iff_eventuallyEq.mp h)).trans
      (spacePartial_zero i p))) (isClosed_tsupport φ)

private lemma integrableOn_mul_of_tsupport_subset {W : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hW : IsOpen W) {v ψ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hv : ContDiffOn ℝ 0 v W)
    (hψ : ContDiff ℝ 0 ψ) (hψ_cpt : HasCompactSupport ψ) (hψ_ts : tsupport ψ ⊆ W) :
    IntegrableOn (fun p ↦ v p * ψ p) W volume :=
  (((hv.contDiff_smul_of_tsupport_subset hW hψ.contDiffOn hψ_ts).continuous
    |>.integrable_of_hasCompactSupport hψ_cpt.smul_right).integrableOn).congr_fun
    (fun _ _ ↦ mul_comm _ _) hW.measurableSet

/-- Interior temporal integration by parts on an open cylinder `Ω ×ˢ Ioo 0 T` for `u` of class
`C¹` on `Ω ×ˢ Ioo 0 T` against `φ` of class `C¹` with compact support in `Ω ×ˢ Ioo 0 T`. -/
theorem integral_prod_mul_timePartial_of_tsupport_subset {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} (hΩ : IsOpen Ω) (hT : 0 < T) {u φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Ω ×ˢ Ioo 0 T)) (hφ : ContDiff ℝ 1 φ)
    (hφ_cpt : HasCompactSupport φ) (hφ_tsupp : tsupport φ ⊆ Ω ×ˢ Ioo 0 T) :
    ∫ p in Ω ×ˢ Ioo 0 T, u p * timePartial φ p =
      -∫ p in Ω ×ˢ Ioo 0 T, timePartial u p * φ p := by
  let W := Ω ×ˢ Ioo 0 T
  have hW : IsOpen W := hΩ.prod isOpen_Ioo
  let h : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ φ p * u p
  have hh_cd : ContDiff ℝ 1 h := hu.contDiff_smul_of_tsupport_subset hW hφ.contDiffOn hφ_tsupp
  have hh_tsupp : tsupport h ⊆ W := (tsupport_smul_subset_left φ u).trans hφ_tsupp
  have hd_cont : Continuous (timePartial h) :=
    (contDiff_timePartial hh_cd (m := 0) (by norm_num)).continuous
  have hd_int : Integrable (timePartial h) volume := hd_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hφ_cpt.smul_right
      ((subset_tsupport _).trans (tsupport_timePartial_subset h)))
  have htot : ∫ p in W, timePartial h p = 0 := by
    have hcompl : ∀ p ∉ W, timePartial h p = 0 := fun p hp ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hh_tsupp (tsupport_timePartial_subset h hm))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, Measure.volume_eq_prod,
      integral_prod (timePartial h) (by rwa [← Measure.volume_eq_prod])]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    have h0 : h (x, 0) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (hh_tsupp hm).2.1
    have hT0 : h (x, T) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl T (hh_tsupp hm).2.2
    have hcompl_t : ∀ t ∉ Ioc 0 T, timePartial h (x, t) = 0 := fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ ht
        ⟨(hh_tsupp (tsupport_timePartial_subset h hm)).2.1,
          (hh_tsupp (tsupport_timePartial_subset h hm)).2.2.le⟩
    change ∫ t, timePartial h (x, t) = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_t,
      ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ h (x, s))
        (f' := fun s ↦ timePartial h (x, s))
        (fun t _ ↦ (timePartial_apply h (x, t)).symm ▸
          (differentiableAt_timeSlice (hh_cd.differentiable one_ne_zero (x, t))).hasDerivAt)
        ((hd_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 T),
      hT0, h0, sub_self]
  have hpt : ∀ p ∈ W, timePartial h p = u p * timePartial φ p + timePartial u p * φ p := fun p hp ↦
    by simpa only [h, mul_comm (φ p), mul_comm (timePartial φ p)] using timePartial_mul
        (differentiableAt_timeSlice (hφ.differentiable one_ne_zero p))
        (differentiableAt_timeSlice ((hu.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero))
  have hts := tsupport_timePartial_subset φ
  have hint1 := integrableOn_mul_of_tsupport_subset hW (hu.of_le zero_le_one)
    (contDiff_timePartial hφ (m := 0) (by norm_num))
    (HasCompactSupport.of_support_subset_isCompact hφ_cpt ((subset_tsupport _).trans hts))
    (hts.trans hφ_tsupp)
  have hint2 := integrableOn_mul_of_tsupport_subset hW
    (contDiffOn_timePartial hu hW (m := 0) (by norm_num)) (hφ.of_le zero_le_one) hφ_cpt hφ_tsupp
  rw [setIntegral_congr_fun hW.measurableSet hpt, integral_add hint1 hint2] at htot; linarith

/-- Interior spatial integration by parts on an open cylinder `Ω ×ˢ Ioo 0 T` for `u` of class
`C¹` on `Ω ×ˢ Ioo 0 T` against `φ` of class `C¹` with compact support in `Ω ×ˢ Ioo 0 T`. -/
theorem integral_prod_mul_spacePartial_of_tsupport_subset {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} (hΩ : IsOpen Ω) (i : Fin d) {u φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Ω ×ˢ Ioo 0 T)) (hφ : ContDiff ℝ 1 φ)
    (hφ_cpt : HasCompactSupport φ) (hφ_tsupp : tsupport φ ⊆ Ω ×ˢ Ioo 0 T) :
    ∫ p in Ω ×ˢ Ioo 0 T, u p * spacePartial i φ p =
      -∫ p in Ω ×ˢ Ioo 0 T, spacePartial i u p * φ p := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
    let W := Ω ×ˢ Ioo 0 T
    have hW : IsOpen W := hΩ.prod isOpen_Ioo
    let h : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → ℝ := fun p ↦ φ p * u p
    have hh_cd : ContDiff ℝ 1 h := hu.contDiff_smul_of_tsupport_subset hW hφ.contDiffOn hφ_tsupp
    have hh_cpt : HasCompactSupport h := hφ_cpt.smul_right
    have hh_tsupp : tsupport h ⊆ W := (tsupport_smul_subset_left φ u).trans hφ_tsupp
    have hd_int : Integrable (spacePartial i h) volume :=
      (contDiff_spacePartial hh_cd (m := 0) (by norm_num)
        i).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hh_cpt
          ((subset_tsupport _).trans (tsupport_spacePartial_subset i h)))
    have htot : ∫ p in W, spacePartial i h p = 0 := by
      have hcompl : ∀ p ∉ W, spacePartial i h p = 0 := fun p hp ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦
          hp (hh_tsupp (tsupport_spacePartial_subset i h hm))
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, Measure.volume_eq_prod,
        integral_prod_symm (spacePartial i h) (by rwa [← Measure.volume_eq_prod])]
      refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
      let e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
        EuclideanSpace.equiv (Fin (n + 1)) ℝ
      let sl : ℝ →L[ℝ] (Fin (n + 1) → ℝ) :=
        ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i
      let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun z ↦ sl (h (e.symm z, t))
      have hf_cd : ContDiff ℝ 1 f :=
        sl.contDiff.comp (hh_cd.comp (e.symm.contDiff.prodMk contDiff_const))
      have hf_cpt : HasCompactSupport f := by
        have hslice_cpt : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ h (x, t)) :=
          HasCompactSupport.of_support_subset_isCompact (hh_cpt.image continuous_fst)
            fun x hx ↦ ⟨(x, t), subset_tsupport h hx, rfl⟩
        change HasCompactSupport ((sl ∘ fun x ↦ h (x, t)) ∘ e.toHomeomorph.symm)
        exact (hslice_cpt.comp_left (map_zero sl)).comp_homeomorph e.toHomeomorph.symm
      obtain ⟨_, hfz⟩ := MeasureTheory.integral_divergence_eq_zero hf_cd hf_cpt
      have hdiv_eq : ∀ z : Fin (n + 1) → ℝ,
          (∑ j : Fin (n + 1), fderiv ℝ f z (Pi.single j 1) j) = spacePartial i h (e.symm z, t) := by
        intro z
        have hterm : ∀ j : Fin (n + 1), fderiv ℝ f z (Pi.single j 1) j =
            if j = i then spacePartial i h (e.symm z, t) else 0 := fun j ↦ by
          let pj : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
          have hproj : HasFDerivAt (pj ∘ f) (pj.comp (fderiv ℝ f z)) z :=
            pj.hasFDerivAt.comp z (hf_cd.differentiable one_ne_zero z).hasFDerivAt
          by_cases hji : j = i
          · subst hji
            have hpjf : pj ∘ f = fun w ↦ h (e.symm w, t) := by funext w; simp [pj, f, sl]
            have hchain : HasFDerivAt (pj ∘ f)
                ((fderiv ℝ (fun x ↦ h (x, t)) (e.symm z)).comp e.symm.toContinuousLinearMap) z := by
              rw [hpjf]
              exact (differentiableAt_spaceSlice
                (hh_cd.differentiable one_ne_zero (e.symm z, t))).hasFDerivAt.comp z
                e.symm.hasFDerivAt
            have happ := DFunLike.congr_fun (hproj.unique hchain) (Pi.single j 1)
            have hsingle : e.symm (Pi.single j 1) = EuclideanSpace.single j 1 := by ext k; simp [e]
            simpa [pj, spacePartial_apply, hsingle] using happ
          · have hpjf : pj ∘ f = fun _ ↦ (0 : ℝ) := by
              funext w; simp [pj, f, sl, Pi.single_eq_of_ne hji]
            have h0 : HasFDerivAt (𝕜 := ℝ) (pj ∘ f) 0 z := by rw [hpjf]; exact hasFDerivAt_const 0 z
            simpa [pj, hji] using DFunLike.congr_fun (hproj.unique h0) (Pi.single j 1)
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      let me : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
        MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
      have hmp : MeasurePreserving me volume volume :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm
      change ∫ x, spacePartial i h (x, t) = 0
      rw [← hmp.integral_comp me.measurableEmbedding]
      simpa only [Function.comp_def, show ∀ z, me z = e.symm z from fun _ ↦ rfl, ← hdiv_eq]
        using hfz
    have hpt : ∀ p ∈ W,
        spacePartial i h p = u p * spacePartial i φ p + spacePartial i u p * φ p := fun p hp ↦
      by simpa only [h, mul_comm (φ p), mul_comm (spacePartial i φ p)] using spacePartial_mul i
          (differentiableAt_spaceSlice (hφ.differentiable one_ne_zero p))
          (differentiableAt_spaceSlice
            ((hu.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero))
    have hts := tsupport_spacePartial_subset i φ
    have hint1 := integrableOn_mul_of_tsupport_subset hW (hu.of_le zero_le_one)
      (contDiff_spacePartial hφ (m := 0) (by norm_num) i)
      (HasCompactSupport.of_support_subset_isCompact hφ_cpt ((subset_tsupport _).trans hts))
      (hts.trans hφ_tsupp)
    have hint2 := integrableOn_mul_of_tsupport_subset hW
      (contDiffOn_spacePartial hu hW (m := 0) (by norm_num) i)
      (hφ.of_le zero_le_one) hφ_cpt hφ_tsupp
    rw [setIntegral_congr_fun hW.measurableSet hpt, integral_add hint1 hint2] at htot; linarith

/-- **Differentiation under the spacetime integral** on `Ω ×ˢ Ioo 0 T` for bounded `Ω` when the
integrand and its parameter derivative are continuous on `u ×ˢ (closure Ω ×ˢ Icc 0 T)`. -/
theorem hasDerivAt_integral_prod_of_continuousOn {Ω : Set (EuclideanSpace ℝ (Fin d))} {T ε₀ : ℝ}
    {u : Set ℝ} (hΩ_bdd : Bornology.IsBounded Ω) (hu_open : IsOpen u) (hε₀ : ε₀ ∈ u)
    {Φ Φ' : ℝ → EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hΦ : ContinuousOn Φ.uncurry (u ×ˢ (closure Ω ×ˢ Icc 0 T)))
    (hΦ' : ContinuousOn Φ'.uncurry (u ×ˢ (closure Ω ×ˢ Icc 0 T)))
    (hderiv : ∀ p ∈ closure Ω ×ˢ Icc 0 T, ∀ ε ∈ u, HasDerivAt (fun s ↦ Φ s p) (Φ' ε p) ε) :
    HasDerivAt (fun ε ↦ ∫ p in Ω ×ˢ Ioo 0 T, Φ ε p)
      (∫ p in Ω ×ˢ Ioo 0 T, Φ' ε₀ p) ε₀ := by
  let K := closure Ω ×ˢ Icc 0 T
  have hK : IsCompact K := hΩ_bdd.isCompact_closure.prod isCompact_Icc
  have hsub : Ω ×ˢ Ioo 0 T ⊆ K := prod_mono subset_closure Ioo_subset_Icc_self
  have hmeas_lt : volume (Ω ×ˢ Ioo 0 T) ≠ ⊤ := ((measure_mono hsub).trans_lt hK.measure_lt_top).ne
  have hfderiv_eq : ∀ q ∈ u ×ˢ K, fderiv ℝ (fun s ↦ Φ s q.2) q.1 =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Φ' q.1 q.2) :=
    fun q hq ↦ (hderiv q.2 hq.2 q.1 hq.1).hasFDerivAt.fderiv
  have hfderiv_cont : ContinuousOn
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦ fderiv ℝ (fun s ↦ Φ s q.2) q.1) (u ×ˢ K) :=
    ContinuousOn.congr ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp_continuousOn hΦ')
      hfderiv_eq
  have hhd := (hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space (𝕜 := ℝ)
    (hu_open.mem_nhds hε₀) hK hmeas_lt hsub hΦ
    (fun p hp ε hε ↦ (hderiv p hp ε hε).differentiableAt.differentiableWithinAt)
    hfderiv_cont).hasDerivAt
  have heval : (∫ p in Ω ×ˢ Ioo 0 T, fderiv ℝ (fun s ↦ Φ s p) ε₀) 1 =
      ∫ p in Ω ×ˢ Ioo 0 T, Φ' ε₀ p := by
    let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
    change ev1 (∫ p in Ω ×ˢ Ioo 0 T, fderiv ℝ (fun s ↦ Φ s p) ε₀) = _
    have hint_clm : IntegrableOn (fun p ↦ fderiv ℝ (fun s ↦ Φ s p) ε₀) (Ω ×ˢ Ioo 0 T) volume :=
      ((hfderiv_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun p hp ↦ ⟨hε₀, hp⟩).integrableOn_compact hK).mono_set hsub
    rw [← ev1.integral_comp_comm hint_clm]
    refine integral_congr_ae ((ae_restrict_mem_closure volume _).mono fun p hp ↦ ?_)
    dsimp only; change fderiv ℝ (fun s ↦ Φ s p) ε₀ 1 = Φ' ε₀ p
    rw [hfderiv_eq (ε₀, p) ⟨hε₀, closure_minimal hsub hK.isClosed hp⟩]; simp
  rwa [heval] at hhd

end SpacetimeIntegrationByParts

/-! ### Spacetime Fundamental Lemmas of the Calculus of Variations -/

section FundamentalLemmas

variable {d : ℕ}

private lemma eq_zero_on_open_of_integral_contDiff_mul_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] {W : Set E} {f : E → ℝ} (hW : IsOpen W) (hf : ContinuousOn f W)
    (hint : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ p in W, f p * φ p ∂μ = 0) : ∀ p ∈ W, f p = 0 := by
  have hae : ∀ᵐ p ∂μ, p ∈ W → f p = 0 :=
    hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrableOn hW.measurableSet)
      fun φ hφ hsupp htsupp ↦ by
        have hcompl : ∀ p ∉ W, φ p • f p = 0 := fun p hp ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (htsupp hm), zero_smul]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
        simpa only [smul_eq_mul, mul_comm (φ _)] using hint φ hφ hsupp htsupp
  intro p hp; by_contra hne
  have hpos : 0 < μ {q ∈ W | f q ≠ 0} :=
    (hf.isOpen_inter_preimage hW isOpen_ne).measure_pos μ ⟨p, hp, hne⟩
  exact hpos.ne' (measure_mono_null (s := {q ∈ W | f q ≠ 0})
    (t := {q : E | ¬ (q ∈ W → f q = 0)}) (fun _ hq h' ↦ hq.2 (h' hq.1)) (ae_iff.mp hae))

/-- **Spatial fundamental lemma of the calculus of variations.** If `Ω ⊆ ℝ^d` is open, `g` is
continuous on `Ω`, and `∫ x in Ω, g x * ψ x = 0` for every `ψ ∈ C_c^∞(ℝ^d)` with
`tsupport ψ ⊆ Ω`, then `g` vanishes identically on `Ω`. -/
theorem eq_zero_on_of_integral_contDiff_mul_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : IsOpen Ω) (hg : ContinuousOn g Ω)
    (hint : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω → ∫ x in Ω, g x * ψ x = 0) :
    ∀ x ∈ Ω, g x = 0 :=
  eq_zero_on_open_of_integral_contDiff_mul_eq_zero hΩ hg hint

/-- **Spacetime interior fundamental lemma of the calculus of variations.** If `Ω ⊆ ℝ^d` is open,
`f` is continuous on `Ω ×ˢ Ioo 0 T`, and `∫ p in Ω ×ˢ Ioo 0 T, f p * φ p = 0` for every
`φ ∈ C_c^∞(ℝ^d × ℝ)` with `tsupport φ ⊆ Ω ×ˢ Ioo 0 T`, then `f (x, t) = 0` for all `x ∈ Ω` and
`t ∈ Ioo 0 T`. -/
theorem eq_zero_on_prod_of_integral_contDiff_mul_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hΩ : IsOpen Ω)
    (hf : ContinuousOn f (Ω ×ˢ Ioo 0 T))
    (hint : ∀ φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω ×ˢ Ioo 0 T → ∫ p in Ω ×ˢ Ioo 0 T, f p * φ p = 0) :
    ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, f (x, t) = 0 := fun x hx t ht ↦
  eq_zero_on_open_of_integral_contDiff_mul_eq_zero (hΩ.prod isOpen_Ioo) hf hint (x, t) ⟨hx, ht⟩

/-- Closure extension of `eq_zero_on_prod_of_integral_contDiff_mul_eq_zero`: when `Ω` is open,
`0 < T`, and `f` is continuous on `closure Ω ×ˢ Icc 0 T`, vanishing against interior
`C_c^∞(Ω ×ˢ Ioo 0 T)` test functions implies `f = 0` on `closure Ω ×ˢ Icc 0 T`. -/
theorem eq_zero_on_closure_prod_Icc_of_integral_contDiff_mul_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hΩ : IsOpen Ω) (hT : 0 < T) (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 T))
    (hint : ∀ φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω ×ˢ Ioo 0 T → ∫ p in Ω ×ˢ Ioo 0 T, f p * φ p = 0) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, f (x, t) = 0 := by
  have hint0 := eq_zero_on_prod_of_integral_contDiff_mul_eq_zero hΩ
    (hf.mono (prod_mono subset_closure Ioo_subset_Icc_self)) hint
  have hsub : Ω ×ˢ Ioo 0 T ⊆ (closure Ω ×ˢ Icc 0 T) ∩ f ⁻¹' {0} := fun p hp ↦
    ⟨⟨subset_closure hp.1, Ioo_subset_Icc_self hp.2⟩, hint0 p.1 hp.1 p.2 hp.2⟩
  have hcl_sub := closure_minimal hsub
    (hf.preimage_isClosed_of_isClosed (isClosed_closure.prod isClosed_Icc) isClosed_singleton)
  rw [closure_prod_eq, closure_Ioo hT.ne] at hcl_sub
  exact fun x hx t ht ↦ (hcl_sub ⟨hx, ht⟩).2

/-- Predicate asserting that the boundary surface measure of `D` assigns strictly positive measure
to every open Euclidean ball centered at any point of `frontier Ω`. -/
def HasFullSupportBoundaryMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (D : MeasureTheory.GaussGreenBundle d) : Prop :=
  ∀ y ∈ frontier Ω, ∀ r > 0, 0 < D.boundaryMeasure (Metric.ball y r)

theorem hasFullSupportBoundaryMeasure_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (D : MeasureTheory.GaussGreenBundle d) : HasFullSupportBoundaryMeasure Ω D =
      (∀ y ∈ frontier Ω, ∀ r > 0, 0 < D.boundaryMeasure (Metric.ball y r)) := by rfl

@[simp, grind =] theorem hasFullSupportBoundaryMeasure_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {D : MeasureTheory.GaussGreenBundle d} : HasFullSupportBoundaryMeasure Ω D ↔
      ∀ y ∈ frontier Ω, ∀ r > 0, 0 < D.boundaryMeasure (Metric.ball y r) := by rfl

/-- **Lateral boundary fundamental lemma of the calculus of variations.** On a
`IsGaussGreenBoundaryDomain` satisfying `HasFullSupportBoundaryMeasure`, if `U_Γ` is open, `g` is
continuous on `(frontier Ω ∩ U_Γ) ×ˢ Ioo 0 T`, and the space-time boundary integral of
`g (y, t) * (ψ y * η t)` vanishes for all `ψ ∈ C_c^∞(U_Γ)` and `η ∈ C_c^∞(Ioo 0 T)`, then
`g (y, t) = 0` for every `y ∈ frontier Ω ∩ U_Γ` and `t ∈ Ioo 0 T`. -/
theorem eq_zero_on_frontier_prod_of_integral_mul_eq_zero
    {Ω U_Γ : Set (EuclideanSpace ℝ (Fin d))} {D : MeasureTheory.GaussGreenBundle d} {T : ℝ}
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    (hsupp : HasFullSupportBoundaryMeasure Ω D)
    (hU_Γ : IsOpen U_Γ) (hg : ContinuousOn g ((frontier Ω ∩ U_Γ) ×ˢ Ioo 0 T))
    (hint : ∀ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ),
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U_Γ →
      ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      ∫ t in Ioo 0 T, ∫ y in frontier Ω, g (y, t) * (ψ y * η t) ∂D.boundaryMeasure = 0) :
    ∀ y ∈ frontier Ω ∩ U_Γ, ∀ t ∈ Ioo 0 T, g (y, t) = 0 := by
  obtain ⟨_, _, _, hfin_bd, hcompl_bd, _, _, _⟩ :=
    MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hD
  let μ_fr := D.boundaryMeasure.restrict (frontier Ω)
  have : IsFiniteMeasure μ_fr := inferInstance
  have hψ_fst : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ →
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ψ p.1) :=
    fun _ hψ ↦ hψ.continuous.comp continuous_fst
  have hslice_t : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U_Γ →
      ∀ t ∈ Ioo 0 T, ∫ y in frontier Ω, g (y, t) * ψ y ∂D.boundaryMeasure = 0 := by
    intro ψ hψ hψ_cpt hψ_tsupp
    let H : ℝ → ℝ := fun t ↦ ∫ y in frontier Ω, g (y, t) * ψ y ∂D.boundaryMeasure
    have hH_cont : ContinuousOn H (Ioo 0 T) := by
      intro t₀ ht₀
      refine ContinuousAt.continuousWithinAt ?_
      let a := t₀ / 2; let b := (t₀ + T) / 2
      have hat₀ : a < t₀ := by dsimp [a]; linarith [ht₀.1]
      have ht₀b : t₀ < b := by dsimp [b]; linarith [ht₀.2]
      have hIcc_sub : Icc a b ⊆ Ioo 0 T := fun s hs ↦
        ⟨by dsimp [a] at hs; linarith [ht₀.1, hs.1], by dsimp [b] at hs; linarith [ht₀.2, hs.2]⟩
      let K := frontier Ω ∩ tsupport ψ
      have hK_meas : MeasurableSet K :=
        isClosed_frontier.measurableSet.inter (isClosed_tsupport ψ).measurableSet
      have hK_sub : K ⊆ frontier Ω ∩ U_Γ := inter_subset_inter_right _ hψ_tsupp
      have hprod_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ g p * ψ p.1)
          (K ×ˢ Icc a b) := (hg.mono (prod_mono hK_sub hIcc_sub)).mul (hψ_fst ψ hψ).continuousOn
      obtain ⟨M, hM⟩ := ((hψ_cpt.inter_left isClosed_frontier).prod
        isCompact_Icc).exists_bound_of_continuousOn hprod_cont
      refine continuousAt_of_dominated (F := fun t y ↦ g (y, t) * ψ y)
        (bound := fun _ ↦ max M 0) ?_ ?_ (integrable_const (max M 0)) ?_
      · filter_upwards [Ioo_mem_nhds hat₀ ht₀b] with t ht
        have hind_eq : ∀ y ∈ frontier Ω,
            g (y, t) * ψ y = K.indicator (fun y ↦ g (y, t) * ψ y) y := fun y hy ↦ by
          by_cases hyK : y ∈ K
          · rw [indicator_of_mem hyK]
          · simp [indicator_of_notMem hyK, image_eq_zero_of_notMem_tsupport fun hm ↦ hyK ⟨hy, hm⟩]
        have hind_meas : AEStronglyMeasurable (K.indicator fun y ↦ g (y, t) * ψ y) μ_fr :=
          (aestronglyMeasurable_indicator_iff hK_meas).mpr
            ((hprod_cont.comp (continuousOn_id.prodMk continuousOn_const)
              fun y hy ↦ ⟨hy, Ioo_subset_Icc_self ht⟩).aestronglyMeasurable hK_meas)
        exact hind_meas.congr (ae_restrict_of_forall_mem isClosed_frontier.measurableSet
          fun y hy ↦ (hind_eq y hy).symm)
      · filter_upwards [Ioo_mem_nhds hat₀ ht₀b] with t ht
        filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
        by_cases hyK : y ∈ K
        · exact (hM (y, t) ⟨hyK, Ioo_subset_Icc_self ht⟩).trans (le_max_left M 0)
        · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hyK ⟨hy, hm⟩, le_max_right M 0]
      · filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
        by_cases hyK : y ∈ K
        · have hc : ContinuousWithinAt (fun t ↦ g (y, t) * ψ y) (Ioo 0 T) t₀ :=
            ((hg.mul (hψ_fst ψ hψ).continuousOn).comp
              (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hK_sub hyK, ht⟩) t₀ ht₀
          exact hc.continuousAt (isOpen_Ioo.mem_nhds ht₀)
        · have h0 : (fun t ↦ g (y, t) * ψ y) = fun _ ↦ (0 : ℝ) := by
            funext t; simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hyK ⟨hy, hm⟩]
          rw [h0]; exact continuousAt_const
    refine eq_zero_on_open_of_integral_contDiff_mul_eq_zero (μ := volume) isOpen_Ioo hH_cont
      fun η hη hη_cpt hη_tsupp ↦ ?_
    have heq : (∫ t in Ioo 0 T, H t * η t) =
        ∫ t in Ioo 0 T, ∫ y in frontier Ω, g (y, t) * (ψ y * η t) ∂D.boundaryMeasure :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        dsimp only [H]; rw [← integral_mul_const]; congr 1 with y; ring
    rw [heq]; exact hint ψ η hψ hψ_cpt hψ_tsupp hη hη_cpt hη_tsupp
  intro y₀ hy₀ t ht
  let S : Set (EuclideanSpace ℝ (Fin d)) := frontier Ω ∩ U_Γ
  let G : EuclideanSpace ℝ (Fin d) → ℝ := S.indicator fun y ↦ g (y, t)
  have hG_cont : ContinuousOn (fun y ↦ g (y, t)) S :=
    hg.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht⟩
  have hG_loc : LocallyIntegrableOn G U_Γ μ_fr := by
    rw [locallyIntegrableOn_iff hU_Γ.isLocallyClosed]
    intro L hL_sub hL_cpt
    let LK : Set (EuclideanSpace ℝ (Fin d)) := frontier Ω ∩ L
    have hLK_meas : MeasurableSet LK := isClosed_frontier.measurableSet.inter hL_cpt.measurableSet
    have hLK_sub : LK ⊆ S := inter_subset_inter_right _ hL_sub
    obtain ⟨C, hC⟩ := (hL_cpt.inter_left isClosed_frontier).exists_bound_of_continuousOn
      (hG_cont.mono hLK_sub)
    have hG_eq : EqOn G (LK.indicator fun y ↦ g (y, t)) L := fun y hyL ↦ by
      by_cases hyfr : y ∈ frontier Ω
      · rw [show G y = g (y, t) from indicator_of_mem (show y ∈ S from ⟨hyfr, hL_sub hyL⟩) _,
          indicator_of_mem (show y ∈ LK from ⟨hyfr, hyL⟩)]
      · rw [show G y = 0 from indicator_of_notMem (fun h : y ∈ S ↦ hyfr h.1) _,
          indicator_of_notMem (fun h : y ∈ LK ↦ hyfr h.1)]
    have hind_meas : AEStronglyMeasurable (LK.indicator fun y ↦ g (y, t)) (μ_fr.restrict L) :=
      (((aestronglyMeasurable_indicator_iff hLK_meas).mpr
        ((hG_cont.mono hLK_sub).aestronglyMeasurable hLK_meas))).mono_measure
        Measure.restrict_le_self
    refine (Integrable.mono' (integrable_const (max C 0)) hind_meas ?_).congr
      (ae_restrict_of_forall_mem hL_cpt.measurableSet fun y hy ↦ (hG_eq hy).symm)
    filter_upwards with y
    by_cases hyLK : y ∈ LK
    · rw [indicator_of_mem hyLK]; exact (hC y hyLK).trans (le_max_left C 0)
    · rw [indicator_of_notMem hyLK, norm_zero]; exact le_max_right C 0
  have hae : ∀ᵐ y ∂μ_fr, y ∈ U_Γ → G y = 0 :=
    hU_Γ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hG_loc fun ψ hψ hψ_cpt hψ_tsupp ↦ by
      have hcongr : ∫ y, ψ y • G y ∂μ_fr =
          ∫ y in frontier Ω, g (y, t) * ψ y ∂D.boundaryMeasure :=
        setIntegral_congr_fun isClosed_frontier.measurableSet fun y hy ↦ by
          by_cases hyU : y ∈ U_Γ
          · rw [smul_eq_mul, show G y = g (y, t) from
              indicator_of_mem (show y ∈ S from ⟨hy, hyU⟩) _, mul_comm]
          · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hyU (hψ_tsupp hm)]
      rw [hcongr]; exact hslice_t ψ hψ hψ_cpt hψ_tsupp t ht
  by_contra hne
  have hc_at : ContinuousWithinAt (fun y ↦ g (y, t)) S y₀ := hG_cont y₀ hy₀
  rw [Metric.continuousWithinAt_iff] at hc_at
  obtain ⟨δ₁, hδ₁, hnear⟩ := hc_at (|g (y₀, t)| / 2) (half_pos (abs_pos.mpr hne))
  obtain ⟨δ₂, hδ₂, hball_U⟩ := Metric.isOpen_iff.mp hU_Γ y₀ hy₀.2
  let r := min δ₁ δ₂
  have hr : 0 < r := lt_min hδ₁ hδ₂
  have hpos_bd : 0 < D.boundaryMeasure (Metric.ball y₀ r) :=
    hasFullSupportBoundaryMeasure_iff.mp hsupp y₀ hy₀.1 r hr
  have hball_sub : Metric.ball y₀ r ⊆
      (frontier Ω)ᶜ ∪ (frontier Ω ∩ {y | ¬ (y ∈ U_Γ → G y = 0)}) := by
    intro y hyb
    have hdist : dist y y₀ < r := mem_ball.mp hyb
    by_cases hyfr : y ∈ frontier Ω
    · right; refine ⟨hyfr, fun h ↦ ?_⟩
      have hyU : y ∈ U_Γ := hball_U (mem_ball.mpr (lt_of_lt_of_le hdist (min_le_right _ _)))
      have hyS : y ∈ S := ⟨hyfr, hyU⟩
      have hGy0 : g (y, t) = 0 := by
        have h0 := h hyU
        rwa [show G y = g (y, t) from indicator_of_mem hyS _] at h0
      have hd := hnear hyS (lt_of_lt_of_le hdist (min_le_left _ _))
      rw [Real.dist_eq, hGy0, zero_sub, abs_neg] at hd
      linarith [abs_pos.mpr hne]
    · exact Or.inl hyfr
  have hnull_ae : D.boundaryMeasure (frontier Ω ∩ {y | ¬ (y ∈ U_Γ → G y = 0)}) = 0 := by
    have h0 : μ_fr {y | ¬ (y ∈ U_Γ → G y = 0)} = 0 := ae_iff.mp hae
    rwa [Measure.restrict_apply' isClosed_frontier.measurableSet, inter_comm] at h0
  exact hpos_bd.ne' (measure_mono_null hball_sub (measure_union_null hcompl_bd hnull_ae))

/-- On a `IsGaussGreenBoundaryDomain`, if a scalar `c` vanishes upon multiplication by every
component of `D.outwardNormal y` at `y ∈ frontier Ω`, then `c = 0`. -/
theorem eq_zero_of_forall_mul_outwardNormal_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {D : MeasureTheory.GaussGreenBundle d} (hD : MeasureTheory.IsGaussGreenBoundaryDomain Ω D)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ frontier Ω) {c : ℝ}
    (hc : ∀ i : Fin d, c * D.outwardNormal y i = 0) :
    c = 0 := by
  obtain ⟨_, _, _, _, _, _, hunit, _⟩ := MeasureTheory.isGaussGreenBoundaryDomain_iff.mp hD
  have hvec : c • D.outwardNormal y = 0 := by
    ext i; simpa only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] using hc i
  have hnorm := congrArg norm hvec
  rw [norm_smul, hunit y hy, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero] at hnorm
  exact hnorm

end FundamentalLemmas

/-! ### Full-Support Concrete Domain Instantiations (`1 ≤ d ≤ 3`) -/

section ConcreteDomains

/-- Canonical 1D `GaussGreenBundle` on the open interval
`{x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b}` with Lebesgue volume, endpoint Dirac
boundary measure `δ_a + δ_b`, and radial outward normal field centered at `(a + b) / 2`. -/
def IooGaussGreenBundle (a b : ℝ) : MeasureTheory.GaussGreenBundle 1 where
  interiorSet := {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b}
  boundarySet := frontier {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b}
  interiorMeasure := volume
  boundaryMeasure :=
    Measure.dirac (EuclideanSpace.single 0 a) + Measure.dirac (EuclideanSpace.single 0 b)
  outwardNormal := fun x ↦
    ‖x - EuclideanSpace.single 0 ((a + b) / 2)‖⁻¹ • (x - EuclideanSpace.single 0 ((a + b) / 2))

theorem IooGaussGreenBundle_def (a b : ℝ) :
    IooGaussGreenBundle a b =
      ⟨{x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b},
        frontier {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b}, volume,
        Measure.dirac (EuclideanSpace.single 0 a) + Measure.dirac (EuclideanSpace.single 0 b),
        fun x ↦ ‖x - EuclideanSpace.single 0 ((a + b) / 2)‖⁻¹ •
          (x - EuclideanSpace.single 0 ((a + b) / 2))⟩ := by rfl

@[simp, grind =] theorem IooGaussGreenBundle_interiorSet (a b : ℝ) :
    (IooGaussGreenBundle a b).interiorSet =
      {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} := by rfl

@[simp, grind =] theorem IooGaussGreenBundle_boundarySet (a b : ℝ) :
    (IooGaussGreenBundle a b).boundarySet =
      frontier {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} := by rfl

@[simp, grind =] theorem IooGaussGreenBundle_interiorMeasure (a b : ℝ) :
    (IooGaussGreenBundle a b).interiorMeasure = volume := by rfl

@[simp, grind =] theorem IooGaussGreenBundle_boundaryMeasure (a b : ℝ) :
    (IooGaussGreenBundle a b).boundaryMeasure =
      Measure.dirac (EuclideanSpace.single 0 a) + Measure.dirac (EuclideanSpace.single 0 b) := by
  rfl

@[simp, grind =] theorem IooGaussGreenBundle_outwardNormal (a b : ℝ) :
    (IooGaussGreenBundle a b).outwardNormal =
      fun x ↦ ‖x - EuclideanSpace.single 0 ((a + b) / 2)‖⁻¹ •
        (x - EuclideanSpace.single 0 ((a + b) / 2)) := by rfl

private lemma frontier_Ioo_euclidean1 {a b : ℝ} (hab : a < b) :
    frontier {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} =
      {EuclideanSpace.single 0 a, EuclideanSpace.single 0 b} := by
  let eL : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  let eh := eL.toHomeomorph
  have he_apply : ∀ x : EuclideanSpace ℝ (Fin 1), eh x = x 0 := fun _ ↦ rfl
  have he_symm : ∀ r : ℝ, eh.symm r = EuclideanSpace.single 0 r := fun r ↦ by
    ext i; fin_cases i; simp [eh, eL]
  have hset : {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} = eh ⁻¹' Ioo a b := rfl
  rw [hset, ← eh.preimage_frontier, frontier_Ioo hab]
  ext x
  simp only [mem_preimage, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left; apply eh.injective; rw [h, ← he_symm a, eh.apply_symm_apply]
    · right; apply eh.injective; rw [h, ← he_symm b, eh.apply_symm_apply]
  · rintro (rfl | rfl) <;> simp [he_apply]

private lemma outwardNormal_Ioo_left {a b : ℝ} (hab : a < b) :
    (IooGaussGreenBundle a b).outwardNormal (EuclideanSpace.single 0 a) =
      -EuclideanSpace.single 0 1 := by
  change ‖EuclideanSpace.single (0 : Fin 1) a - EuclideanSpace.single 0 ((a + b) / 2)‖⁻¹ •
    (EuclideanSpace.single (0 : Fin 1) a - EuclideanSpace.single 0 ((a + b) / 2)) = _
  have hdiff : EuclideanSpace.single (0 : Fin 1) a - EuclideanSpace.single 0 ((a + b) / 2) =
      (-((b - a) / 2)) • EuclideanSpace.single 0 1 := by ext i; fin_cases i; simp; ring
  have hpos : 0 < (b - a) / 2 := by linarith
  rw [hdiff, norm_smul, PiLp.norm_single, Real.norm_of_nonneg zero_le_one, mul_one,
    Real.norm_eq_abs, abs_neg, abs_of_pos hpos, smul_smul]; field_simp [hpos.ne']; simp

private lemma outwardNormal_Ioo_right {a b : ℝ} (hab : a < b) :
    (IooGaussGreenBundle a b).outwardNormal (EuclideanSpace.single 0 b) =
      EuclideanSpace.single 0 1 := by
  change ‖EuclideanSpace.single (0 : Fin 1) b - EuclideanSpace.single 0 ((a + b) / 2)‖⁻¹ •
    (EuclideanSpace.single (0 : Fin 1) b - EuclideanSpace.single 0 ((a + b) / 2)) = _
  have hdiff : EuclideanSpace.single (0 : Fin 1) b - EuclideanSpace.single 0 ((a + b) / 2) =
      ((b - a) / 2) • EuclideanSpace.single 0 1 := by ext i; fin_cases i; simp; ring
  have hpos : 0 < (b - a) / 2 := by linarith
  rw [hdiff, norm_smul, PiLp.norm_single, Real.norm_of_nonneg zero_le_one, mul_one,
    Real.norm_of_nonneg hpos.le, inv_smul_smul₀ hpos.ne']

/-- For `a < b`, the 1D interval `{x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b}` is a
`IsGaussGreenBoundaryDomain` with respect to `IooGaussGreenBundle a b`. -/
theorem isGaussGreenBoundaryDomain_Ioo {a b : ℝ} (hab : a < b) :
    MeasureTheory.IsGaussGreenBoundaryDomain
      {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} (IooGaussGreenBundle a b) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | a < x 0 ∧ x 0 < b}
  let xa : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 a
  let xb : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 b
  have hfr : frontier Ω = {xa, xb} := frontier_Ioo_euclidean1 hab
  rw [MeasureTheory.isGaussGreenBoundaryDomain_iff]
  have hfin_bd : IsFiniteMeasure (IooGaussGreenBundle a b).boundaryMeasure := by
    rw [IooGaussGreenBundle_boundaryMeasure]; infer_instance
  have hcompl : (IooGaussGreenBundle a b).boundaryMeasure (frontier Ω)ᶜ = 0 := by
    have hmc : MeasurableSet (frontier Ω)ᶜ := isClosed_frontier.measurableSet.compl
    rw [IooGaussGreenBundle_boundaryMeasure, add_apply,
      Measure.dirac_apply' xa hmc, Measure.dirac_apply' xb hmc, hfr]
    simp
  have hmeas_ν : Measurable (IooGaussGreenBundle a b).outwardNormal := by
    rw [IooGaussGreenBundle_outwardNormal]
    exact (measurable_id.sub measurable_const).norm.inv.smul (measurable_id.sub measurable_const)
  have hunit_ν : ∀ x ∈ frontier Ω, ‖(IooGaussGreenBundle a b).outwardNormal x‖ = 1 := by
    intro x hx; rw [hfr] at hx
    rcases hx with rfl | rfl
    · rw [outwardNormal_Ioo_left hab, norm_neg, PiLp.norm_single, norm_one]
    · rw [outwardNormal_Ioo_right hab, PiLp.norm_single, norm_one]
  refine ⟨rfl, rfl, rfl, hfin_bd, hcompl, hmeas_ν, hunit_ν, fun F hF ↦ ?_⟩
  let ι1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hι1 : ∀ r : ℝ, ι1 r = EuclideanSpace.single 0 r := fun r ↦ by
    ext i; fin_cases i; simp [ι1]
  let g : ℝ → ℝ := fun r ↦ F (ι1 r) 0
  have hg_cd : ContDiff ℝ 1 g :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp (hF.comp ι1.contDiff)
  have hdiv_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      MeasureTheory.fderivDivergence F x = deriv g (x 0) := by
    intro x
    rw [MeasureTheory.fderivDivergence_apply, Fin.sum_univ_one]
    have hF0 : DifferentiableAt ℝ (fun y ↦ F y 0) (ι1 (x 0)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp hF).differentiable one_ne_zero _
    have hlin : HasDerivAt ι1 (EuclideanSpace.single 0 1) (x 0) := by
      simpa [ι1] using ι1.hasDerivAt (x := x 0)
    have hcomp : HasDerivAt g
        ((fderiv ℝ (fun y ↦ F y 0) (ι1 (x 0))) (EuclideanSpace.single 0 1)) (x 0) :=
      hF0.hasFDerivAt.comp_hasDerivAt (x 0) hlin
    have hx_eq : ι1 (x 0) = x := by rw [hι1]; ext i; fin_cases i; simp
    nth_rw 1 [← hx_eq]; rw [← hcomp.deriv]
  have hdiv_cont : Continuous (MeasureTheory.fderivDivergence F) :=
    ((hg_cd.continuous_deriv le_rfl).comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).congr
      fun x ↦ (hdiv_eq x).symm
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := |a| + |b|)).subset
      fun x hx ↦ by
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
          Real.sqrt_sq_eq_abs, abs_abs, abs_le]
        exact ⟨by linarith [neg_abs_le a, abs_nonneg b, hx.1],
          by linarith [abs_nonneg a, le_abs_self b, hx.2]⟩
  have hint_div : IntegrableOn (MeasureTheory.fderivDivergence F) Ω volume :=
    integrableOn_of_continuousOn_closure hΩ_bdd hdiv_cont.continuousOn
  have hdirac_eq : (IooGaussGreenBundle a b).boundaryMeasure.restrict (frontier Ω) =
      Measure.dirac xa + Measure.dirac xb := by
    rw [IooGaussGreenBundle_boundaryMeasure]; ext s hs
    rw [Measure.restrict_apply hs, add_apply, add_apply,
      Measure.dirac_apply' xa (hs.inter isClosed_frontier.measurableSet),
      Measure.dirac_apply' xb (hs.inter isClosed_frontier.measurableSet),
      Measure.dirac_apply' xa hs, Measure.dirac_apply' xb hs, hfr]
    have hxa : s.indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞) xa =
        (s ∩ {xa, xb}).indicator 1 xa := by by_cases h : xa ∈ s <;> simp [h]
    have hxb : s.indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞) xb =
        (s ∩ {xa, xb}).indicator 1 xb := by by_cases h : xb ∈ s <;> simp [h]
    rw [hxa, hxb]
  have hint_flux : IntegrableOn (fun x ↦ ⟪F x, (IooGaussGreenBundle a b).outwardNormal x⟫_ℝ)
      (frontier Ω) (IooGaussGreenBundle a b).boundaryMeasure := by
    rw [IntegrableOn, hdirac_eq]
    exact (integrable_dirac eNorm_lt_top).add_measure (integrable_dirac eNorm_lt_top)
  refine ⟨hint_div, hint_flux, ?_⟩
  let me : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hmp : MeasurePreserving me volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm.trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
  have hme_apply : ∀ r : ℝ, me r = ι1 r := fun r ↦ by ext i; fin_cases i; simp [me, ι1]
  have hvol : ∫ x in Ω, MeasureTheory.fderivDivergence F x = g b - g a := by
    rw [← hmp.setIntegral_preimage_emb me.measurableEmbedding,
      show me ⁻¹' Ω = Ioo a b by ext r; simp [Ω, hme_apply, hι1] ]
    have hcongr : EqOn (fun r ↦ MeasureTheory.fderivDivergence F (me r)) (deriv g) (Ioo a b) :=
      fun r _ ↦ by dsimp only; rw [hdiv_eq (me r), hme_apply, hι1]; simp
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_deriv_eq_sub (fun r _ ↦ hg_cd.differentiable one_ne_zero r)
        ((hg_cd.continuous_deriv le_rfl).intervalIntegrable a b)]
  have hbd : ∫ x in frontier Ω, ⟪F x, (IooGaussGreenBundle a b).outwardNormal x⟫_ℝ
      ∂(IooGaussGreenBundle a b).boundaryMeasure = g b - g a := by
    rw [show ∫ x in frontier Ω, ⟪F x, (IooGaussGreenBundle a b).outwardNormal x⟫_ℝ
        ∂(IooGaussGreenBundle a b).boundaryMeasure =
        ∫ x, ⟪F x, (IooGaussGreenBundle a b).outwardNormal x⟫_ℝ
        ∂(Measure.dirac xa + Measure.dirac xb) by rw [← hdirac_eq],
      integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
      integral_dirac, integral_dirac, outwardNormal_Ioo_left hab, outwardNormal_Ioo_right hab]
    simp [xa, xb, g, hι1, PiLp.inner_apply]; ring
  exact hvol.trans hbd.symm

/-- For `a < b`, `IooGaussGreenBundle a b` satisfies `HasFullSupportBoundaryMeasure` on
`{x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b}`. -/
theorem hasFullSupportBoundaryMeasure_Ioo {a b : ℝ} (hab : a < b) :
    HasFullSupportBoundaryMeasure
      {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} (IooGaussGreenBundle a b) := by
  rw [hasFullSupportBoundaryMeasure_iff, frontier_Ioo_euclidean1 hab]
  rintro y (rfl | rfl) r hr <;> rw [IooGaussGreenBundle_boundaryMeasure, add_apply]
  · refine lt_of_lt_of_le ?_ le_self_add
    rw [Measure.dirac_apply' _ isOpen_ball.measurableSet, indicator_of_mem (mem_ball_self hr)]
    exact zero_lt_one
  · refine lt_of_lt_of_le ?_ le_add_self
    rw [Measure.dirac_apply' _ isOpen_ball.measurableSet, indicator_of_mem (mem_ball_self hr)]
    exact zero_lt_one

private lemma isometry_householder3 (w : EuclideanSpace ℝ (Fin 3)) :
    Isometry (fun x : EuclideanSpace ℝ (Fin 3) ↦ x - ((2 / ‖w‖ ^ 2) * ⟪w, x⟫_ℝ) • w) := by
  refine isometry_iff_dist_eq.mpr fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, show x - ((2 / ‖w‖ ^ 2) * ⟪w, x⟫_ℝ) • w -
    (y - ((2 / ‖w‖ ^ 2) * ⟪w, y⟫_ℝ) • w) = (x - y) - ((2 / ‖w‖ ^ 2) * ⟪w, x - y⟫_ℝ) • w by
      rw [inner_sub_right, mul_sub, sub_smul]; abel]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm (x - y) w, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    field_simp [hwn]; ring

private lemma euclideanHausdorffMeasure_sphere01_ball_pos {u₀ : EuclideanSpace ℝ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict
      (Metric.sphere 0 1)) (Metric.ball u₀ ρ) := by
  rw [Measure.restrict_apply isOpen_ball.measurableSet, pos_iff_ne_zero]
  intro hzero
  have hall : ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (μHE[2] : Measure _) (Metric.ball v ρ ∩ Metric.sphere 0 1) = 0 := fun v hv ↦ by
    let w := u₀ - v
    let T := fun x : EuclideanSpace ℝ (Fin 3) ↦ x - ((2 / ‖w‖ ^ 2) * ⟪w, x⟫_ℝ) • w
    have hT_isom : Isometry T := isometry_householder3 w
    have hTv : T v = u₀ := by
      rcases eq_or_ne w 0 with hw0 | hw
      · simpa [T, hw0] using (sub_eq_zero.mp hw0).symm
      · have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
        have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
        have hws : ‖w‖ ^ 2 = 2 - 2 * ⟪u₀, v⟫_ℝ := by
          dsimp [w]; rw [norm_sub_sq_real, hu₀, hv_norm]; ring
        have hwv : ⟪w, v⟫_ℝ = -(‖w‖ ^ 2) / 2 := by
          dsimp [w]; rw [inner_sub_left, real_inner_self_eq_norm_sq, hv_norm, hws]; ring
        have hc : (2 / ‖w‖ ^ 2) * ⟪w, v⟫_ℝ = -1 := by rw [hwv]; field_simp [hwn]
        dsimp [T, w]; rw [hc, neg_one_smul]; abel
    have himg : T '' (Metric.ball v ρ ∩ Metric.sphere 0 1) ⊆
        Metric.ball u₀ ρ ∩ Metric.sphere 0 1 := by
      rintro _ ⟨x, ⟨hxb, hxs⟩, rfl⟩
      exact ⟨by rw [mem_ball, ← hTv, hT_isom.dist_eq]; exact mem_ball.mp hxb,
        by rw [mem_sphere, ← show T 0 = 0 by simp [T], hT_isom.dist_eq]; exact mem_sphere.mp hxs⟩
    rw [← hT_isom.euclideanHausdorffMeasure_image]
    exact measure_mono_null himg hzero
  obtain ⟨t, ht_sph, hcov⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).elim_nhds_subcover
    (fun v ↦ Metric.ball v ρ) (fun v _ ↦ ball_mem_nhds v hρ)
  have hcov' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆
      ⋃ v ∈ t, (Metric.ball v ρ ∩ Metric.sphere 0 1) := fun x hx ↦
    let ⟨v, hvt, hxv⟩ := mem_iUnion₂.mp (hcov hx); mem_iUnion₂.mpr ⟨v, hvt, hxv, hx⟩
  have hsph_zero : (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (Metric.sphere 0 1) = 0 :=
    measure_mono_null hcov' ((measure_biUnion_null_iff t.countable_toSet).mpr fun v hv ↦
      hall v (ht_sph v hv))
  have hsph_pos : 0 < (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (Metric.sphere 0 1) := by
    rw [TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
      finrank_euclideanSpace_fin]
    exact ENNReal.ofReal_pos.mpr (TauCeti.roundSphereVolume_pos 2)
  exact hsph_pos.ne' hsph_zero

/-- Every open Euclidean ball `Metric.ball x₀ R` (`0 < R`) in `ℝ³` satisfies
`HasFullSupportBoundaryMeasure` with respect to `MeasureTheory.ballGaussGreenBundle3 x₀ R`. -/
theorem hasFullSupportBoundaryMeasure_ball3 (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) :
    HasFullSupportBoundaryMeasure (Metric.ball x₀ R)
      (MeasureTheory.ballGaussGreenBundle3 x₀ R) := by
  rw [hasFullSupportBoundaryMeasure_iff]; intro y hy r hr
  have hfr : frontier (Metric.ball x₀ R) = Metric.sphere x₀ R := frontier_ball x₀ hR.ne'
  rw [MeasureTheory.ballGaussGreenBundle3_boundaryMeasure, hfr,
    TauCeti.euclideanHausdorffMeasure_restrict_sphere_eq_smul_map 2 x₀ hR, smul_apply, smul_eq_mul]
  rw [hfr, mem_sphere_iff_norm] at hy
  refine ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hR).ne') ?_
  rw [Measure.map_apply (by fun_prop) isOpen_ball.measurableSet]
  let u₀ : EuclideanSpace ℝ (Fin 3) := R⁻¹ • (y - x₀)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hy, inv_mul_cancel₀ hR.ne']
  have hball_pre : Metric.ball u₀ (r / R) ⊆
      (fun u : EuclideanSpace ℝ (Fin 3) ↦ x₀ + R • u) ⁻¹' Metric.ball y r := fun u hu ↦ by
    rw [mem_preimage, mem_ball, dist_eq_norm,
      show x₀ + R • u - y = R • (u - u₀) by dsimp [u₀]; rw [smul_sub, smul_inv_smul₀ hR.ne']; abel,
      norm_smul, Real.norm_of_nonneg hR.le, ← dist_eq_norm]
    exact (mul_lt_mul_of_pos_left (mem_ball.mp hu) hR).trans_eq (mul_div_cancel₀ r hR.ne')
  exact (lt_of_lt_of_le (euclideanHausdorffMeasure_sphere01_ball_pos hu₀_norm (div_pos hr hR))
    (measure_mono hball_pre)).ne'

end ConcreteDomains

end Papers.arxiv_2211_00079

end
