/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Colonius, Alexandre Santana, Juliana
   Setti, "Controllability of periodic linear systems, the Poincare sphere, and quasi-affine
   systems", arXiv:2212.05308, https://arxiv.org/abs/2212.05308, DOI:
   https://doi.org/10.1007/s00498-023-00369-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CaratheodoryPropagator
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2212_05308.FloquetFlow
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.TFAE

/-!
# Periodic Linear Control Systems: Trajectories, Reachable Sets, and Brunovsky's Theorem

Formalizes Section 2 of Colonius, Santana, and Setti (`arXiv:2212.05308v1`) under standard Lean
axioms: admissible `L^∞` controls in `MemLp` and `Lp`, Carathéodory trajectories via variation of
parameters, reachable and controllable sets, convexity, periodicity and monotonicity properties,
time-reversed control systems, the monodromy concatenation law, and Brunovsky's controllability
criterion for unconstrained periodic linear systems.

## Main declarations

- `Papers.arxiv_2212_05308.admissibleControls`, `Papers.arxiv_2212_05308.admissibleControlsLp`,
  `Papers.arxiv_2212_05308.smul_mem_interior_admissibleControlsLp`,
  `Papers.arxiv_2212_05308.subset_closure_interior_admissibleControlsLp`
- `Papers.arxiv_2212_05308.controlTrajectory`,
  `Papers.arxiv_2212_05308.controlTrajectory_eq_propagator_add_integral`,
  `Papers.arxiv_2212_05308.existsUnique_ae_hasDerivAt_controlTrajectory`,
  `Papers.arxiv_2212_05308.controlTrajectory_comp`,
  `Papers.arxiv_2212_05308.controlTrajectory_add_int_mul_period`
- `Papers.arxiv_2212_05308.reachableSet`, `Papers.arxiv_2212_05308.reachableFrom`,
  `Papers.arxiv_2212_05308.controllableSet`, `Papers.arxiv_2212_05308.controllableTo`,
  `Papers.arxiv_2212_05308.convex_reachableSet`,
  `Papers.arxiv_2212_05308.reachableSet_eq_add_nat_mul_period`,
  `Papers.arxiv_2212_05308.monotone_reachableSet_nat_mul_add`
- `Papers.arxiv_2212_05308.reversedA`, `Papers.arxiv_2212_05308.reversedB`,
  `Papers.arxiv_2212_05308.l1LinearPropagator_reversedA`,
  `Papers.arxiv_2212_05308.controlTrajectory_reversed`,
  `Papers.arxiv_2212_05308.controllableSet_eq_reversed_reachableSet`,
  `Papers.arxiv_2212_05308.add_propagator_mem_reachableSet`,
  `Papers.arxiv_2212_05308.add_monodromy_pow_mem_reachableSet`
- `Papers.arxiv_2212_05308.IsUnconstrainedControllable`,
  `Papers.arxiv_2212_05308.brunovskyRow`, `Papers.arxiv_2212_05308.brunovskyRowLp`,
  `Papers.arxiv_2212_05308.brunovsky_controllability_tfae`,
  `Papers.arxiv_2212_05308.isUnconstrainedControllable_reversed_iff`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Section 1 (`lines 68–87`, `\eqref{periodic0}`): `admissibleControls`, `admissibleControlsLp`,
    `controlTrajectory`.
  - Section 2 (`lines 193–218`, `\eqref{VdP}`, `\eqref{C1}`):
    `controlTrajectory_eq_propagator_add_integral`, `reachableSet`, `reachableFrom`,
    `controllableSet`, `controllableTo`.
  - Lemma 2.1 (, `lines 220–270`): `convex_reachableSet`,
    `reachableSet_eq_add_nat_mul_period`, `monotone_reachableSet_nat_mul_add`.
  - Time-reversed system (`\eqref{reversed}`) and Lemma 2.2 (, `lines 276–306`):
    `reversedA`, `reversedB`, `controlTrajectory_reversed`,
    `controllableSet_eq_reversed_reachableSet`, `controllableSet_neg_nat_mul_add_eq`,
    `convex_controllableSet`, `monotone_controllableSet_neg_nat_mul_add`.
  - Proposition 2.3 (, `\eqref{2.6}`, `lines 308–352`):
    `add_propagator_mem_reachableSet`, `add_monodromy_pow_mem_reachableSet`.
  - Theorem 2.4 (, `lines 358–385`): `IsUnconstrainedControllable`,
    `brunovskyRow`, `brunovskyRowLp`, `brunovsky_controllability_tfae`,
    `isUnconstrainedControllable_iff_forall_Icc`,
    `isUnconstrainedControllable_iff_linearIndependent_brunovskyRowLp`,
    `isUnconstrainedControllable_reversed_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Admissible controls in `MemLp` and `Lp` -/

section AdmissibleControlsBasic

variable {F : Type*} [NormedAddCommGroup F]

private lemma ae_norm_le_lpNorm {μ : Measure ℝ} (w : Lp F ⊤ μ) :
    ∀ᵐ t ∂μ, ‖(w : ℝ → F) t‖ ≤ ‖w‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (w : ℝ → F)) (μ := μ)] with t ht
  rw [Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg ((w : ℝ → F) t)), ofReal_norm]
  exact ENNReal.toReal_mono (Lp.memLp w).eLpNorm_ne_top
    (eLpNorm_exponent_top (Lp.memLp w).aestronglyMeasurable ▸ ht)

/-- Essentially bounded measurable controls `u : ℝ → F` taking values in `U` almost everywhere. -/
def admissibleControls (U : Set F) : Set (ℝ → F) :=
  {u | MemLp u ⊤ volume ∧ ∀ᵐ t ∂volume, u t ∈ U}

theorem admissibleControls_def (U : Set F) :
    admissibleControls U = {u | MemLp u ⊤ volume ∧ ∀ᵐ t ∂volume, u t ∈ U} := by rfl

@[simp] theorem mem_admissibleControls_iff {U : Set F} {u : ℝ → F} :
    u ∈ admissibleControls U ↔ MemLp u ⊤ volume ∧ ∀ᵐ t ∂volume, u t ∈ U := by rfl

/-- Constant functions with value in `U` belong to `admissibleControls U`. -/
theorem const_mem_admissibleControls {U : Set F} {c : F} (hc : c ∈ U) :
    (fun _ ↦ c) ∈ admissibleControls U :=
  ⟨memLp_top_const c, Filter.Eventually.of_forall fun _ ↦ hc⟩

/-- The zero control belongs to `admissibleControls U` whenever `0 ∈ U`. -/
theorem zero_mem_admissibleControls {U : Set F} (h0 : (0 : F) ∈ U) :
    (0 : ℝ → F) ∈ admissibleControls U := const_mem_admissibleControls h0

/-- Right time translation `t ↦ u (t + c)` preserves `admissibleControls U`. -/
theorem shift_mem_admissibleControls {U : Set F} {u : ℝ → F}
    (hu : u ∈ admissibleControls U) (c : ℝ) : (fun t ↦ u (t + c)) ∈ admissibleControls U := by
  rw [mem_admissibleControls_iff] at hu ⊢
  have hmp := measurePreserving_add_right volume c
  exact ⟨hu.1.comp_measurePreserving hmp, hmp.quasiMeasurePreserving.ae hu.2⟩

/-- Left time translation `t ↦ u (c + t)` preserves `admissibleControls U`. -/
theorem shift_left_mem_admissibleControls {U : Set F} {u : ℝ → F}
    (hu : u ∈ admissibleControls U) (c : ℝ) : (fun t ↦ u (c + t)) ∈ admissibleControls U := by
  rw [mem_admissibleControls_iff] at hu ⊢
  have hmp := measurePreserving_add_left volume c
  exact ⟨hu.1.comp_measurePreserving hmp, hmp.quasiMeasurePreserving.ae hu.2⟩

/-- Time reflection `t ↦ u (μ - t)` preserves `MemLp · ⊤ volume`. -/
theorem memLp_top_comp_sub_left {u : ℝ → F} (hu : MemLp u ⊤ volume) (μ : ℝ) :
    MemLp (fun t ↦ u (μ - t)) ⊤ volume := by
  have hmp := (measurePreserving_add_left volume μ).comp (Measure.measurePreserving_neg volume)
  simpa only [Function.comp_def, ← sub_eq_add_neg] using hu.comp_measurePreserving hmp

/-- Time reflection `t ↦ u (μ - t)` preserves `admissibleControls U`. -/
theorem reflect_mem_admissibleControls {U : Set F} {u : ℝ → F}
    (hu : u ∈ admissibleControls U) (μ : ℝ) : (fun t ↦ u (μ - t)) ∈ admissibleControls U := by
  rw [mem_admissibleControls_iff] at hu ⊢
  have hmp := (measurePreserving_add_left volume μ).comp (Measure.measurePreserving_neg volume)
  refine ⟨memLp_top_comp_sub_left hu.1 μ, ?_⟩
  simpa only [Function.comp_apply, ← sub_eq_add_neg] using hmp.quasiMeasurePreserving.ae hu.2

/-- Measurable piecewise concatenation preserves `MemLp · ⊤ volume`. -/
theorem memLp_top_piecewise {s : Set ℝ} [∀ t, Decidable (t ∈ s)] (hs : MeasurableSet s)
    {u v : ℝ → F} (hu : MemLp u ⊤ volume) (hv : MemLp v ⊤ volume) :
    MemLp (s.piecewise u v) ⊤ volume := by
  have heq : s.piecewise u v = s.indicator u + sᶜ.indicator v := by
    ext1 t; by_cases ht : t ∈ s <;> simp [Set.piecewise, ht]
  exact heq ▸ (hu.indicator hs.nullMeasurableSet).add (hv.indicator hs.compl.nullMeasurableSet)

/-- Measurable piecewise concatenation preserves `admissibleControls U`. -/
theorem piecewise_mem_admissibleControls {U : Set F} {s : Set ℝ} [∀ t, Decidable (t ∈ s)]
    (hs : MeasurableSet s) {u v : ℝ → F}
    (hu : u ∈ admissibleControls U) (hv : v ∈ admissibleControls U) :
    s.piecewise u v ∈ admissibleControls U := by
  rw [mem_admissibleControls_iff] at hu hv ⊢
  refine ⟨memLp_top_piecewise hs hu.1 hv.1, ?_⟩
  filter_upwards [hu.2, hv.2] with t hut hvt
  by_cases ht : t ∈ s <;> simp [Set.piecewise, ht, hut, hvt]

/-- Piecewise concatenation on `Ico a b` preserves `admissibleControls U`. -/
theorem piecewise_Ico_mem_admissibleControls {U : Set F} (a b : ℝ) {u v : ℝ → F}
    (hu : u ∈ admissibleControls U) (hv : v ∈ admissibleControls U) :
    (Ico a b).piecewise u v ∈ admissibleControls U :=
  piecewise_mem_admissibleControls measurableSet_Ico hu hv

/-- Piecewise concatenation on `Icc a b` preserves `admissibleControls U`. -/
theorem piecewise_Icc_mem_admissibleControls {U : Set F} (a b : ℝ) {u v : ℝ → F}
    (hu : u ∈ admissibleControls U) (hv : v ∈ admissibleControls U) :
    (Icc a b).piecewise u v ∈ admissibleControls U :=
  piecewise_mem_admissibleControls measurableSet_Icc hu hv

/-- Equivalence classes in `Lp F ⊤ volume` taking values in `U` almost everywhere. -/
def admissibleControlsLp (U : Set F) : Set (Lp F ⊤ (volume : Measure ℝ)) :=
  {u : Lp F ⊤ (volume : Measure ℝ) | ∀ᵐ t ∂volume, (u : ℝ → F) t ∈ U}

theorem admissibleControlsLp_def (U : Set F) :
    admissibleControlsLp U =
      {u : Lp F ⊤ (volume : Measure ℝ) | ∀ᵐ t ∂volume, (u : ℝ → F) t ∈ U} := by rfl

@[simp] theorem mem_admissibleControlsLp_iff {U : Set F} {u : Lp F ⊤ (volume : Measure ℝ)} :
    u ∈ admissibleControlsLp U ↔ ∀ᵐ t ∂volume, (u : ℝ → F) t ∈ U := by rfl

/-- Equivalence between `admissibleControls U` membership of a representative and
`admissibleControlsLp U` membership of `u`. -/
theorem coe_mem_admissibleControls_iff {U : Set F} {u : Lp F ⊤ (volume : Measure ℝ)} :
    (u : ℝ → F) ∈ admissibleControls U ↔ u ∈ admissibleControlsLp U := by simp [Lp.memLp u]

/-- Coercing `u ∈ admissibleControlsLp U` to a function yields an admissible control. -/
theorem coe_mem_admissibleControls {U : Set F} {u : Lp F ⊤ (volume : Measure ℝ)}
    (hu : u ∈ admissibleControlsLp U) : (u : ℝ → F) ∈ admissibleControls U :=
  coe_mem_admissibleControls_iff.mpr hu

/-- Equivalence between `admissibleControlsLp U` membership of `hu.toLp u` and
`admissibleControls U` membership of `u`. -/
theorem toLp_mem_admissibleControlsLp_iff {U : Set F} {u : ℝ → F}
    (hu : MemLp u ⊤ (volume : Measure ℝ)) :
    hu.toLp u ∈ admissibleControlsLp U ↔ u ∈ admissibleControls U := by
  rw [mem_admissibleControlsLp_iff, mem_admissibleControls_iff, and_iff_right hu]
  exact eventually_congr (hu.coeFn_toLp.mono fun _ ht ↦ by rw [ht])

/-- Projecting `u ∈ admissibleControls U` to `Lp F ⊤ volume` lands in `admissibleControlsLp U`. -/
theorem toLp_mem_admissibleControlsLp {U : Set F} {u : ℝ → F} (hu : u ∈ admissibleControls U) :
    (mem_admissibleControls_iff.mp hu).1.toLp u ∈ admissibleControlsLp U :=
  (toLp_mem_admissibleControlsLp_iff (mem_admissibleControls_iff.mp hu).1).mpr hu

end AdmissibleControlsBasic

section AdmissibleControlsConvex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Convexity of `admissibleControls U` when `U` is convex. -/
theorem convex_admissibleControls {U : Set F} (hU : Convex ℝ U) :
    Convex ℝ (admissibleControls U) := by
  intro u hu v hv a b ha hb hab
  rw [mem_admissibleControls_iff] at hu hv ⊢
  refine ⟨(hu.1.const_smul a).add (hv.1.const_smul b), ?_⟩
  filter_upwards [hu.2, hv.2] with _ hut hvt using hU hut hvt ha hb hab

/-- Scaling an admissible control by `α ∈ [0, 1]` preserves `admissibleControls U` when `U` is
convex and `0 ∈ U`. -/
theorem smul_mem_admissibleControls {U : Set F} (hU : Convex ℝ U) (h0 : (0 : F) ∈ U)
    {u : ℝ → F} (hu : u ∈ admissibleControls U) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    α • u ∈ admissibleControls U := by
  simpa only [smul_zero, add_zero] using
    convex_admissibleControls hU hu (zero_mem_admissibleControls h0) hα.1
      (sub_nonneg.mpr hα.2) (add_sub_cancel α 1)

/-- Convexity of `admissibleControlsLp U` when `U` is convex. -/
theorem convex_admissibleControlsLp {U : Set F} (hU : Convex ℝ U) :
    Convex ℝ (admissibleControlsLp U) := by
  intro u hu v hv a b ha hb hab
  rw [mem_admissibleControlsLp_iff] at hu hv ⊢
  filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v, hu, hv]
    with t hadd ha_u hb_v hut hvt
  rw [hadd, Pi.add_apply, ha_u, hb_v, Pi.smul_apply, Pi.smul_apply]
  exact hU hut hvt ha hb hab

/-- Scaling `u ∈ admissibleControlsLp U` by `r ∈ [0, 1)` lands in
`interior (admissibleControlsLp U)` whenever `U` is convex and `0 ∈ interior U`. -/
theorem smul_mem_interior_admissibleControlsLp {U : Set F} (hU : Convex ℝ U)
    (h0 : (0 : F) ∈ interior U) {u : Lp F ⊤ (volume : Measure ℝ)}
    (hu : u ∈ admissibleControlsLp U) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    r • u ∈ interior (admissibleControlsLp U) := by
  rw [mem_admissibleControlsLp_iff] at hu
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨(1 - r) * δ, mul_pos h1r hδ, fun v hv ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hv; rw [mem_admissibleControlsLp_iff]
  filter_upwards [hu, ae_norm_le_lpNorm (v - r • u), Lp.coeFn_sub v (r • u), Lp.coeFn_smul r u]
    with t hut hwt hsub hsmul
  let z : F := (1 - r)⁻¹ • ((v - r • u : Lp F ⊤ (volume : Measure ℝ)) : ℝ → F) t
  have hz : z ∈ Metric.ball (0 : F) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1r.le)]
    exact (mul_le_mul_of_nonneg_left hwt (inv_nonneg.mpr h1r.le)).trans_lt
      ((inv_mul_lt_iff₀ h1r).mpr hv)
  have hv_eq : (v : ℝ → F) t = r • (u : ℝ → F) t + (1 - r) • z := by
    dsimp only [z]
    rw [smul_inv_smul₀ h1r.ne', hsub, Pi.sub_apply, hsmul, Pi.smul_apply, add_sub_cancel]
  exact hv_eq ▸ hU hut (hball hz) hr0 h1r.le (add_sub_cancel r 1)

/-- Density of `interior (admissibleControlsLp U)` in `admissibleControlsLp U` when `U` is convex
and `0 ∈ interior U`. -/
theorem subset_closure_interior_admissibleControlsLp {U : Set F} (hU : Convex ℝ U)
    (h0 : (0 : F) ∈ interior U) :
    admissibleControlsLp U ⊆ closure (interior (admissibleControlsLp U)) := by
  intro (u : Lp F ⊤ (volume : Measure ℝ)) hu
  have hcont : Continuous (fun r : ℝ ↦ r • u) := continuous_id.smul continuous_const
  have htend : Tendsto (fun r : ℝ ↦ r • u) (𝓝[<] (1 : ℝ)) (𝓝 u) := by
    simpa only [one_smul] using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto (1 : ℝ))
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact smul_mem_interior_admissibleControlsLp hU h0 hu hr.1.le hr.2

end AdmissibleControlsConvex

section ControlIntegrability

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise application of an essentially bounded operator family to an essentially bounded
control remains in `MemLp · ⊤ μ`. -/
theorem memLp_top_clm_apply {μ : Measure ℝ} {B : ℝ → F →L[ℝ] E} {u : ℝ → F}
    (hB : MemLp B ⊤ μ) (hu : MemLp u ⊤ μ) : MemLp (fun t ↦ B t (u t)) ⊤ μ := by
  have hmeas : AEStronglyMeasurable (fun t ↦ B t (u t)) μ :=
    (ContinuousLinearMap.id ℝ (F →L[ℝ] E)).isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      (hB.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
  refine memLp_top_of_bound hmeas (‖hB.toLp B‖ * ‖hu.toLp u‖) ?_
  filter_upwards [hB.coeFn_toLp, ae_norm_le_lpNorm (hB.toLp B),
      hu.coeFn_toLp, ae_norm_le_lpNorm (hu.toLp u)] with t hBeq hBn hueq hun
  rw [← hBeq, ← hueq]
  exact ((hB.toLp B t).le_opNorm _).trans (mul_le_mul hBn hun (norm_nonneg _) (norm_nonneg _))

/-- Pointwise application `t ↦ B t (u t)` is locally integrable on `ℝ` when `B, u ∈ L^∞(ℝ)`. -/
theorem locallyIntegrable_clm_apply {B : ℝ → F →L[ℝ] E} {u : ℝ → F}
    (hB : MemLp B ⊤ volume) (hu : MemLp u ⊤ volume) :
    LocallyIntegrable (fun t ↦ B t (u t)) volume :=
  (memLp_top_clm_apply hB hu).locallyIntegrable le_top

end ControlIntegrability

/-! ### 2. Carathéodory trajectories and variation of parameters -/

section ControlTrajectory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Carathéodory trajectory `t ↦ φ(t; t₀, x₀, u)` of `x'(t) = A(t) x(t) + B(t) u(t)` with
`x(t₀) = x₀`. -/
noncomputable def controlTrajectory (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E)
    (t₀ : ℝ) (x₀ : E) (u : ℝ → F) (t : ℝ) : E :=
  ODE.l1VariationOfConstants A (fun s ↦ B s (u s)) t₀ x₀ t

theorem controlTrajectory_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E)
    (t₀ : ℝ) (x₀ : E) (u : ℝ → F) (t : ℝ) :
    controlTrajectory A B t₀ x₀ u t =
      ODE.l1VariationOfConstants A (fun s ↦ B s (u s)) t₀ x₀ t := by rfl

/-- Variation-of-parameters formula expressing `controlTrajectory` via `ODE.l1LinearPropagator`. -/
theorem controlTrajectory_eq_propagator_add_integral (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E)
    (t₀ : ℝ) (x₀ : E) (u : ℝ → F) (t : ℝ) :
    controlTrajectory A B t₀ x₀ u t =
      ODE.l1LinearPropagator A t t₀ x₀ +
        ∫ s in t₀..t, ODE.l1LinearPropagator A t s (B s (u s)) := by rfl

@[simp] theorem controlTrajectory_self (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E)
    (t₀ : ℝ) (x₀ : E) (u : ℝ → F) : controlTrajectory A B t₀ x₀ u t₀ = x₀ :=
  ODE.l1VariationOfConstants_self A (fun s ↦ B s (u s)) t₀ x₀

@[simp] theorem controlTrajectory_zero_control (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E)
    (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    controlTrajectory A B t₀ x₀ 0 t = ODE.l1LinearPropagator A t t₀ x₀ := by
  simp [controlTrajectory_eq_propagator_add_integral]

/-- Decomposition of `controlTrajectory` into homogeneous evolution plus zero-state response. -/
theorem controlTrajectory_eq_propagator_add_zero (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E)
    (t₀ : ℝ) (x₀ : E) (u : ℝ → F) (t : ℝ) :
    controlTrajectory A B t₀ x₀ u t =
      ODE.l1LinearPropagator A t t₀ x₀ + controlTrajectory A B t₀ 0 u t := by
  simp [controlTrajectory_eq_propagator_add_integral]

/-- Global Carathéodory existence and uniqueness for `controlTrajectory`. -/
theorem existsUnique_ae_hasDerivAt_controlTrajectory {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    {u : ℝ → F} (hA : LocallyIntegrable A volume)
    (hBu : LocallyIntegrable (fun s ↦ B s (u s)) volume) (t₀ : ℝ) (x₀ : E) :
    ∃! y : ℝ → E, y t₀ = x₀ ∧ (∀ a b : ℝ, AbsolutelyContinuousOnInterval y a b) ∧
      ∀ a b : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y (A t (y t) + B t (u t)) t :=
  ODE.existsUnique_ae_hasDerivAt_l1VariationOfConstants hA hBu t₀ x₀

/-- Cocycle concatenation law for `controlTrajectory` across an intermediate time `s`. -/
theorem controlTrajectory_comp {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {u : ℝ → F}
    (hA : LocallyIntegrable A volume) (hBu : LocallyIntegrable (fun r ↦ B r (u r)) volume)
    (t₀ s : ℝ) (x₀ : E) (t : ℝ) :
    controlTrajectory A B s (controlTrajectory A B t₀ x₀ u s) u t =
      controlTrajectory A B t₀ x₀ u t :=
  ODE.l1VariationOfConstants_comp hA hBu t₀ s x₀ t

/-- Factorization of `controlTrajectory` through an arbitrary reference time `r`. -/
theorem controlTrajectory_eq_comp_add_integral {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    {u : ℝ → F} (hA : LocallyIntegrable A volume)
    (hBu : LocallyIntegrable (fun s ↦ B s (u s)) volume) (t₀ : ℝ) (x₀ : E) (r t : ℝ) :
    controlTrajectory A B t₀ x₀ u t =
      ODE.l1LinearPropagator A t r
        (ODE.l1LinearPropagator A r t₀ x₀ +
          ∫ s in t₀..t, ODE.l1LinearPropagator A r s (B s (u s))) :=
  ODE.l1VariationOfConstants_eq_comp_add_integral hA hBu t₀ x₀ r t

/-- Controls agreeing almost everywhere on `uIoc t₀ t` generate the same state at time `t`. -/
theorem controlTrajectory_congr_ae {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    {u₁ u₂ : ℝ → F} {t₀ t : ℝ} (x₀ : E)
    (hu : ∀ᵐ s ∂volume.restrict (uIoc t₀ t), u₁ s = u₂ s) :
    controlTrajectory A B t₀ x₀ u₁ t = controlTrajectory A B t₀ x₀ u₂ t := by
  rw [controlTrajectory_eq_propagator_add_integral, controlTrajectory_eq_propagator_add_integral]
  rw [ae_restrict_iff' measurableSet_uIoc] at hu
  exact congrArg _ (intervalIntegral.integral_congr_ae (hu.mono fun _ hs hm ↦ by rw [hs hm]))

/-- Additivity of `controlTrajectory` with respect to initial states and controls. -/
theorem controlTrajectory_add {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {u₁ u₂ : ℝ → F}
    (hA : LocallyIntegrable A volume) (hBu₁ : LocallyIntegrable (fun s ↦ B s (u₁ s)) volume)
    (hBu₂ : LocallyIntegrable (fun s ↦ B s (u₂ s)) volume) (t₀ : ℝ) (x₁ x₂ : E) (t : ℝ) :
    controlTrajectory A B t₀ (x₁ + x₂) (u₁ + u₂) t =
      controlTrajectory A B t₀ x₁ u₁ t + controlTrajectory A B t₀ x₂ u₂ t := by
  simp only [controlTrajectory_eq_propagator_add_integral, Pi.add_apply, map_add]
  rw [intervalIntegral.integral_add
    (ODE.intervalIntegrable_l1LinearPropagator_apply hA hBu₁ t t₀ t)
    (ODE.intervalIntegrable_l1LinearPropagator_apply hA hBu₂ t t₀ t)]
  abel

/-- Scalar homogeneity of `controlTrajectory` with respect to `(x₀, u)`. -/
theorem controlTrajectory_smul (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E)
    (c : ℝ) (t₀ : ℝ) (x₀ : E) (u : ℝ → F) (t : ℝ) :
    controlTrajectory A B t₀ (c • x₀) (c • u) t = c • controlTrajectory A B t₀ x₀ u t := by
  simp [controlTrajectory_eq_propagator_add_integral, intervalIntegral.integral_smul, smul_add]

/-- Affine combination law for `controlTrajectory` at fixed initial state `x₀` when `a + b = 1`. -/
theorem controlTrajectory_affine_comb {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {u₁ u₂ : ℝ → F}
    (hA : LocallyIntegrable A volume) (hBu₁ : LocallyIntegrable (fun s ↦ B s (u₁ s)) volume)
    (hBu₂ : LocallyIntegrable (fun s ↦ B s (u₂ s)) volume)
    {a b : ℝ} (hab : a + b = 1) (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    controlTrajectory A B t₀ x₀ (a • u₁ + b • u₂) t =
      a • controlTrajectory A B t₀ x₀ u₁ t + b • controlTrajectory A B t₀ x₀ u₂ t := by
  have h1 : LocallyIntegrable (fun s ↦ B s ((a • u₁) s)) volume := by
    simpa only [Pi.smul_def, map_smul] using hBu₁.smul a
  have h2 : LocallyIntegrable (fun s ↦ B s ((b • u₂) s)) volume := by
    simpa only [Pi.smul_def, map_smul] using hBu₂.smul b
  conv_lhs => rw [show x₀ = a • x₀ + b • x₀ by rw [← add_smul, hab, one_smul]]
  rw [controlTrajectory_add hA h1 h2, controlTrajectory_smul, controlTrajectory_smul]

/-- Integer-period shift identity for `controlTrajectory` when `A` and `B` are `T`-periodic. -/
theorem controlTrajectory_add_int_mul_period {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (k : ℤ) (t₀ : ℝ) (x₀ : E) (u : ℝ → F) (t : ℝ) :
    controlTrajectory A B (t₀ + k * T) x₀ u (t + k * T) =
      controlTrajectory A B t₀ x₀ (fun s ↦ u (s + k * T)) t := by
  rw [controlTrajectory_eq_propagator_add_integral, controlTrajectory_eq_propagator_add_integral,
    ODE.l1LinearPropagator_add_int_mul hA hAper k t t₀,
    ← intervalIntegral.integral_comp_add_right
      (fun s ↦ ODE.l1LinearPropagator A (t + k * T) s (B s (u s))) (k * T)]
  exact congrArg _ (intervalIntegral.integral_congr fun s _ ↦ by
    rw [ODE.l1LinearPropagator_add_int_mul hA hAper k t s, hBper.int_mul k s])

/-- Natural-period shift identity for `controlTrajectory` when `A` and `B` are `T`-periodic. -/
theorem controlTrajectory_add_nat_mul_period {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (k : ℕ) (t₀ : ℝ) (x₀ : E) (u : ℝ → F) (t : ℝ) :
    controlTrajectory A B (t₀ + k * T) x₀ u (t + k * T) =
      controlTrajectory A B t₀ x₀ (fun s ↦ u (s + k * T)) t := by
  simpa only [Int.cast_natCast] using
    controlTrajectory_add_int_mul_period hA hAper hBper (k : ℤ) t₀ x₀ u t

end ControlTrajectory

/-! ### 3. Time reversal, reachable sets, controllable sets, and monodromy concatenation -/

section ReversedDefs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma locallyIntegrable_shift_left {A : ℝ → E →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (τ : ℝ) :
    LocallyIntegrable (fun r ↦ A (τ + r)) volume :=
  (locallyIntegrable_map_homeomorph (Homeomorph.addLeft τ)).mp
    ((measurePreserving_add_left volume τ).map_eq.symm ▸ hA)

/-- Time-reversed homogeneous generator `t ↦ -A(μ - t)` centered at `μ ∈ ℝ`. -/
def reversedA (μ : ℝ) (A : ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E := -A (μ - t)

theorem reversedA_def (μ : ℝ) (A : ℝ → E →L[ℝ] E) (t : ℝ) : reversedA μ A t = -A (μ - t) := by rfl

@[simp] theorem reversedA_apply (μ : ℝ) (A : ℝ → E →L[ℝ] E) (t : ℝ) :
    reversedA μ A t = -A (μ - t) := by rfl

@[simp] theorem reversedA_zero_eq_timeReverse (A : ℝ → E →L[ℝ] E) :
    reversedA 0 A = timeReverse A := by ext1 t; simp [reversedA_apply, timeReverse_apply]

@[simp] theorem reversedA_reversedA (μ : ℝ) (A : ℝ → E →L[ℝ] E) :
    reversedA μ (reversedA μ A) = A := by ext1 t; simp [reversedA_apply]

/-- Time-reversed control operator `t ↦ -B(μ - t)` centered at `μ ∈ ℝ`. -/
def reversedB (μ : ℝ) (B : ℝ → F →L[ℝ] E) (t : ℝ) : F →L[ℝ] E := -B (μ - t)

theorem reversedB_def (μ : ℝ) (B : ℝ → F →L[ℝ] E) (t : ℝ) : reversedB μ B t = -B (μ - t) := by rfl

@[simp] theorem reversedB_apply (μ : ℝ) (B : ℝ → F →L[ℝ] E) (t : ℝ) :
    reversedB μ B t = -B (μ - t) := by rfl

@[simp] theorem reversedB_reversedB (μ : ℝ) (B : ℝ → F →L[ℝ] E) :
    reversedB μ (reversedB μ B) = B := by ext1 t; simp [reversedB_apply]

/-- Time reversal at `μ` preserves local integrability of `A`. -/
theorem locallyIntegrable_reversedA {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume)
    (μ : ℝ) : LocallyIntegrable (reversedA μ A) volume := by
  have heq : reversedA μ A = timeReverse (fun r ↦ A (μ + r)) := by
    ext1 t; simp [reversedA_apply, timeReverse_apply, sub_eq_add_neg]
  exact heq ▸ locallyIntegrable_timeReverse (locallyIntegrable_shift_left hA μ)

/-- Time reversal at `μ` preserves `MemLp · ⊤ volume` of `B`. -/
theorem memLp_reversedB {B : ℝ → F →L[ℝ] E} (hB : MemLp B ⊤ volume) (μ : ℝ) :
    MemLp (reversedB μ B) ⊤ volume := (memLp_top_comp_sub_left hB μ).neg

/-- Time reversal at `μ` preserves `T`-periodicity of `A`. -/
theorem periodic_reversedA {A : ℝ → E →L[ℝ] E} {T : ℝ} (hAper : Function.Periodic A T) (μ : ℝ) :
    Function.Periodic (reversedA μ A) T := fun t ↦ by
  simp only [reversedA_apply, sub_add_eq_sub_sub, hAper.sub_eq (μ - t)]

/-- Time reversal at `μ` preserves `T`-periodicity of `B`. -/
theorem periodic_reversedB {B : ℝ → F →L[ℝ] E} {T : ℝ} (hBper : Function.Periodic B T) (μ : ℝ) :
    Function.Periodic (reversedB μ B) T := fun t ↦ by
  simp only [reversedB_apply, sub_add_eq_sub_sub, hBper.sub_eq (μ - t)]

/-- Shifting the reversal center `μ` by `k * T` leaves `reversedA` unchanged for `T`-periodic `A`.
-/
theorem reversedA_add_int_mul_period {A : ℝ → E →L[ℝ] E} {T : ℝ}
    (hAper : Function.Periodic A T) (μ : ℝ) (k : ℤ) :
    reversedA (μ + k * T) A = reversedA μ A := by
  ext1 t; rw [reversedA_apply, reversedA_apply, show μ + k * T - t = (μ - t) + k * T by ring,
    hAper.int_mul k (μ - t)]

/-- Shifting the reversal center `μ` by `k * T` leaves `reversedB` unchanged for `T`-periodic `B`.
-/
theorem reversedB_add_int_mul_period {B : ℝ → F →L[ℝ] E} {T : ℝ}
    (hBper : Function.Periodic B T) (μ : ℝ) (k : ℤ) :
    reversedB (μ + k * T) B = reversedB μ B := by
  ext1 t; rw [reversedB_apply, reversedB_apply, show μ + k * T - t = (μ - t) + k * T by ring,
    hBper.int_mul k (μ - t)]

end ReversedDefs

section ReachableAndControllable

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma l1LinearPropagator_shift_left {A : ℝ → E →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (τ t s : ℝ) :
    ODE.l1LinearPropagator (fun r ↦ A (τ + r)) t s =
      ODE.l1LinearPropagator A (τ + t) (τ + s) := by
  have hAτ := locallyIntegrable_shift_left hA τ
  ext x; let z : ℝ → E := fun r ↦ ODE.l1LinearPropagator A (τ + r) (τ + s) x
  have hz_cont : ContinuousOn z (uIcc s t) :=
    ((ContinuousLinearMap.apply ℝ E x).continuous.comp
      ((ODE.continuous_l1LinearPropagator_left hA (τ + s)).comp
        (continuous_const.add continuous_id))).continuousOn
  have hz_int : ∀ r ∈ uIcc s t, z r = z s + ∫ σ in s..r, A (τ + σ) (z σ) := fun r _ ↦ by
    rw [show z s = x by simp [z], intervalIntegral.integral_comp_add_left
      (fun ξ ↦ A ξ (ODE.l1LinearPropagator A ξ (τ + s) x)) τ]
    exact ODE.l1LinearPropagator_apply_eq_add_intervalIntegral hA (τ + r) (τ + s) x
  have hIcc := hAτ.integrableOn_isCompact (isCompact_Icc (a := min s t) (b := max s t))
  simpa [z] using
    (ODE.eq_l1LinearPropagator_apply hIcc.aestronglyMeasurable hIcc.norm hz_cont hz_int).symm

/-- Reachable set at time `t` from initial pair `(t₀, x)` under controls in `admissibleControls U`.
-/
def reachableSet (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (t t₀ : ℝ) (x : E) : Set E :=
  {y | ∃ u ∈ admissibleControls U, controlTrajectory A B t₀ x u t = y}

theorem reachableSet_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (t t₀ : ℝ) (x : E) :
    reachableSet A B U t t₀ x =
      {y | ∃ u ∈ admissibleControls U, controlTrajectory A B t₀ x u t = y} := by rfl

@[simp] theorem mem_reachableSet_iff {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    {t t₀ : ℝ} {x y : E} :
    y ∈ reachableSet A B U t t₀ x ↔
      ∃ u ∈ admissibleControls U, controlTrajectory A B t₀ x u t = y := by rfl

/-- Representation of `reachableSet` as the image of `admissibleControlsLp U`. -/
theorem reachableSet_eq_image_admissibleControlsLp (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E)
    (U : Set F) (t t₀ : ℝ) (x : E) :
    reachableSet A B U t t₀ x =
      (fun u : Lp F ⊤ (volume : Measure ℝ) ↦ controlTrajectory A B t₀ x (u : ℝ → F) t) ''
        admissibleControlsLp U := by
  ext y; simp only [mem_reachableSet_iff, mem_image]
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨(mem_admissibleControls_iff.mp hu).1.toLp u,
    toLp_mem_admissibleControlsLp hu,
    (controlTrajectory_congr_ae x
      (ae_restrict_of_ae (mem_admissibleControls_iff.mp hu).1.coeFn_toLp)).trans h⟩,
    fun ⟨u, hu, h⟩ ↦ ⟨(u : ℝ → F), coe_mem_admissibleControls hu, h⟩⟩

/-- Union of forward-time reachable sets from `(t₀, x)` over all `t ≥ t₀`. -/
def reachableFrom (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (t₀ : ℝ) (x : E) : Set E :=
  ⋃ t ≥ t₀, reachableSet A B U t t₀ x

theorem reachableFrom_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F)
    (t₀ : ℝ) (x : E) : reachableFrom A B U t₀ x = ⋃ t ≥ t₀, reachableSet A B U t t₀ x := by rfl

@[simp] theorem mem_reachableFrom_iff {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    {t₀ : ℝ} {x y : E} :
    y ∈ reachableFrom A B U t₀ x ↔ ∃ t ≥ t₀, y ∈ reachableSet A B U t t₀ x := by
  simp [reachableFrom_def]

/-- Set of states at time `t` steerable to `x` at time `t₀` under `admissibleControls U`. -/
def controllableSet (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F)
    (t t₀ : ℝ) (x : E) : Set E :=
  {y | ∃ u ∈ admissibleControls U, controlTrajectory A B t y u t₀ = x}

theorem controllableSet_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F)
    (t t₀ : ℝ) (x : E) :
    controllableSet A B U t t₀ x =
      {y | ∃ u ∈ admissibleControls U, controlTrajectory A B t y u t₀ = x} := by rfl

@[simp] theorem mem_controllableSet_iff {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    {t t₀ : ℝ} {x y : E} :
    y ∈ controllableSet A B U t t₀ x ↔
      ∃ u ∈ admissibleControls U, controlTrajectory A B t y u t₀ = x := by rfl

/-- Union of controllable sets to `(t₀, x)` over all `t ≤ t₀`. -/
def controllableTo (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F) (t₀ : ℝ) (x : E) : Set E :=
  ⋃ t ≤ t₀, controllableSet A B U t t₀ x

theorem controllableTo_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) (U : Set F)
    (t₀ : ℝ) (x : E) : controllableTo A B U t₀ x = ⋃ t ≤ t₀, controllableSet A B U t t₀ x := by rfl

@[simp] theorem mem_controllableTo_iff {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    {t₀ : ℝ} {x y : E} :
    y ∈ controllableTo A B U t₀ x ↔ ∃ t ≤ t₀, y ∈ controllableSet A B U t t₀ x := by
  simp [controllableTo_def]

/-- Convexity of `reachableSet A B U t t₀ x` when the control range `U` is convex. -/
theorem convex_reachableSet {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) (hU : Convex ℝ U)
    (t t₀ : ℝ) (x : E) : Convex ℝ (reachableSet A B U t t₀ x) := by
  rintro y₁ ⟨u₁, hu₁, rfl⟩ y₂ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
  refine ⟨a • u₁ + b • u₂, convex_admissibleControls hU hu₁ hu₂ ha hb hab, ?_⟩
  exact controlTrajectory_affine_comb hA
    (locallyIntegrable_clm_apply hB (mem_admissibleControls_iff.mp hu₁).1)
    (locallyIntegrable_clm_apply hB (mem_admissibleControls_iff.mp hu₂).1) hab t₀ x t

/-- Invariance of `reachableSet` under simultaneous integer-period shifts of `t` and `t₀`. -/
theorem reachableSet_eq_add_int_mul_period {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (U : Set F) (k : ℤ) (t t₀ : ℝ) (x : E) :
    reachableSet A B U t t₀ x = reachableSet A B U (t + k * T) (t₀ + k * T) x := by
  ext y; simp only [mem_reachableSet_iff]
  refine ⟨fun ⟨u, hu, h⟩ ↦ ⟨fun s ↦ u (s + -(k * T)), shift_mem_admissibleControls hu (-(k * T)),
      ?_⟩, fun ⟨u, hu, h⟩ ↦ ⟨fun s ↦ u (s + k * T), shift_mem_admissibleControls hu (k * T),
      (controlTrajectory_add_int_mul_period hA hAper hBper k t₀ x u t).symm.trans h⟩⟩
  rw [← h, controlTrajectory_add_int_mul_period hA hAper hBper k t₀ x _ t]
  congr 1; ext1 s; simp

/-- Invariance of `reachableSet` under simultaneous natural-period shifts of `t` and `t₀`. -/
theorem reachableSet_eq_add_nat_mul_period {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (U : Set F) (k : ℕ) (t t₀ : ℝ) (x : E) :
    reachableSet A B U t t₀ x = reachableSet A B U (t + k * T) (t₀ + k * T) x := by
  simpa only [Int.cast_natCast] using
    reachableSet_eq_add_int_mul_period hA hAper hBper U (k : ℤ) t t₀ x

private lemma ae_notMem_uIcc_of_collinear {a b T t₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᵐ s ∂volume.restrict (uIoc (a * T + t₀) ((a + b) * T + t₀)),
      s ∉ uIcc t₀ (a * T + t₀) := by
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [show ∀ᵐ s : ℝ ∂volume, s ≠ a * T + t₀ by simp [ae_iff]] with s hsr hs_ioc hs_icc
  rcases le_total 0 T with hT | hT
  · rw [uIoc_of_le (by rw [add_mul]; linarith [mul_nonneg hb hT])] at hs_ioc
    rw [uIcc_of_le (le_add_of_nonneg_left (mul_nonneg ha hT))] at hs_icc
    linarith [hs_ioc.1, hs_icc.2]
  · rw [uIoc_of_ge (by rw [add_mul]; linarith [mul_nonpos_of_nonneg_of_nonpos hb hT])] at hs_ioc
    rw [uIcc_of_ge (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos ha hT))] at hs_icc
    exact hsr (le_antisymm hs_ioc.2 hs_icc.1)

/-- Natural-number monodromy power law at arbitrary phase `τ`. -/
theorem l1LinearPropagator_nat_mul_add {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume)
    {T : ℝ} (hAper : Function.Periodic A T) (τ : ℝ) (k : ℕ) :
    ODE.l1LinearPropagator A ((k : ℝ) * T + τ) τ = ODE.l1LinearPropagator A (T + τ) τ ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, pow_succ', ContinuousLinearMap.mul_def, ← ih]
    have hp := ODE.l1LinearPropagator_add_int_mul hA hAper (n : ℤ) (T + τ) τ
    have hstep : ODE.l1LinearPropagator A ((n : ℝ) * T + T + τ) ((n : ℝ) * T + τ) =
        ODE.l1LinearPropagator A (T + τ) τ := by
      simpa only [Int.cast_natCast, show T + τ + (n : ℝ) * T = (n : ℝ) * T + T + τ by ring,
        show τ + (n : ℝ) * T = (n : ℝ) * T + τ by ring] using hp
    rw [← hstep, ODE.l1LinearPropagator_comp_of_locallyIntegrable hA]

/-- Concatenation rule `x + U_A(kT + τ, τ) y ∈ reachableSet A B U ((k + ℓ)T + τ) τ 0` for
`T`-periodic systems. -/
theorem add_propagator_mem_reachableSet {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    {k ℓ : ℕ} {τ : ℝ} {x y : E}
    (hx : x ∈ reachableSet A B U ((k : ℝ) * T + τ) τ 0)
    (hy : y ∈ reachableSet A B U ((ℓ : ℝ) * T + τ) τ 0) :
    x + ODE.l1LinearPropagator A ((k : ℝ) * T + τ) τ y ∈
      reachableSet A B U (((k + ℓ : ℕ) : ℝ) * T + τ) τ 0 := by
  classical
  rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, hy_eq⟩
  let r : ℝ := (ℓ : ℝ) * T + τ
  let w : ℝ → F := (uIcc τ r).piecewise v (fun s ↦ u (s + -((ℓ : ℝ) * T)))
  have hw : w ∈ admissibleControls U := piecewise_mem_admissibleControls measurableSet_uIcc hv
    (shift_mem_admissibleControls hu (-((ℓ : ℝ) * T)))
  refine ⟨w, hw, ?_⟩
  rw [← controlTrajectory_comp hA
    (locallyIntegrable_clm_apply hB (mem_admissibleControls_iff.mp hw).1)
    τ r 0 (((k + ℓ : ℕ) : ℝ) * T + τ)]
  have h1 : controlTrajectory A B τ 0 w r = y := by
    rw [← hy_eq]; refine controlTrajectory_congr_ae 0 ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    exact Filter.Eventually.of_forall fun s hs ↦ Set.piecewise_eq_of_mem _ _ _ (uIoc_subset_uIcc hs)
  have h2 : controlTrajectory A B r y w (((k + ℓ : ℕ) : ℝ) * T + τ) =
      controlTrajectory A B r y (fun s ↦ u (s + -((ℓ : ℝ) * T))) (((k + ℓ : ℕ) : ℝ) * T + τ) := by
    refine controlTrajectory_congr_ae y ?_
    rw [show ((k + ℓ : ℕ) : ℝ) * T + τ = ((ℓ : ℝ) + (k : ℝ)) * T + τ by push_cast; ring]
    filter_upwards [ae_notMem_uIcc_of_collinear (Nat.cast_nonneg ℓ) (Nat.cast_nonneg k)]
      with s hs using Set.piecewise_eq_of_notMem _ _ _ hs
  rw [h1, h2, controlTrajectory_eq_propagator_add_zero, show r = τ + (ℓ : ℝ) * T by ring,
    show ((k + ℓ : ℕ) : ℝ) * T + τ = ((k : ℝ) * T + τ) + (ℓ : ℝ) * T by push_cast; ring,
    show ODE.l1LinearPropagator A (((k : ℝ) * T + τ) + (ℓ : ℝ) * T) (τ + (ℓ : ℝ) * T) =
      ODE.l1LinearPropagator A ((k : ℝ) * T + τ) τ from by
        simpa only [Int.cast_natCast] using
          ODE.l1LinearPropagator_add_int_mul hA hAper (ℓ : ℤ) ((k : ℝ) * T + τ) τ,
    controlTrajectory_add_nat_mul_period hA hAper hBper ℓ τ 0 _ ((k : ℝ) * T + τ), add_comm]
  congr 1; congr 1; ext1 s; simp

/-- Monodromy-power concatenation rule
`x + U_A(kT + τ, τ) y = x + (U_A(T + τ, τ)^k) y ∈ reachableSet A B U ((k + ℓ)T + τ) τ 0`. -/
theorem add_monodromy_pow_mem_reachableSet {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    {k ℓ : ℕ} {τ : ℝ} {x y : E}
    (hx : x ∈ reachableSet A B U ((k : ℝ) * T + τ) τ 0)
    (hy : y ∈ reachableSet A B U ((ℓ : ℝ) * T + τ) τ 0) :
    x + ODE.l1LinearPropagator A ((k : ℝ) * T + τ) τ y =
        x + (ODE.l1LinearPropagator A (T + τ) τ ^ k) y ∧
      x + (ODE.l1LinearPropagator A (T + τ) τ ^ k) y ∈
        reachableSet A B U (((k + ℓ : ℕ) : ℝ) * T + τ) τ 0 := by
  have hpow : ODE.l1LinearPropagator A ((k : ℝ) * T + τ) τ y =
      (ODE.l1LinearPropagator A (T + τ) τ ^ k) y := by
    rw [l1LinearPropagator_nat_mul_add hA hAper τ k]
  exact ⟨by rw [hpow], hpow ▸ add_propagator_mem_reachableSet hA hB hAper hBper hx hy⟩

/-- Monotonicity of `k ↦ reachableSet A B U (k * T + t₀) t₀ 0` when `0 ∈ U`. -/
theorem monotone_reachableSet_nat_mul_add {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (h0 : (0 : F) ∈ U) (t₀ : ℝ) :
    Monotone fun k : ℕ ↦ reachableSet A B U ((k : ℝ) * T + t₀) t₀ 0 := by
  rintro ℓ k hℓk x hx
  have h0_mem : (0 : E) ∈ reachableSet A B U (((k - ℓ : ℕ) : ℝ) * T + t₀) t₀ 0 :=
    ⟨0, zero_mem_admissibleControls h0, by simp⟩
  simpa only [map_zero, add_zero, Nat.add_sub_of_le hℓk] using
    add_propagator_mem_reachableSet hA hB hAper hBper hx h0_mem

/-- Propagator identity for `reversedA μ A`: `U_{A_μ^-}(t, s) = U_A(μ - t, μ - s)`. -/
theorem l1LinearPropagator_reversedA {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume)
    (μ t s : ℝ) :
    ODE.l1LinearPropagator (reversedA μ A) t s = ODE.l1LinearPropagator A (μ - t) (μ - s) := by
  have heq : reversedA μ A = timeReverse (fun r ↦ A (μ + r)) := by
    ext1 r; simp [reversedA_apply, timeReverse_apply, sub_eq_add_neg]
  rw [heq, l1LinearPropagator_timeReverse (locallyIntegrable_shift_left hA μ),
    l1LinearPropagator_shift_left hA μ (-t) (-s), ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- Trajectory identity relating `(reversedA μ A, reversedB μ B)` to `(A, B)`. -/
theorem controlTrajectory_reversed {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume)
    (B : ℝ → F →L[ℝ] E) (μ t₀ : ℝ) (x₀ : E) (u : ℝ → F) (t : ℝ) :
    controlTrajectory (reversedA μ A) (reversedB μ B) t₀ x₀ (fun s ↦ u (μ - s)) t =
      controlTrajectory A B (μ - t₀) x₀ u (μ - t) := by
  simp only [controlTrajectory_eq_propagator_add_integral, l1LinearPropagator_reversedA hA,
    reversedB_apply, neg_apply, map_neg, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_sub_left
      (fun r ↦ ODE.l1LinearPropagator A (μ - t) r (B r (u r))) μ,
    intervalIntegral.integral_symm (μ - t₀) (μ - t), neg_neg]

/-- Equality of `controllableSet A B U t₁ t₀ x` with the reachable set of the system reversed at
`μ = t₀ + t₁`. -/
theorem controllableSet_eq_reversed_reachableSet {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) (U : Set F) (t₁ t₀ : ℝ) (x : E) :
    controllableSet A B U t₁ t₀ x =
      reachableSet (reversedA (t₀ + t₁) A) (reversedB (t₀ + t₁) B) U t₀ t₁ x := by
  ext y; simp only [mem_controllableSet_iff, mem_reachableSet_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hBu := locallyIntegrable_clm_apply hB (mem_admissibleControls_iff.mp hu).1
    refine ⟨fun s ↦ u (t₀ + t₁ - s), reflect_mem_admissibleControls hu (t₀ + t₁), ?_⟩
    rw [controlTrajectory_reversed hA B (t₀ + t₁) t₁ _ u t₀, add_sub_cancel_right,
      add_sub_cancel_left, controlTrajectory_comp hA hBu t₁ t₀ y t₁, controlTrajectory_self]
  · rintro ⟨v, hv, rfl⟩
    let u : ℝ → F := fun s ↦ v (t₀ + t₁ - s)
    have hu : u ∈ admissibleControls U := reflect_mem_admissibleControls hv (t₀ + t₁)
    have hBu := locallyIntegrable_clm_apply hB (mem_admissibleControls_iff.mp hu).1
    refine ⟨u, hu, ?_⟩
    have hv_eq : v = fun s ↦ u (t₀ + t₁ - s) := by ext1 s; simp [u]
    rw [hv_eq, controlTrajectory_reversed hA B (t₀ + t₁) t₁ x u t₀, add_sub_cancel_right,
      add_sub_cancel_left, controlTrajectory_comp hA hBu t₀ t₁ x t₀, controlTrajectory_self]

/-- Representation of `controllableSet A B U (-k * T + t₀) t₀ x` as a forward reachable set of the
system reversed at `μ = 2 * t₀`. -/
theorem controllableSet_neg_nat_mul_add_eq {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (U : Set F) (k : ℕ) (t₀ : ℝ) (x : E) :
    controllableSet A B U (-(k : ℝ) * T + t₀) t₀ x =
      reachableSet (reversedA (2 * t₀) A) (reversedB (2 * t₀) B) U ((k : ℝ) * T + t₀) t₀ x := by
  let m : ℤ := -(k : ℤ)
  have hμ : t₀ + (-(k : ℝ) * T + t₀) = 2 * t₀ + (m : ℝ) * T := by
    dsimp only [m]; rw [Int.cast_neg, Int.cast_natCast]; ring
  rw [controllableSet_eq_reversed_reachableSet hA hB U (-(k : ℝ) * T + t₀) t₀ x, hμ,
    reversedA_add_int_mul_period hAper (2 * t₀) m,
    reversedB_add_int_mul_period hBper (2 * t₀) m,
    reachableSet_eq_add_nat_mul_period (locallyIntegrable_reversedA hA (2 * t₀))
      (periodic_reversedA hAper (2 * t₀)) (periodic_reversedB hBper (2 * t₀))
      U k t₀ (-(k : ℝ) * T + t₀) x]
  congr 1 <;> ring

/-- Convexity of `controllableSet A B U t₁ t₀ x` when `U` is convex. -/
theorem convex_controllableSet {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E} {U : Set F}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) (hU : Convex ℝ U)
    (t₁ t₀ : ℝ) (x : E) : Convex ℝ (controllableSet A B U t₁ t₀ x) := by
  rw [controllableSet_eq_reversed_reachableSet hA hB]
  exact convex_reachableSet (locallyIntegrable_reversedA hA _) (memLp_reversedB hB _) hU t₀ t₁ x

/-- Monotonicity of `k ↦ controllableSet A B U (-k * T + t₀) t₀ 0` when `0 ∈ U`. -/
theorem monotone_controllableSet_neg_nat_mul_add {A : ℝ → E →L[ℝ] E} {B : ℝ → F →L[ℝ] E}
    {U : Set F} (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T)
    (h0 : (0 : F) ∈ U) (t₀ : ℝ) :
    Monotone fun k : ℕ ↦ controllableSet A B U (-(k : ℝ) * T + t₀) t₀ 0 := by
  have heq : (fun k : ℕ ↦ controllableSet A B U (-(k : ℝ) * T + t₀) t₀ 0) =
      fun k : ℕ ↦ reachableSet (reversedA (2 * t₀) A) (reversedB (2 * t₀) B) U
        ((k : ℝ) * T + t₀) t₀ 0 :=
    funext fun k ↦ controllableSet_neg_nat_mul_add_eq hA hB hAper hBper U k t₀ 0
  exact heq ▸ monotone_reachableSet_nat_mul_add (locallyIntegrable_reversedA hA (2 * t₀))
    (memLp_reversedB hB (2 * t₀)) (periodic_reversedA hAper (2 * t₀))
    (periodic_reversedB hBper (2 * t₀)) h0 t₀

end ReachableAndControllable

/-! ### 4. Unconstrained controllability and Brunovsky's criterion -/

section UnconstrainedGeneral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Controllability of `(A, B)` without control constraints using `L^∞` controls. -/
def IsUnconstrainedControllable (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) : Prop :=
  ∀ (x₁ x₂ : E) (t₀ : ℝ), ∃ t₁ > t₀, ∃ u : ℝ → F,
    MemLp u ⊤ volume ∧ controlTrajectory A B t₀ x₁ u t₁ = x₂

theorem isUnconstrainedControllable_def (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) :
    IsUnconstrainedControllable A B ↔
      ∀ (x₁ x₂ : E) (t₀ : ℝ), ∃ t₁ > t₀, ∃ u : ℝ → F,
        MemLp u ⊤ volume ∧ controlTrajectory A B t₀ x₁ u t₁ = x₂ := by rfl

private lemma exists_memLp_controlTrajectory_iff_restrict (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (x₁ x₂ : E) :
    (∃ u : ℝ → F, MemLp u ⊤ volume ∧ controlTrajectory A B t₀ x₁ u t₁ = x₂) ↔
      (∃ u : ℝ → F, MemLp u ⊤ (volume.restrict (Icc t₀ t₁)) ∧
        controlTrajectory A B t₀ x₁ u t₁ = x₂) := by
  constructor <;> rintro ⟨u, hu, htraj⟩
  · exact ⟨u, hu.restrict (Icc t₀ t₁), htraj⟩
  · refine ⟨(Icc t₀ t₁).indicator u,
      (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hu, ?_⟩
    rw [← htraj]; refine controlTrajectory_congr_ae x₁ ?_
    rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht]
    exact Filter.Eventually.of_forall fun _ hs ↦ Set.indicator_of_mem (Ioc_subset_Icc_self hs) u

/-- Equivalence of `IsUnconstrainedControllable` with controls in `L^∞([t₀, t₁], F)`. -/
theorem isUnconstrainedControllable_iff_restrict (A : ℝ → E →L[ℝ] E) (B : ℝ → F →L[ℝ] E) :
    IsUnconstrainedControllable A B ↔
      ∀ (x₁ x₂ : E) (t₀ : ℝ), ∃ t₁ > t₀, ∃ u : ℝ → F,
        MemLp u ⊤ (volume.restrict (Icc t₀ t₁)) ∧ controlTrajectory A B t₀ x₁ u t₁ = x₂ :=
  forall₃_congr fun x₁ x₂ _ ↦ exists_congr fun _ ↦
    and_congr_right fun ht ↦ exists_memLp_controlTrajectory_iff_restrict A B ht.le x₁ x₂

private lemma controlTrajectory_shift_left {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume)
    (B : ℝ → F →L[ℝ] E) (τ t₀ : ℝ) (x₀ : E) (u : ℝ → F) (t : ℝ) :
    controlTrajectory (fun r ↦ A (τ + r)) (fun r ↦ B (τ + r)) t₀ x₀ (fun r ↦ u (τ + r)) t =
      controlTrajectory A B (τ + t₀) x₀ u (τ + t) := by
  simp only [controlTrajectory_eq_propagator_add_integral, l1LinearPropagator_shift_left hA]
  exact congrArg _ (intervalIntegral.integral_comp_add_left
    (fun ξ ↦ ODE.l1LinearPropagator A (τ + t) ξ (B ξ (u ξ))) τ)

end UnconstrainedGeneral

section Brunovsky

variable {d m : ℕ}

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

/-- Row `i` of `U_A(0, t) B(t) = U_A(t, 0)⁻¹ B(t)` as a vector in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def brunovskyRow (A : ℝ → Euc d →L[ℝ] Euc d) (B : ℝ → Euc m →L[ℝ] Euc d)
    (i : Fin d) (t : ℝ) : Euc m :=
  WithLp.toLp 2 fun j : Fin m ↦
    (ODE.l1LinearPropagator A 0 t (B t (EuclideanSpace.single j 1))).ofLp i

theorem brunovskyRow_def (A : ℝ → Euc d →L[ℝ] Euc d) (B : ℝ → Euc m →L[ℝ] Euc d)
    (i : Fin d) (t : ℝ) :
    brunovskyRow A B i t = WithLp.toLp 2 fun j : Fin m ↦
      (ODE.l1LinearPropagator A 0 t (B t (EuclideanSpace.single j 1))).ofLp i := by rfl

@[simp] theorem brunovskyRow_apply (A : ℝ → Euc d →L[ℝ] Euc d) (B : ℝ → Euc m →L[ℝ] Euc d)
    (i : Fin d) (t : ℝ) (j : Fin m) :
    (brunovskyRow A B i t).ofLp j =
      (ODE.l1LinearPropagator A 0 t (B t (EuclideanSpace.single j 1))).ofLp i := by rfl

/-- Inner-product duality between `brunovskyRow` and `ODE.l1LinearPropagator A 0 t ∘L B t`. -/
@[simp] theorem inner_sum_smul_brunovskyRow (A : ℝ → Euc d →L[ℝ] Euc d) (B : ℝ → Euc m →L[ℝ] Euc d)
    (c : Euc d) (w : Euc m) (t : ℝ) :
    ⟪∑ i : Fin d, c i • brunovskyRow A B i t, w⟫_ℝ =
      ⟪c, ODE.l1LinearPropagator A 0 t (B t w)⟫_ℝ := by
  let g (j : Fin m) : Euc d := ODE.l1LinearPropagator A 0 t (B t (EuclideanSpace.single j 1))
  have hw : w = ∑ j : Fin m, w j • EuclideanSpace.single j (1 : ℝ) := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr w).symm
  have hRHS : ODE.l1LinearPropagator A 0 t (B t w) = ∑ j : Fin m, w j • g j := by
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, g]
  rw [hRHS, sum_inner, inner_sum]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Pi.star_apply,
    brunovskyRow_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by dsimp only [g]; ring

/-- Vanishing of `∑ i, c i • brunovskyRow A B i t` is equivalent to orthogonality of `c` to the
range of `ODE.l1LinearPropagator A 0 t ∘L B t`. -/
theorem sum_smul_brunovskyRow_eq_zero_iff (A : ℝ → Euc d →L[ℝ] Euc d) (B : ℝ → Euc m →L[ℝ] Euc d)
    (c : Euc d) (t : ℝ) :
    ∑ i : Fin d, c i • brunovskyRow A B i t = 0 ↔
      ∀ w : Euc m, ⟪c, ODE.l1LinearPropagator A 0 t (B t w)⟫_ℝ = 0 := by
  refine ⟨fun h w ↦ by rw [← inner_sum_smul_brunovskyRow, h, inner_zero_left], fun h ↦ ?_⟩
  rw [← inner_self_eq_zero (𝕜 := ℝ), inner_sum_smul_brunovskyRow]; exact h _

private lemma memLp_finset_sum_top {ι α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {μ : Measure α} (s : Finset ι) {f : ι → α → G} (hf : ∀ i ∈ s, MemLp (f i) ⊤ μ) :
    MemLp (fun a ↦ ∑ i ∈ s, f i a) ⊤ μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    simpa only [Finset.sum_insert hjs, Pi.add_def] using
      (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lp_coeFn_sum {ι α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    {μ : Measure α} (s : Finset ι) (f : ι → Lp G ⊤ μ) :
    ∀ᵐ a ∂μ, ((∑ i ∈ s, f i : Lp G ⊤ μ) : α → G) a = ∑ i ∈ s, (f i : α → G) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero G ⊤ μ] with a ha
    rw [Finset.sum_empty, Finset.sum_empty, ha, Pi.zero_apply]
  | insert j s hjs ih =>
    filter_upwards [Lp.coeFn_add (f j) (∑ i ∈ s, f i), ih] with a hadd hs
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs, hadd, Pi.add_apply, hs]

/-- Essential boundedness of `brunovskyRow A B i` on `[0, dT]`. -/
theorem memLp_brunovskyRow (A : ℝ → Euc d →L[ℝ] Euc d) (B : ℝ → Euc m →L[ℝ] Euc d)
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) (T : ℝ) (i : Fin d) :
    MemLp (brunovskyRow A B i) ⊤ (volume.restrict (Icc 0 ((d : ℝ) * T))) := by
  let μI := volume.restrict (Icc 0 ((d : ℝ) * T))
  have hU_cont := (ODE.continuous_l1LinearPropagator_right hA 0).continuousOn
    (s := Icc 0 ((d : ℝ) * T))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont
  have hU_lp : MemLp (fun t ↦ ODE.l1LinearPropagator A 0 t) ⊤ μI := by
    refine memLp_top_of_bound (hU_cont.aestronglyMeasurable measurableSet_Icc) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hM t ht
  let L (j : Fin m) : Euc d →L[ℝ] Euc m :=
    ContinuousLinearMap.smulRight (EuclideanSpace.proj i) (EuclideanSpace.single j (1 : ℝ))
  have hL (j : Fin m) (x : Euc d) : L j x = x i • EuclideanSpace.single j (1 : ℝ) := rfl
  have hrow_eq : brunovskyRow A B i = fun t ↦ ∑ j : Fin m,
      L j (ODE.l1LinearPropagator A 0 t (B t (EuclideanSpace.single j 1))) := by
    ext1 t; rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr (brunovskyRow A B i t)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, brunovskyRow_apply, ← hL]
  rw [hrow_eq]; refine memLp_finset_sum_top Finset.univ fun j _ ↦ ?_
  have hBj := (memLp_top_clm_apply hB (memLp_top_const (EuclideanSpace.single j 1))).restrict
    (Icc 0 ((d : ℝ) * T))
  exact (L j).comp_memLp' (memLp_top_clm_apply hU_lp hBj)

/-- Equivalence class of `brunovskyRow A B i` in `Lp` on `[0, dT]`. -/
noncomputable def brunovskyRowLp (A : ℝ → Euc d →L[ℝ] Euc d) (B : ℝ → Euc m →L[ℝ] Euc d)
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) (T : ℝ) (i : Fin d) :
    Lp (Euc m) ⊤ (volume.restrict (Icc 0 ((d : ℝ) * T))) :=
  (memLp_brunovskyRow A B hA hB T i).toLp (brunovskyRow A B i)

theorem brunovskyRowLp_def (A : ℝ → Euc d →L[ℝ] Euc d) (B : ℝ → Euc m →L[ℝ] Euc d)
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) (T : ℝ) (i : Fin d) :
    brunovskyRowLp A B hA hB T i =
      (memLp_brunovskyRow A B hA hB T i).toLp (brunovskyRow A B i) := by rfl

private lemma coeFn_sum_smul_brunovskyRowLp (A : ℝ → Euc d →L[ℝ] Euc d) (B : ℝ → Euc m →L[ℝ] Euc d)
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) (T : ℝ) (c : Euc d) :
    ∀ᵐ t ∂volume.restrict (Icc 0 ((d : ℝ) * T)),
      ((∑ i : Fin d, c i • brunovskyRowLp A B hA hB T i :
          Lp _ ⊤ (volume.restrict (Icc 0 ((d : ℝ) * T)))) : ℝ → _) t =
        ∑ i : Fin d, c i • brunovskyRow A B i t := by
  let μI := volume.restrict (Icc 0 ((d : ℝ) * T))
  have hall : ∀ᵐ t ∂μI, ∀ i : Fin d,
      ((c i • brunovskyRowLp A B hA hB T i : Lp _ ⊤ μI) : ℝ → _) t =
        c i • brunovskyRow A B i t := by
    rw [ae_all_iff]; intro i
    filter_upwards [Lp.coeFn_smul (c i) (brunovskyRowLp A B hA hB T i),
      (memLp_brunovskyRow A B hA hB T i).coeFn_toLp] with t hs ht
    rw [hs, Pi.smul_apply, brunovskyRowLp_def, ht]
  filter_upwards [lp_coeFn_sum Finset.univ fun i : Fin d ↦ c i • brunovskyRowLp A B hA hB T i,
    hall] with t hst hit using hst.trans (Finset.sum_congr rfl fun i _ ↦ hit i)

/-- Pointwise almost-everywhere characterization of `LinearIndependent ℝ (brunovskyRowLp ...)`. -/
theorem linearIndependent_brunovskyRowLp_iff (A : ℝ → Euc d →L[ℝ] Euc d)
    (B : ℝ → Euc m →L[ℝ] Euc d) (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) (T : ℝ) :
    LinearIndependent ℝ (brunovskyRowLp A B hA hB T) ↔
      ∀ c : Euc d, (∀ᵐ t ∂volume.restrict (Icc 0 ((d : ℝ) * T)),
        ∑ i : Fin d, c i • brunovskyRow A B i t = 0) → c = 0 := by
  let μI := volume.restrict (Icc 0 ((d : ℝ) * T))
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli c hc
    have hzero : ∑ i : Fin d, c i • brunovskyRowLp A B hA hB T i = 0 := by
      rw [Lp.ext_iff]
      filter_upwards [coeFn_sum_smul_brunovskyRowLp A B hA hB T c, hc,
        Lp.coeFn_zero (Euc m) ⊤ μI] with t h1 h2 h3 using by rw [h1, h2, h3, Pi.zero_apply]
    exact PiLp.ext fun i ↦ hli c.ofLp hzero i
  · intro hc g hg
    let c : Euc d := WithLp.toLp 2 g
    have hae : ∀ᵐ t ∂μI, ∑ i : Fin d, c i • brunovskyRow A B i t = 0 := by
      filter_upwards [coeFn_sum_smul_brunovskyRowLp A B hA hB T c, Lp.coeFn_zero (Euc m) ⊤ μI]
        with t h1 h0
      have hg' : ∑ i : Fin d, c i • brunovskyRowLp A B hA hB T i = 0 := hg
      rw [← h1, hg', h0, Pi.zero_apply]
    exact fun i ↦ congrArg (fun x : Euc d ↦ x i) (hc c hae)

private lemma cayley_hamilton_pow_mem_span (L : Euc d →ₗ[ℝ] Euc d) (k : ℕ) :
    L ^ k ∈ Submodule.span ℝ (Set.range fun r : Fin d ↦ L ^ (r : ℕ)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < d
    · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    · push Not at hk
      let p := L.charpoly
      have hdeg : p.natDegree = d :=
        (LinearMap.charpoly_natDegree L).trans finrank_euclideanSpace_fin
      have hmon : p.coeff d = 1 := hdeg ▸ (LinearMap.charpoly_monic L).leadingCoeff
      have hp_eq : p = (∑ r ∈ Finset.range d, Polynomial.monomial r (p.coeff r)) +
          Polynomial.X ^ d := by
        have h1 := p.as_sum_range' (d + 1) (by omega)
        rwa [Finset.sum_range_succ, hmon, Polynomial.monomial_one_right_eq_X_pow] at h1
      have haev : Polynomial.aeval L p = 0 := LinearMap.aeval_self_charpoly L
      rw [hp_eq, map_add, map_pow, Polynomial.aeval_X, map_sum] at haev
      have hLd : L ^ d = -∑ r ∈ Finset.range d, p.coeff r • L ^ r := by
        simpa only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul] using eq_neg_of_add_eq_zero_right haev
      rw [show L ^ k = L ^ (k - d) * L ^ d by rw [← pow_add, Nat.sub_add_cancel hk],
        hLd, mul_neg, Finset.mul_sum]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r hr ↦ ?_)
      rw [Finset.mem_range] at hr; rw [mul_smul_comm, ← pow_add]
      exact Submodule.smul_mem _ _ (ih ((k - d) + r) (by omega))

private lemma l1LinearPropagator_zero_nat_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E} (hA : LocallyIntegrable A volume)
    {T : ℝ} (hAper : Function.Periodic A T) (k : ℕ) :
    ODE.l1LinearPropagator A 0 ((k : ℝ) * T) = ODE.l1LinearPropagator A 0 T ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, pow_succ, ContinuousLinearMap.mul_def, ← ih,
      ← ODE.l1LinearPropagator_comp_of_locallyIntegrable hA 0 ((n : ℝ) * T) ((n : ℝ) * T + T)]
    exact congrArg _ (by simpa only [zero_add, add_comm T ((n : ℝ) * T), Int.cast_natCast] using
      ODE.l1LinearPropagator_add_int_mul hA hAper (n : ℤ) 0 T)

private lemma isUnconstrainedControllable_imp_linearIndependent
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hT : 0 < T)
    (hctrl : IsUnconstrainedControllable A B) :
    LinearIndependent ℝ (brunovskyRowLp A B hA hB T) := by
  rw [linearIndependent_brunovskyRowLp_iff]; intro c hc
  rcases Nat.eq_zero_or_pos d with rfl | _hd
  · exact Subsingleton.elim c 0
  let M : Euc d →L[ℝ] Euc d := ODE.l1LinearPropagator A 0 T
  have hshift_op (k : ℕ) (t : ℝ) (w : Euc m) :
      ODE.l1LinearPropagator A 0 (t + (k : ℝ) * T) (B (t + (k : ℝ) * T) w) =
        (M ^ k) (ODE.l1LinearPropagator A 0 t (B t w)) := by
    have hp := ODE.l1LinearPropagator_add_int_mul hA hAper (k : ℤ) 0 t
    simp only [zero_add, Int.cast_natCast] at hp
    rw [hBper.nat_mul k t,
      ← ODE.l1LinearPropagator_comp_of_locallyIntegrable hA 0 ((k : ℝ) * T) (t + (k : ℝ) * T),
      ContinuousLinearMap.comp_apply, hp, l1LinearPropagator_zero_nat_mul hA hAper k]
  have h_base (r : Fin d) : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ w : Euc m,
      ⟪c, (M ^ (r : ℕ)) (ODE.l1LinearPropagator A 0 t (B t w))⟫_ℝ = 0 := by
    have hsub : (· + (r : ℝ) * T) '' Icc 0 T ⊆ Icc 0 ((d : ℝ) * T) := by
      rintro _ ⟨t, ⟨ht0, htT⟩, rfl⟩
      have hrd : (r : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt r.2
      exact ⟨by positivity, by nlinarith⟩
    have hc' := (ae_restrict_iff' measurableSet_Icc).mp hc
    have hmp := measurePreserving_add_right volume ((r : ℝ) * T)
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hmp.quasiMeasurePreserving.ae hc'] with t ht ht_mem w
    rw [← hshift_op r t w]
    exact (sum_smul_brunovskyRow_eq_zero_iff A B c _).mp (ht (hsub ⟨t, ht_mem, rfl⟩)) w
  have hLM (n : ℕ) (x : Euc d) : (M.toLinearMap ^ n) x = (M ^ n) x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl
  have h_all_k (k : ℕ) : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ w : Euc m,
      ⟪c, (M ^ k) (ODE.l1LinearPropagator A 0 t (B t w))⟫_ℝ = 0 := by
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (cayley_hamilton_pow_mem_span M.toLinearMap k)
    filter_upwards [ae_all_iff.mpr h_base] with t htr w
    have happ := LinearMap.congr_fun hα (ODE.l1LinearPropagator A 0 t (B t w))
    rw [LinearMap.sum_apply, hLM] at happ; rw [← happ, inner_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [LinearMap.smul_apply, hLM, inner_smul_right, htr r w, mul_zero]
  have h_pos : ∀ᵐ s ∂volume, 0 ≤ s →
      ∀ w : Euc m, ⟪c, ODE.l1LinearPropagator A 0 s (B s w)⟫_ℝ = 0 := by
    have h_seg (k : ℕ) : ∀ᵐ s ∂volume, s ∈ Icc ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T) →
        ∀ w : Euc m, ⟪c, ODE.l1LinearPropagator A 0 s (B s w)⟫_ℝ = 0 := by
      have hk' := (ae_restrict_iff' measurableSet_Icc).mp (h_all_k k)
      have hmp := measurePreserving_add_right volume (-(k : ℝ) * T)
      filter_upwards [hmp.quasiMeasurePreserving.ae hk'] with s hs hs_mem w
      have ht_mem : s + -(k : ℝ) * T ∈ Icc 0 T := by
        constructor <;> push_cast at hs_mem <;> linarith [hs_mem.1, hs_mem.2]
      have h0 := hs ht_mem w; rw [← hshift_op k (s + -(k : ℝ) * T) w] at h0
      simpa only [neg_mul, neg_add_cancel_right] using h0
    filter_upwards [ae_all_iff.mpr h_seg] with s hs hs0 w
    refine hs (Nat.floor (s / T)) ⟨(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg hs0 hT.le)), ?_⟩ w
    rw [Nat.cast_add, Nat.cast_one]; exact (div_le_iff₀ hT).mp (Nat.lt_floor_add_one (s / T)).le
  obtain ⟨t₁, ht₁, u, hu, htraj⟩ := hctrl c 0 0
  have hBu := locallyIntegrable_clm_apply hB hu
  rw [controlTrajectory_eq_comp_add_integral hA hBu 0 c 0 t₁, ODE.l1LinearPropagator_self,
    one_apply_eq_self] at htraj
  have hzero : c + ∫ s in (0 : ℝ)..t₁, ODE.l1LinearPropagator A 0 s (B s (u s)) = 0 := by
    simpa only [map_zero, ← ContinuousLinearMap.comp_apply,
      ODE.l1LinearPropagator_inv hA 0 t₁, one_apply_eq_self] using
      congrArg (ODE.l1LinearPropagator A 0 t₁) htraj
  have h_int_zero : (∫ s in (0 : ℝ)..t₁, ⟪c, ODE.l1LinearPropagator A 0 s (B s (u s))⟫_ℝ) = 0 := by
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [h_pos] with s hs hs_mem
    rw [uIoc_of_le ht₁.le] at hs_mem; exact hs hs_mem.1.le (u s)
  have h_inner := congrArg (innerSL ℝ c) hzero
  rw [map_add, map_zero, ← (innerSL ℝ c).intervalIntegral_comp_comm
    (ODE.intervalIntegrable_l1LinearPropagator_apply hA hBu 0 0 t₁)] at h_inner
  simp only [innerSL_apply_apply] at h_inner
  rw [h_int_zero, add_zero] at h_inner
  exact inner_self_eq_zero.mp h_inner

private lemma linearIndependent_imp_surj_zero
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ} (hT : 0 < T)
    (hli : LinearIndependent ℝ (brunovskyRowLp A B hA hB T)) (x₁ x₂ : Euc d) :
    ∃ u : ℝ → Euc m, MemLp u ⊤ volume ∧ controlTrajectory A B 0 x₁ u ((d : ℝ) * T) = x₂ := by
  let I : Set ℝ := Icc 0 ((d : ℝ) * T)
  let μI : Measure ℝ := volume.restrict I
  have hdT : 0 ≤ (d : ℝ) * T := mul_nonneg (Nat.cast_nonneg d) hT.le
  let uOf (z : Euc d) : ℝ → Euc m := fun s ↦ ∑ i : Fin d, z i • brunovskyRow A B i s
  have huOf_lp (z : Euc d) : MemLp (I.indicator (uOf z)) ⊤ volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
      (memLp_finset_sum_top Finset.univ fun i _ ↦
        (memLp_brunovskyRow A B hA hB T i).const_smul (z i))
  have hInt (z : Euc d) : IntervalIntegrable
      (fun s ↦ ODE.l1LinearPropagator A 0 s (B s (uOf z s))) volume 0 ((d : ℝ) * T) := by
    refine (ODE.intervalIntegrable_l1LinearPropagator_apply hA
      (locallyIntegrable_clm_apply hB (huOf_lp z)) 0 0 ((d : ℝ) * T)).congr_ae ?_
    change ∀ᵐ s ∂volume.restrict (uIoc 0 ((d : ℝ) * T)), _ = _
    rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hdT]
    exact Filter.Eventually.of_forall fun s hs ↦
      congrArg (fun w ↦ ODE.l1LinearPropagator A 0 s (B s w))
        (Set.indicator_of_mem (Ioc_subset_Icc_self hs) _)
  let W : Euc d →ₗ[ℝ] Euc d :=
    { toFun := fun z ↦ ∫ s in (0 : ℝ)..((d : ℝ) * T),
        ODE.l1LinearPropagator A 0 s (B s (uOf z s))
      map_add' := fun z₁ z₂ ↦ by
        simp only [uOf, PiLp.add_apply, add_smul, Finset.sum_add_distrib, map_add]
        exact intervalIntegral.integral_add (hInt z₁) (hInt z₂)
      map_smul' := fun r z ↦ by
        simp only [uOf, PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
          RingHom.id_apply, intervalIntegral.integral_smul] }
  have hinj : Function.Injective W := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    have hcomm : ⟪c, W c⟫_ℝ = ∫ s in I, ‖uOf c s‖ ^ 2 := by
      have h1 : ⟪c, W c⟫_ℝ = ∫ s in (0 : ℝ)..((d : ℝ) * T),
          ⟪c, ODE.l1LinearPropagator A 0 s (B s (uOf c s))⟫_ℝ := by
        dsimp only [W, LinearMap.coe_mk, AddHom.coe_mk]
        simpa only [innerSL_apply_apply] using
          ((innerSL ℝ c).intervalIntegral_comp_comm (hInt c)).symm
      rw [h1, intervalIntegral.integral_of_le hdT,
        Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume))]
      congr 1; ext1 s; rw [← inner_sum_smul_brunovskyRow, real_inner_self_eq_norm_sq]
    have hzero_int : ∫ s in I, ‖uOf c s‖ ^ 2 = 0 := by rw [← hcomm, hc, inner_zero_right]
    have hmem2 : MemLp (uOf c) 2 μI := ((memLp_indicator_iff_restrict
      measurableSet_Icc.nullMeasurableSet).mp (huOf_lp c)).mono_exponent (by simp)
    have hint_sq : Integrable (fun s ↦ ‖uOf c s‖ ^ 2) μI := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        hmem2.integrable_norm_rpow (by norm_num) (by simp)
    have hae_sq := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq).mp hzero_int
    refine (linearIndependent_brunovskyRowLp_iff A B hA hB T).mp hli c ?_
    filter_upwards [hae_sq] with s hsq using norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.mp hinj
    (ODE.l1LinearPropagator A 0 ((d : ℝ) * T) x₂ - x₁)
  refine ⟨I.indicator (uOf z), huOf_lp z, ?_⟩
  have hu_eq : (∫ s in (0 : ℝ)..((d : ℝ) * T),
      ODE.l1LinearPropagator A 0 s (B s (I.indicator (uOf z) s))) = W z := by
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hdT]
    exact Filter.Eventually.of_forall fun s hs ↦
      congrArg (fun w ↦ ODE.l1LinearPropagator A 0 s (B s w))
        (Set.indicator_of_mem (Ioc_subset_Icc_self hs) _)
  rw [controlTrajectory_eq_comp_add_integral hA (locallyIntegrable_clm_apply hB (huOf_lp z))
      0 x₁ 0 _, ODE.l1LinearPropagator_self, one_apply_eq_self, hu_eq, hz, add_sub_cancel,
    ← ContinuousLinearMap.comp_apply, ODE.l1LinearPropagator_inv hA ((d : ℝ) * T) 0,
    one_apply_eq_self]

private lemma surj_zero_imp_isUnconstrainedControllable
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hT : 0 < T)
    (hsurj : ∀ x₁ x₂ : Euc d, ∃ u : ℝ → Euc m,
      MemLp u ⊤ volume ∧ controlTrajectory A B 0 x₁ u ((d : ℝ) * T) = x₂) :
    IsUnconstrainedControllable A B := by
  intro x₁ x₂ t₀
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨t₀ + T, by linarith, 0, memLp_top_const 0, Subsingleton.elim _ _⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (t₀ / T)
  have hr_gt : t₀ < (k : ℝ) * T := (div_lt_iff₀ hT).mp hk
  let r : ℝ := (k : ℝ) * T
  let t₁ : ℝ := (d : ℝ) * T + r
  let z : Euc d := ODE.l1LinearPropagator A r t₀ x₁
  have hdT_pos : 0 < (d : ℝ) * T := mul_pos (Nat.cast_pos.mpr hd) hT
  obtain ⟨u₀, hu₀, htraj₀⟩ := hsurj z x₂
  let u : ℝ → Euc m := (Iic r).piecewise 0 (fun s ↦ u₀ (s + -r))
  have hu : MemLp u ⊤ volume := memLp_top_piecewise measurableSet_Iic (memLp_top_const 0)
    (hu₀.comp_measurePreserving (measurePreserving_add_right volume (-r)))
  refine ⟨t₁, by dsimp only [t₁]; linarith, u, hu, ?_⟩
  rw [← controlTrajectory_comp hA (locallyIntegrable_clm_apply hB hu) t₀ r x₁ t₁]
  have h1 : controlTrajectory A B t₀ x₁ u r = z := by
    dsimp only [z]; rw [← controlTrajectory_zero_control A B t₀ x₁ r]
    refine controlTrajectory_congr_ae x₁ ?_
    rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hr_gt.le]
    exact Filter.Eventually.of_forall fun _ hs ↦ Set.piecewise_eq_of_mem _ _ _ hs.2
  have h2 : controlTrajectory A B r z u t₁ =
      controlTrajectory A B r z (fun s ↦ u₀ (s + -r)) t₁ := by
    refine controlTrajectory_congr_ae z ?_
    rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by dsimp only [t₁]; linarith)]
    exact Filter.Eventually.of_forall fun _ hs ↦
      Set.piecewise_eq_of_notMem _ _ _ (not_le.mpr hs.1)
  have h3 : controlTrajectory A B r z (fun s ↦ u₀ (s + -r)) t₁ =
      controlTrajectory A B 0 z (fun s ↦ u₀ (s + (k : ℝ) * T + -r)) ((d : ℝ) * T) := by
    simpa only [zero_add] using
      controlTrajectory_add_nat_mul_period hA hAper hBper k 0 z (fun s ↦ u₀ (s + -r)) ((d : ℝ) * T)
  have hu_eq : (fun s ↦ u₀ (s + (k : ℝ) * T + -r)) = u₀ := by ext1 s; dsimp only [r]; congr 1; ring
  rw [h1, h2, h3, hu_eq, htraj₀]

private lemma isUnconstrainedControllable_imp_forall_phase
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hT : 0 < T)
    (hctrl : IsUnconstrainedControllable A B) (x₁ x₂ : Euc d) (τ : ℝ) :
    ∃ u : ℝ → Euc m, MemLp u ⊤ volume ∧ controlTrajectory A B τ x₁ u ((d : ℝ) * T + τ) = x₂ := by
  let Aτ := fun r ↦ A (τ + r); let Bτ := fun r ↦ B (τ + r)
  have hmp := measurePreserving_add_left volume τ
  have hAτ : LocallyIntegrable Aτ volume := locallyIntegrable_shift_left hA τ
  have hBτ : MemLp Bτ ⊤ volume := hB.comp_measurePreserving hmp
  have hAperτ : Function.Periodic Aτ T := fun r ↦ by simp [Aτ, ← add_assoc, hAper (τ + r)]
  have hBperτ : Function.Periodic Bτ T := fun r ↦ by simp [Bτ, ← add_assoc, hBper (τ + r)]
  have hctrlτ : IsUnconstrainedControllable Aτ Bτ := fun y₁ y₂ s₀ ↦ by
    obtain ⟨s₁, hs₁, u, hu, htraj⟩ := hctrl y₁ y₂ (τ + s₀)
    refine ⟨s₁ - τ, by linarith, fun r ↦ u (τ + r), hu.comp_measurePreserving hmp, ?_⟩
    dsimp only [Aτ, Bτ]
    rw [controlTrajectory_shift_left hA B τ s₀ y₁ u (s₁ - τ), add_sub_cancel, htraj]
  obtain ⟨v, hv, hv_traj⟩ := linearIndependent_imp_surj_zero hAτ hBτ hT
    (isUnconstrainedControllable_imp_linearIndependent hAτ hBτ hAperτ hBperτ hT hctrlτ) x₁ x₂
  let u : ℝ → Euc m := fun s ↦ v (-τ + s)
  refine ⟨u, hv.comp_measurePreserving (measurePreserving_add_left volume (-τ)), ?_⟩
  have hv_eq : v = fun r ↦ u (τ + r) := by ext1 r; simp [u]
  dsimp only [Aτ, Bτ] at hv_traj
  rwa [hv_eq, controlTrajectory_shift_left hA B τ 0 x₁ u ((d : ℝ) * T), add_zero,
    add_comm τ ((d : ℝ) * T)] at hv_traj

/-- Equivalence of `IsUnconstrainedControllable` with steering across `d` periods `[τ, dT + τ]` for
every phase `τ ∈ [0, T]`. -/
theorem isUnconstrainedControllable_iff_forall_Icc
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hT : 0 < T) :
    IsUnconstrainedControllable A B ↔
      ∀ (x₁ x₂ : Euc d) (τ : ℝ), τ ∈ Icc 0 T → ∃ u : ℝ → Euc m,
        MemLp u ⊤ volume ∧ controlTrajectory A B τ x₁ u ((d : ℝ) * T + τ) = x₂ :=
  ⟨fun h x₁ x₂ τ _ ↦ isUnconstrainedControllable_imp_forall_phase hA hB hAper hBper hT h x₁ x₂ τ,
   fun h ↦ surj_zero_imp_isUnconstrainedControllable hA hB hAper hBper hT fun x₁ x₂ ↦ by
     simpa only [add_zero] using h x₁ x₂ 0 ⟨le_rfl, hT.le⟩⟩

/-- Equivalence between global `L^∞(ℝ)` and restricted `L^∞([τ, dT + τ])` controls on `[τ, dT + τ]`.
-/
theorem forall_Icc_controlTrajectory_iff_restrict
    (A : ℝ → Euc d →L[ℝ] Euc d) (B : ℝ → Euc m →L[ℝ] Euc d) {T : ℝ} (hT : 0 < T) :
    (∀ (x₁ x₂ : Euc d) (τ : ℝ), τ ∈ Icc 0 T → ∃ u : ℝ → Euc m,
      MemLp u ⊤ volume ∧ controlTrajectory A B τ x₁ u ((d : ℝ) * T + τ) = x₂) ↔
    (∀ (x₁ x₂ : Euc d) (τ : ℝ), τ ∈ Icc 0 T → ∃ u : ℝ → Euc m,
      MemLp u ⊤ (volume.restrict (Icc τ ((d : ℝ) * T + τ))) ∧
        controlTrajectory A B τ x₁ u ((d : ℝ) * T + τ) = x₂) :=
  forall₃_congr fun x₁ x₂ _ ↦ imp_congr_right fun _ ↦
    exists_memLp_controlTrajectory_iff_restrict A B
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg d) hT.le)) x₁ x₂

/-- Equivalence of `IsUnconstrainedControllable` with restricted `L^∞([τ, dT + τ])` steering on
`[τ, dT + τ]` for every `τ ∈ [0, T]`. -/
theorem isUnconstrainedControllable_iff_forall_Icc_restrict
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hT : 0 < T) :
    IsUnconstrainedControllable A B ↔
      ∀ (x₁ x₂ : Euc d) (τ : ℝ), τ ∈ Icc 0 T → ∃ u : ℝ → Euc m,
        MemLp u ⊤ (volume.restrict (Icc τ ((d : ℝ) * T + τ))) ∧
          controlTrajectory A B τ x₁ u ((d : ℝ) * T + τ) = x₂ :=
  (isUnconstrainedControllable_iff_forall_Icc hA hB hAper hBper hT).trans
    (forall_Icc_controlTrajectory_iff_restrict A B hT)

/-- Equivalence of `IsUnconstrainedControllable` with linear independence of `brunovskyRowLp`. -/
theorem isUnconstrainedControllable_iff_linearIndependent_brunovskyRowLp
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hT : 0 < T) :
    IsUnconstrainedControllable A B ↔ LinearIndependent ℝ (brunovskyRowLp A B hA hB T) :=
  ⟨isUnconstrainedControllable_imp_linearIndependent hA hB hAper hBper hT, fun hli ↦
    surj_zero_imp_isUnconstrainedControllable hA hB hAper hBper hT
      (linearIndependent_imp_surj_zero hA hB hT hli)⟩

/-- Equivalence of `[τ, dT + τ]` controllability over `τ ∈ [0, T]` with linear independence of
`brunovskyRowLp`. -/
theorem forall_Icc_iff_linearIndependent_brunovskyRowLp
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hT : 0 < T) :
    (∀ (x₁ x₂ : Euc d) (τ : ℝ), τ ∈ Icc 0 T → ∃ u : ℝ → Euc m,
      MemLp u ⊤ volume ∧ controlTrajectory A B τ x₁ u ((d : ℝ) * T + τ) = x₂) ↔
      LinearIndependent ℝ (brunovskyRowLp A B hA hB T) :=
  (isUnconstrainedControllable_iff_forall_Icc hA hB hAper hBper hT).symm.trans
    (isUnconstrainedControllable_iff_linearIndependent_brunovskyRowLp hA hB hAper hBper hT)

/-- Brunovsky's three-way equivalence characterizing controllability of unconstrained `T`-periodic
linear control systems on `EuclideanSpace ℝ (Fin d)`. -/
theorem brunovsky_controllability_tfae
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hT : 0 < T) :
    List.TFAE
      [IsUnconstrainedControllable A B,
       ∀ (x₁ x₂ : Euc d) (τ : ℝ), τ ∈ Icc 0 T →
         ∃ u : ℝ → Euc m, MemLp u ⊤ volume ∧ controlTrajectory A B τ x₁ u ((d : ℝ) * T + τ) = x₂,
       LinearIndependent ℝ (brunovskyRowLp A B hA hB T)] := by
  tfae_have 1 ↔ 2 := isUnconstrainedControllable_iff_forall_Icc hA hB hAper hBper hT
  tfae_have 1 ↔ 3 := isUnconstrainedControllable_iff_linearIndependent_brunovskyRowLp
    hA hB hAper hBper hT
  tfae_finish

private lemma isUnconstrainedControllable_reversed_of
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hT : 0 < T)
    (hctrl : IsUnconstrainedControllable A B) (μ : ℝ) :
    IsUnconstrainedControllable (reversedA μ A) (reversedB μ B) := by
  intro x₁ x₂ t₀
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨t₀ + T, by linarith, 0, memLp_top_const 0, Subsingleton.elim _ _⟩
  let t₁ : ℝ := t₀ + (d : ℝ) * T
  have ht₁ : t₀ < t₁ := by dsimp only [t₁]; linarith [mul_pos (Nat.cast_pos.mpr hd) hT]
  obtain ⟨u, hu, htraj⟩ := isUnconstrainedControllable_imp_forall_phase hA hB hAper hBper hT
    hctrl x₂ x₁ (μ - t₁)
  have htraj' : controlTrajectory A B (μ - t₁) x₂ u (μ - t₀) = x₁ := by
    rwa [show (d : ℝ) * T + (μ - t₁) = μ - t₀ by dsimp only [t₁]; ring] at htraj
  refine ⟨t₁, ht₁, fun s ↦ u (μ - s), memLp_top_comp_sub_left hu μ, ?_⟩
  rw [controlTrajectory_reversed hA B μ t₀ x₁ u t₁, ← htraj',
    controlTrajectory_comp hA (locallyIntegrable_clm_apply hB hu) (μ - t₁) (μ - t₀) x₂ (μ - t₁),
    controlTrajectory_self]

/-- Unconstrained controllability of `T`-periodic linear systems is invariant under time reversal
at any center `μ ∈ ℝ`. -/
theorem isUnconstrainedControllable_reversed_iff
    {A : ℝ → Euc d →L[ℝ] Euc d} {B : ℝ → Euc m →L[ℝ] Euc d}
    (hA : LocallyIntegrable A volume) (hB : MemLp B ⊤ volume) {T : ℝ}
    (hAper : Function.Periodic A T) (hBper : Function.Periodic B T) (hT : 0 < T) (μ : ℝ) :
    IsUnconstrainedControllable (reversedA μ A) (reversedB μ B) ↔
      IsUnconstrainedControllable A B :=
  ⟨fun h ↦ by
    simpa only [reversedA_reversedA, reversedB_reversedB] using
      isUnconstrainedControllable_reversed_of (locallyIntegrable_reversedA hA μ)
        (memLp_reversedB hB μ) (periodic_reversedA hAper μ) (periodic_reversedB hBper μ) hT h μ,
   fun h ↦ isUnconstrainedControllable_reversed_of hA hB hAper hBper hT h μ⟩

end Brunovsky

end Papers.arxiv_2212_05308
