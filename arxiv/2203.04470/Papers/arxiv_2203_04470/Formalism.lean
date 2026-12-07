/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupam Das, Zdzislaw E. Musielak, "General
   Null Lagrangians and Their Novel Role in Classical Dynamics", arXiv:2203.04470 (v2),
   https://arxiv.org/abs/2203.04470, DOI: https://doi.org/10.1088/1402-4896/aca2fe. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.EulerLagrange
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2203_04470.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variational Bridges and Gauge Characterization of Null Lagrangians

This module formalizes the variational action principles, gauge-potential characterization on open
convex rectangles, and standard/non-standard examples of Section 2 of
`Paper_rd_zm_v20.tex`:

1. **Variational and stationary-action bridges**:
   equivalence between `TauCeti.IsActionStationary` and vanishing of `eulerLagrangeOp` on
   `uIoo a b` (`isActionStationary_iff_eulerLagrangeOp`), exact endpoint-difference formulas for
   `TauCeti.intervalAction` and `TauCeti.lagrangianAction` of a `C¹` gauge Lagrangian, endpoint
   invariance, stationarity of gauge Lagrangians, and vanishing of `eulerLagrangeOp` on `C²` gauge
   Lagrangians.
2. **Rectangular Poincaré characterization of null Lagrangians**:
   via quadratic test trajectories, every `C²` null Lagrangian on a rectangular domain
   `{z | z.1 ∈ J ∧ z.2.1 ∈ I}` satisfies `∂_v^2 L = 0`
   (`deriv_lagMom_eq_zero_of_isNullLagrangianOn`), decomposes as `B(x, t) v + Q(x, t)` with
   `partialSnd B = partialFst Q` (`exists_affine_decomposition_of_isNullLagrangianOn`), and
   therefore admits a `C²` gauge potential `Φ` on convex `I ×ˢ J`
   (`exists_gauge_potential_of_isNullLagrangianOn`).
3. **Standard and nonstandard examples**:
   constant-acceleration reciprocal Lagrangian (`testNonstandardLagrangian`), quadratic
   time-dependent gauge (`quadTimeGauge`), and logarithmic-affine nonstandard null Lagrangian
   (`logAffineGauge`, `nsTest1Lagrangian`), with explicit trajectory witnesses.

## Main declarations

* `isActionStationary_iff_eulerLagrangeOp`: equivalence between `TauCeti.IsActionStationary` and
  vanishing of `eulerLagrangeOp` on `uIoo a b`.
* `intervalAction_gaugeLagrangian_eq_sub`, `lagrangianAction_gaugeLagrangian_eq_sub`,
  `intervalAction_gaugeLagrangian_eq_of_endpoints`,
  `intervalAction_gaugeLagrangian_add_eq_of_endpoints`, `isActionStationary_gaugeLagrangian`,
  `eulerLagrangeOp_gaugeLagrangian_eq_zero`, `isNullLagrangianOn_gaugeLagrangian`,
  `isNullLagrangian_gaugeLagrangian`, `isNullLagrangianOn_affineVelLagrangian_iff`,
  `isNullLagrangianOn_genNullLagrangian_iff`: action and Euler–Lagrange characterizations of
  gauge and velocity-affine null Lagrangians.
* `deriv_lagMom_eq_zero_of_isNullLagrangianOn`,
  `exists_affine_decomposition_of_isNullLagrangianOn`,
  `exists_gauge_potential_of_isNullLagrangianOn`, `exists_gauge_potential_of_isNullLagrangian`:
  rectangular and global Poincaré converse characterizing `C²` null Lagrangians as total time
  derivatives of gauge potentials.
* `testNonstandardLagrangian`, `eulerLagrangeOp_testNonstandard`,
  `eulerLagrangeOp_testNonstandard_constAccel_witness`, `quadTimeGauge`,
  `gaugeLagrangian_quadTimeGauge`, `isNullLagrangian_quadTimeGauge`, `logAffineGauge`,
  `nsTest1Lagrangian`, `gaugeLagrangian_logAffineGauge`, `isNullLagrangianOn_nsTest1Lagrangian`,
  `nsTest1Lagrangian_sin_witness`: standard and nonstandard Lagrangian examples and witnesses.

## Source correspondence

Read against `Paper_rd_zm_v20.tex` (`arXiv:2203.04470v2`,
, lines 156–287):

*  (lines 202–214): `testNonstandardLagrangian`,
  `eulerLagrangeOp_testNonstandard`, `eulerLagrangeOp_testNonstandard_constAccel_witness`.
*  (lines 224–238): `isActionStationary_iff_eulerLagrangeOp`,
  `intervalAction_gaugeLagrangian_eq_sub`, `lagrangianAction_gaugeLagrangian_eq_sub`,
  `intervalAction_gaugeLagrangian_eq_of_endpoints`,
  `intervalAction_gaugeLagrangian_add_eq_of_endpoints`, `isActionStationary_gaugeLagrangian`.
*  (lines 246–256): `eulerLagrangeOp_gaugeLagrangian_eq_zero`,
  `isNullLagrangianOn_gaugeLagrangian`, `deriv_lagMom_eq_zero_of_isNullLagrangianOn`,
  `exists_affine_decomposition_of_isNullLagrangianOn`,
  `exists_gauge_potential_of_isNullLagrangianOn`, `exists_gauge_potential_of_isNullLagrangian`.
*  (lines 260–268): `isNullLagrangianOn_affineVelLagrangian_iff`,
  `isNullLagrangianOn_genNullLagrangian_iff`, `quadTimeGauge`,
  `gaugeLagrangian_quadTimeGauge`, `isNullLagrangian_quadTimeGauge`.
*  (lines 273–278): `logAffineGauge`, `nsTest1Lagrangian`,
  `gaugeLagrangian_logAffineGauge`, `isNullLagrangianOn_nsTest1Lagrangian`,
  `nsTest1Lagrangian_sin_witness`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2203_04470

/-! ### 1. Variational Action Bridges and Gauge Null Lagrangians -/

section VariationalAndGauge

/-- **Hamilton's principle in 1D Lagrangian coordinates**: for `2 ≤ n ≤ ∞`, a `C^n` curve `q`
along which `L` is `C²` is a stationary point of `TauCeti.lagrangianAction` among fixed-endpoint
`C^n` variations between `a` and `b` if and only if `eulerLagrangeOp L q t = 0` for every
`t ∈ uIoo a b`. -/
theorem isActionStationary_iff_eulerLagrangeOp {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞)
    {L : ℝ × ℝ × ℝ → ℝ} {q : ℝ → ℝ} {a b : ℝ}
    (hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ n q t)
    (hL : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 L (t, q t, deriv q t)) :
    TauCeti.IsActionStationary n (fun t pv ↦ L (t, pv.1, pv.2)) q a b ↔
      ∀ t ∈ uIoo a b, eulerLagrangeOp L q t = 0 := by
  let Lc : ℝ → ℝ × ℝ → ℝ := fun t pv ↦ L (t, pv.1, pv.2)
  have hLc_eq : Function.uncurry Lc = L := by
    ext ⟨t, x, v⟩
    rfl
  have hLc : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (Function.uncurry Lc) (t, (q t, deriv q t)) := by
    simpa [hLc_eq] using hL
  rw [TauCeti.isActionStationary_iff_eulerLagrange hn hn' hq hLc]
  have hmom_eq : ∀ s : ℝ, fderiv ℝ (fun u ↦ Lc s (q s, u)) (deriv q s) =
      lagMom L s (q s) (deriv q s) • ContinuousLinearMap.id ℝ ℝ := by
    intro s
    ext
    simp [Lc, lagMom_def, fderiv_eq_smul_deriv, smul_eq_mul]
  have hpos_eq : ∀ s : ℝ, fderiv ℝ (fun y ↦ Lc s (y, deriv q s)) (q s) =
      lagPosDeriv L s (q s) (deriv q s) • ContinuousLinearMap.id ℝ ℝ := by
    intro s
    ext
    simp [Lc, lagPosDeriv_def, fderiv_eq_smul_deriv, smul_eq_mul]
  constructor
  · intro hEL t ht
    have h1 := (hEL t ht).clm_apply (hasDerivAt_const t (1 : ℝ))
    have h2 : HasDerivAt (fun s ↦ lagMom L s (q s) (deriv q s))
        (lagPosDeriv L t (q t) (deriv q t)) t := by
      simpa [hmom_eq, hpos_eq] using h1
    exact eulerLagrangeOp_eq_zero_of_hasDerivAt h2
  · intro hEL t ht
    have htIcc := uIoo_subset_uIcc_self ht
    have hq2 : ContDiffAt ℝ 2 q t := (hq t htIcc).of_le hn
    have hdiff : DifferentiableAt ℝ (fun s ↦ lagMom L s (q s) (deriv q s)) t :=
      (contDiffAt_lagMom_along_curve hq2 (hL t htIcc)).differentiableAt one_ne_zero
    have hELt : deriv (fun s ↦ lagMom L s (q s) (deriv q s)) t =
        lagPosDeriv L t (q t) (deriv q t) :=
      sub_eq_zero.mp (by simpa only [eulerLagrangeOp_def] using hEL t ht)
    have hm : HasDerivAt (fun s ↦ lagMom L s (q s) (deriv q s))
        (lagPosDeriv L t (q t) (deriv q t)) t :=
      hELt ▸ hdiff.hasDerivAt
    simpa [hmom_eq, hpos_eq] using hm.smul_const (ContinuousLinearMap.id ℝ ℝ)

/-- Fundamental theorem of calculus for `TauCeti.intervalAction` of a `C¹` gauge Lagrangian:
along any `C¹` trajectory `q` on `[t₀, t₁]` staying in an open domain `U`, the action depends only
on the boundary difference `Φ (q t₁, t₁) - Φ (q t₀, t₀)`. -/
theorem intervalAction_gaugeLagrangian_eq_sub {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 1 Φ U) {q : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hq : ContDiffOn ℝ 1 q (Icc t₀ t₁)) (hqU : ∀ t ∈ Icc t₀ t₁, (q t, t) ∈ U) :
    TauCeti.intervalAction (gaugeLagrangian Φ) q t₀ t₁ = Φ (q t₁, t₁) - Φ (q t₀, t₀) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  have h1 : ContDiffOn ℝ 0 (partialFst Φ) U := hΦ.partialFst hU
  have h2 : ContDiffOn ℝ 0 (partialSnd Φ) U := hΦ.partialSnd hU
  have hq' : ContinuousOn (derivWithin q (Icc t₀ t₁)) (Icc t₀ t₁) :=
    hq.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hcurve_cont : ContinuousOn (fun t ↦ (q t, t)) (Icc t₀ t₁) :=
    hq.continuousOn.prodMk continuousOn_id
  have hint_cont : ContinuousOn
      (fun t ↦ gaugeLagrangian Φ (t, q t, derivWithin q (Icc t₀ t₁) t)) (Icc t₀ t₁) := by
    simp only [gaugeLagrangian_apply]
    exact ((h1.continuousOn.comp hcurve_cont hqU).mul hq').add
      (h2.continuousOn.comp hcurve_cont hqU)
  have hcomp_cont : ContinuousOn (fun t ↦ Φ (q t, t)) (Icc t₀ t₁) :=
    hΦ.continuousOn.comp hcurve_cont hqU
  have hderiv : ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt (fun s ↦ Φ (q s, s))
        (gaugeLagrangian Φ (t, q t, derivWithin q (Icc t₀ t₁) t)) t := by
    intro t htIoo
    have htIcc : t ∈ Icc t₀ t₁ := Ioo_subset_Icc_self htIoo
    have hq_diff : DifferentiableAt ℝ q t :=
      (hq.differentiableOn one_ne_zero t htIcc).differentiableAt (Icc_mem_nhds htIoo.1 htIoo.2)
    have hdw : derivWithin q (Icc t₀ t₁) t = deriv q t :=
      derivWithin_of_mem_nhds (Icc_mem_nhds htIoo.1 htIoo.2)
    rw [hdw, gaugeLagrangian_apply]
    convert hasDerivAt_comp_curve hU hΦ (hqU t htIcc) hq_diff.hasDerivAt (hasDerivAt_id' t) using 1
    ring
  rw [TauCeti.intervalAction_def]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcomp_cont hderiv
    (hint_cont.intervalIntegrable_of_Icc ht)

/-- Fundamental theorem of calculus for `TauCeti.lagrangianAction` of a `C¹` gauge Lagrangian on
`[t₀, t₁]`. -/
theorem lagrangianAction_gaugeLagrangian_eq_sub {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 1 Φ U) {q : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hq : ContDiffOn ℝ 1 q (Icc t₀ t₁)) (hqU : ∀ t ∈ Icc t₀ t₁, (q t, t) ∈ U) :
    TauCeti.lagrangianAction (fun t pv ↦ gaugeLagrangian Φ (t, pv.1, pv.2)) q t₀ t₁ =
      Φ (q t₁, t₁) - Φ (q t₀, t₀) := by
  rw [← TauCeti.intervalAction_eq_lagrangianAction (gaugeLagrangian Φ) q ht]
  exact intervalAction_gaugeLagrangian_eq_sub hU hΦ ht hq hqU

/-- Endpoint invariance of the action of a `C¹` gauge Lagrangian: any two `C¹` trajectories in
`U` sharing the same endpoints on `[t₀, t₁]` have equal action. -/
theorem intervalAction_gaugeLagrangian_eq_of_endpoints {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 1 Φ U) {x y : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hx : ContDiffOn ℝ 1 x (Icc t₀ t₁)) (hy : ContDiffOn ℝ 1 y (Icc t₀ t₁))
    (hxU : ∀ t ∈ Icc t₀ t₁, (x t, t) ∈ U) (hyU : ∀ t ∈ Icc t₀ t₁, (y t, t) ∈ U)
    (he₀ : x t₀ = y t₀) (he₁ : x t₁ = y t₁) :
    TauCeti.intervalAction (gaugeLagrangian Φ) x t₀ t₁ =
      TauCeti.intervalAction (gaugeLagrangian Φ) y t₀ t₁ := by
  rw [intervalAction_gaugeLagrangian_eq_sub hU hΦ ht hx hxU,
    intervalAction_gaugeLagrangian_eq_sub hU hΦ ht hy hyU, he₀, he₁]

/-- Variation invariance of the action of a `C¹` gauge Lagrangian under fixed-endpoint `C¹`
perturbations `x + η` with `η t₀ = 0` and `η t₁ = 0`. -/
theorem intervalAction_gaugeLagrangian_add_eq_of_endpoints {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 1 Φ U) {x η : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hx : ContDiffOn ℝ 1 x (Icc t₀ t₁)) (hη : ContDiffOn ℝ 1 η (Icc t₀ t₁))
    (hxU : ∀ t ∈ Icc t₀ t₁, (x t, t) ∈ U) (hxηU : ∀ t ∈ Icc t₀ t₁, (x t + η t, t) ∈ U)
    (hη₀ : η t₀ = 0) (hη₁ : η t₁ = 0) :
    TauCeti.intervalAction (gaugeLagrangian Φ) (x + η) t₀ t₁ =
      TauCeti.intervalAction (gaugeLagrangian Φ) x t₀ t₁ :=
  intervalAction_gaugeLagrangian_eq_of_endpoints hU hΦ ht (hx.add hη) hx hxηU hxU
    (by simp [hη₀]) (by simp [hη₁])

/-- Every `C^n` curve (`1 ≤ n`) inside the open domain `U` of a `C¹` gauge potential `Φ` is a
stationary point of the action of `gaugeLagrangian Φ` among fixed-endpoint `C^n` variations. -/
theorem isActionStationary_gaugeLagrangian {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 1 Φ U)
    {q : ℝ → ℝ} {a b : ℝ}
    (hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ n q t)
    (hqU : ∀ t ∈ uIcc a b, (q t, t) ∈ U) :
    TauCeti.IsActionStationary n (fun t pv ↦ gaugeLagrangian Φ (t, pv.1, pv.2)) q a b := by
  refine ⟨hq, fun {Q} hQ0 hQ ↦ ?_⟩
  subst hQ0
  let W : Set (ℝ × ℝ) :=
    {z | ContDiffAt ℝ 1 (Function.uncurry Q) z ∧ (Function.uncurry Q z, z.2) ∈ U}
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have h1 : ∀ᶠ p in 𝓝 z, ContDiffAt ℝ 1 (Function.uncurry Q) p :=
      hz.1.eventually (by simp)
    have h2 : ∀ᶠ p in 𝓝 z, (Function.uncurry Q p, p.2) ∈ U :=
      (hz.1.continuousAt.prodMk continuousAt_snd).eventually (hU.mem_nhds hz.2)
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  have hsub : ({0} : Set ℝ) ×ˢ uIcc a b ⊆ W := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    obtain rfl : s = 0 := hs
    refine ⟨?_, by simpa using hqU t ht⟩
    exact (contMDiffAt_iff_contDiffAt.mp (hQ.contMDiffAt t ht)).of_le hn
  obtain ⟨V, K, hVo, _, h0V, hK, hVK⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc hWo hsub
  have hev : (fun s ↦ TauCeti.lagrangianAction (fun t pv ↦ gaugeLagrangian Φ (t, pv.1, pv.2))
      (Q s) a b) =ᶠ[𝓝 0] fun _ ↦ Φ (Q 0 b, b) - Φ (Q 0 a, a) := by
    filter_upwards [hVo.mem_nhds (h0V rfl), hQ.eventually_apply_left,
      hQ.eventually_apply_right] with s hsV hsa hsb
    have hQs_cd : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (Q s) t := by
      intro t ht
      have hst : (s, t) ∈ W := hVK ⟨hsV, hK ht⟩
      exact hst.1.comp t (contDiff_prodMk_right s).contDiffAt
    have hQs_U : ∀ t ∈ uIcc a b, (Q s t, t) ∈ U := fun t ht ↦
      (hVK ⟨hsV, hK ht⟩ : (s, t) ∈ W).2
    rcases le_total a b with hab | hba
    · have hcd : ContDiffOn ℝ 1 (Q s) (Icc a b) := fun t ht ↦
        (hQs_cd t (uIcc_of_le hab ▸ ht)).contDiffWithinAt
      have hU' : ∀ t ∈ Icc a b, (Q s t, t) ∈ U := fun t ht ↦ hQs_U t (uIcc_of_le hab ▸ ht)
      rw [lagrangianAction_gaugeLagrangian_eq_sub hU hΦ hab hcd hU', hsa, hsb]
    · have hcd : ContDiffOn ℝ 1 (Q s) (Icc b a) := fun t ht ↦
        (hQs_cd t (uIcc_of_ge hba ▸ ht)).contDiffWithinAt
      have hU' : ∀ t ∈ Icc b a, (Q s t, t) ∈ U := fun t ht ↦ hQs_U t (uIcc_of_ge hba ▸ ht)
      rw [TauCeti.lagrangianAction_symm,
        lagrangianAction_gaugeLagrangian_eq_sub hU hΦ hba hcd hU', hsa, hsb]
      ring
  exact (hasDerivAt_const (0 : ℝ) (Φ (Q 0 b, b) - Φ (Q 0 a, a))).congr_of_eventuallyEq hev

/-- For a `C²` gauge potential `Φ` on an open set `U`, `eulerLagrangeOp (gaugeLagrangian Φ) q t`
vanishes for every differentiable curve `q` at `t` with `(q t, t) ∈ U`, by Schwarz symmetry. -/
theorem eulerLagrangeOp_gaugeLagrangian_eq_zero {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ U) {q : ℝ → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hmem : (q t, t) ∈ U) :
    eulerLagrangeOp (gaugeLagrangian Φ) q t = 0 := by
  have h1 : ContDiffOn ℝ 1 (partialFst Φ) U := hΦ.partialFst hU
  have h2 : ContDiffOn ℝ 1 (partialSnd Φ) U := hΦ.partialSnd hU
  rw [gaugeLagrangian_def, eulerLagrangeOp_affineVelLagrangian hU h1 h2 hq hmem,
    partialFst_partialSnd_eq_partialSnd_partialFst hU hΦ hmem, sub_self]

/-- Every `C²` gauge Lagrangian `gaugeLagrangian Φ` on an open planar domain `U` is a null
Lagrangian on `{z | (z.2.1, z.1) ∈ U}`. -/
theorem isNullLagrangianOn_gaugeLagrangian {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 2 Φ U) :
    IsNullLagrangianOn (gaugeLagrangian Φ) {z | (z.2.1, z.1) ∈ U} := by
  rw [isNullLagrangianOn_iff]
  intro q t hq hmem
  exact eulerLagrangeOp_gaugeLagrangian_eq_zero hU hΦ (hq.differentiableAt two_ne_zero) hmem

/-- Every globally `C²` gauge Lagrangian `gaugeLagrangian Φ` is a global null Lagrangian. -/
theorem isNullLagrangian_gaugeLagrangian {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    IsNullLagrangian (gaugeLagrangian Φ) := by
  simpa [isNullLagrangian_def] using isNullLagrangianOn_gaugeLagrangian isOpen_univ hΦ.contDiffOn

/-- Characterization of `C¹` velocity-affine null Lagrangians on an open planar domain `U`:
`affineVelLagrangian B Q` is null on `{z | (z.2.1, z.1) ∈ U}` if and only if
`partialSnd B p = partialFst Q p` for every `p ∈ U`. -/
theorem isNullLagrangianOn_affineVelLagrangian_iff {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B Q : ℝ × ℝ → ℝ} (hB : ContDiffOn ℝ 1 B U) (hQ : ContDiffOn ℝ 1 Q U) :
    IsNullLagrangianOn (affineVelLagrangian B Q) {z | (z.2.1, z.1) ∈ U} ↔
      ∀ p ∈ U, partialSnd B p = partialFst Q p := by
  rw [isNullLagrangianOn_iff]
  constructor
  · intro hnull ⟨x, t⟩ hp
    have hel := hnull (fun _ ↦ x) t contDiffAt_const (by simpa using hp)
    rw [eulerLagrangeOp_affineVelLagrangian hU hB hQ (differentiableAt_const x) hp] at hel
    exact sub_eq_zero.mp hel
  · intro hclosed q t hq hmem
    rw [eulerLagrangeOp_affineVelLagrangian hU hB hQ (hq.differentiableAt two_ne_zero) hmem,
      hclosed _ hmem, sub_self]

/-- Characterization of `genNullLagrangian B C f` as a null Lagrangian on an open planar domain
`U` when `B, C` are `C¹` on `U` (without regularity assumptions on `f`): it is null on
`{z | (z.2.1, z.1) ∈ U}` if and only if `partialSnd B p = partialFst C p * p.1 + C p` on `U`. -/
theorem isNullLagrangianOn_genNullLagrangian_iff {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B C : ℝ × ℝ → ℝ} (f : ℝ → ℝ) (hB : ContDiffOn ℝ 1 B U) (hC : ContDiffOn ℝ 1 C U) :
    IsNullLagrangianOn (genNullLagrangian B C f) {z | (z.2.1, z.1) ∈ U} ↔
      ∀ p ∈ U, partialSnd B p = partialFst C p * p.1 + C p := by
  rw [isNullLagrangianOn_iff]
  constructor
  · intro hnull ⟨x, t⟩ hp
    have hel := hnull (fun _ ↦ x) t contDiffAt_const (by simpa using hp)
    rw [eulerLagrangeOp_genNullLagrangian hU f hB hC (differentiableAt_const x) hp] at hel
    exact sub_eq_zero.mp hel
  · intro hclosed q t hq hmem
    rw [eulerLagrangeOp_genNullLagrangian hU f hB hC (hq.differentiableAt two_ne_zero) hmem,
      hclosed _ hmem, sub_self]

end VariationalAndGauge

/-! ### 2. Rectangular Poincaré Characterization of Null Lagrangians -/

section ConversePoincare

/-- On an open rectangle `{z | z.1 ∈ J ∧ z.2.1 ∈ I}`, testing a `C²` null Lagrangian `L` along
quadratic trajectories `s ↦ x₀ + v₀ * (s - t₀) + (a₀ / 2) * (s - t₀) ^ 2` with varying
acceleration `a₀` forces `∂_v^2 L (t₀, x₀, v₀) = 0`. -/
theorem deriv_lagMom_eq_zero_of_isNullLagrangianOn {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {L : ℝ × ℝ × ℝ → ℝ}
    (hL : ContDiffOn ℝ 2 L {z | z.1 ∈ J ∧ z.2.1 ∈ I})
    (hnull : IsNullLagrangianOn L {z | z.1 ∈ J ∧ z.2.1 ∈ I})
    {t₀ x₀ : ℝ} (ht₀ : t₀ ∈ J) (hx₀ : x₀ ∈ I) (v₀ : ℝ) :
    deriv (fun w ↦ lagMom L t₀ x₀ w) v₀ = 0 := by
  rw [isNullLagrangianOn_iff] at hnull
  have hΩ : IsOpen {z : ℝ × ℝ × ℝ | z.1 ∈ J ∧ z.2.1 ∈ I} :=
    (continuous_fst.isOpen_preimage J hJ).inter
      ((continuous_fst.comp continuous_snd).isOpen_preimage I hI)
  have hmem0 : (t₀, x₀, v₀) ∈ {z : ℝ × ℝ × ℝ | z.1 ∈ J ∧ z.2.1 ∈ I} := ⟨ht₀, hx₀⟩
  have hmom_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ lagMom L p.1 p.2.1 p.2.2) (t₀, x₀, v₀) :=
    contDiffAt_lagMom (n := 1) (hL.contDiffAt (hΩ.mem_nhds hmem0))
  have hmom_fderiv : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ lagMom L p.1 p.2.1 p.2.2)
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ lagMom L p.1 p.2.1 p.2.2) (t₀, x₀, v₀)) (t₀, x₀, v₀) :=
    (hmom_cd.differentiableAt one_ne_zero).hasFDerivAt
  have heval : ∀ a₀ : ℝ,
      fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ lagMom L p.1 p.2.1 p.2.2) (t₀, x₀, v₀) (1, v₀, a₀) -
        lagPosDeriv L t₀ x₀ v₀ = 0 := by
    intro a₀
    let q : ℝ → ℝ := fun s ↦ x₀ + v₀ * (s - t₀) + (a₀ / 2) * (s - t₀) ^ 2
    have hq_cd : ContDiff ℝ 2 q :=
      (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
        (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2))
    have hq_deriv : ∀ s : ℝ, HasDerivAt q (v₀ + a₀ * (s - t₀)) s := by
      intro s
      have h1 : HasDerivAt (fun r ↦ x₀ + v₀ * (r - t₀)) v₀ s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).const_mul v₀ |>.const_add x₀
      have h2 : HasDerivAt (fun r ↦ (a₀ / 2) * (r - t₀) ^ 2) (a₀ * (s - t₀)) s := by
        have hp := (((hasDerivAt_id' s).sub_const t₀).fun_pow 2).const_mul (a₀ / 2)
        convert hp using 1
        norm_num
        ring
      exact h1.fun_add h2
    have hq_at : q t₀ = x₀ := by simp [q]
    have hq'_fn : deriv q = fun s ↦ v₀ + a₀ * (s - t₀) := funext fun s ↦ (hq_deriv s).deriv
    have hq'_at : deriv q t₀ = v₀ := by simp [hq'_fn]
    have hq''_at : HasDerivAt (deriv q) a₀ t₀ := by
      rw [hq'_fn]
      simpa using ((hasDerivAt_id t₀).sub_const t₀).const_mul a₀ |>.const_add v₀
    have hgamma : HasDerivAt (fun s ↦ (s, q s, deriv q s)) (1, v₀, a₀) t₀ := by
      have hq_t0 : HasDerivAt q v₀ t₀ := by simpa using hq_deriv t₀
      exact (hasDerivAt_id t₀).prodMk (hq_t0.prodMk hq''_at)
    have hmom_fderiv' : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ lagMom L p.1 p.2.1 p.2.2)
        (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ lagMom L p.1 p.2.1 p.2.2) (t₀, x₀, v₀))
        (t₀, q t₀, deriv q t₀) := by
      simpa [hq_at, hq'_at] using hmom_fderiv
    have hcomp : HasDerivAt (fun s ↦ lagMom L s (q s) (deriv q s))
        (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ lagMom L p.1 p.2.1 p.2.2) (t₀, x₀, v₀) (1, v₀, a₀)) t₀ := by
      simpa only [Function.comp_def] using hmom_fderiv'.comp_hasDerivAt t₀ hgamma
    have hel : eulerLagrangeOp L q t₀ = 0 :=
      hnull q t₀ hq_cd.contDiffAt (by simpa [hq_at, hq'_at] using hmem0)
    rw [eulerLagrangeOp_eq_of_hasDerivAt hcomp, hq_at, hq'_at] at hel
    exact hel
  have h0 := heval 0
  have h1 : fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ lagMom L p.1 p.2.1 p.2.2) (t₀, x₀, v₀)
      ((1, v₀, 0) + (0, 0, 1)) - lagPosDeriv L t₀ x₀ v₀ = 0 := by
    simpa using heval 1
  rw [map_add] at h1
  have hv : HasDerivAt (fun w : ℝ ↦ (t₀, x₀, w)) (0, 0, 1) v₀ :=
    (hasDerivAt_const v₀ t₀).prodMk ((hasDerivAt_const v₀ x₀).prodMk (hasDerivAt_id v₀))
  have hslice : HasDerivAt (fun w ↦ lagMom L t₀ x₀ w)
      (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ lagMom L p.1 p.2.1 p.2.2) (t₀, x₀, v₀) (0, 0, 1)) v₀ := by
    simpa only [Function.comp_def] using hmom_fderiv.comp_hasDerivAt v₀ hv
  rw [hslice.deriv]
  linarith

/-- **Affine-in-velocity decomposition of `C²` null Lagrangians**: on any open rectangle
`{z | z.1 ∈ J ∧ z.2.1 ∈ I}`, a `C²` null Lagrangian `L` equals `B (x, t) * v + Q (x, t)` with `C¹`
coefficients `B, Q` on `I ×ˢ J` satisfying the integrability condition
`partialSnd B = partialFst Q`. -/
theorem exists_affine_decomposition_of_isNullLagrangianOn {I J : Set ℝ} (hI : IsOpen I)
    (hJ : IsOpen J) {L : ℝ × ℝ × ℝ → ℝ}
    (hL : ContDiffOn ℝ 2 L {z | z.1 ∈ J ∧ z.2.1 ∈ I})
    (hnull : IsNullLagrangianOn L {z | z.1 ∈ J ∧ z.2.1 ∈ I}) :
    ∃ B Q : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 B (I ×ˢ J) ∧ ContDiffOn ℝ 1 Q (I ×ˢ J) ∧
      (∀ p ∈ I ×ˢ J, partialSnd B p = partialFst Q p) ∧
      (∀ t ∈ J, ∀ x ∈ I, ∀ v : ℝ, L (t, x, v) = affineVelLagrangian B Q (t, x, v)) := by
  have hΩ : IsOpen {z : ℝ × ℝ × ℝ | z.1 ∈ J ∧ z.2.1 ∈ I} :=
    (continuous_fst.isOpen_preimage J hJ).inter
      ((continuous_fst.comp continuous_snd).isOpen_preimage I hI)
  let B : ℝ × ℝ → ℝ := fun p ↦ lagMom L p.2 p.1 0
  let Q : ℝ × ℝ → ℝ := fun p ↦ L (p.2, p.1, 0)
  have hmap : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (p.2, p.1, (0 : ℝ))) :=
    contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const)
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.2, p.1, (0 : ℝ))) (I ×ˢ J)
      {z : ℝ × ℝ × ℝ | z.1 ∈ J ∧ z.2.1 ∈ I} := fun _ hp ↦ ⟨hp.2, hp.1⟩
  have hB_cd : ContDiffOn ℝ 1 B (I ×ˢ J) :=
    (contDiffOn_lagMom (n := 1) hΩ hL).comp (hmap.of_le one_le_two).contDiffOn hmaps
  have hQ_cd : ContDiffOn ℝ 1 Q (I ×ˢ J) :=
    ((hL.of_le one_le_two).comp (hmap.of_le one_le_two).contDiffOn hmaps)
  have haff : ∀ t ∈ J, ∀ x ∈ I, ∀ v : ℝ, L (t, x, v) = affineVelLagrangian B Q (t, x, v) := by
    intro t ht x hx v
    have hmom_const : ∀ w : ℝ, lagMom L t x w = B (x, t) := by
      intro w
      refine isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ (f := fun u ↦ lagMom L t x u)
        ?_ ?_ (mem_univ w) (mem_univ 0)
      · intro u _
        have hcd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ lagMom L p.1 p.2.1 p.2.2) (t, x, u) :=
          contDiffAt_lagMom (n := 1) (hL.contDiffAt (hΩ.mem_nhds ⟨ht, hx⟩))
        have hslice := hcd.comp u (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
        exact (hslice.differentiableAt one_ne_zero).differentiableWithinAt
      · intro u _
        exact deriv_lagMom_eq_zero_of_isNullLagrangianOn hI hJ hL hnull ht hx u
    have hdiff_const : L (t, x, v) - (B (x, t) * v + Q (x, t)) =
        L (t, x, 0) - (B (x, t) * 0 + Q (x, t)) := by
      refine isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
        (f := fun w ↦ L (t, x, w) - (B (x, t) * w + Q (x, t))) ?_ ?_ (mem_univ v) (mem_univ 0)
      · intro w _
        have hcd : ContDiffAt ℝ 2 L (t, x, w) := hL.contDiffAt (hΩ.mem_nhds ⟨ht, hx⟩)
        have hd1 : DifferentiableAt ℝ (fun u ↦ L (t, x, u)) w :=
          (hcd.comp w (contDiffAt_const.prodMk
            (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt two_ne_zero
        have hd2 : DifferentiableAt ℝ (fun u ↦ B (x, t) * u + Q (x, t)) w :=
          (differentiableAt_id.const_mul _).add (differentiableAt_const _)
        exact (hd1.sub hd2).differentiableWithinAt
      · intro w _
        have hcd : ContDiffAt ℝ 2 L (t, x, w) := hL.contDiffAt (hΩ.mem_nhds ⟨ht, hx⟩)
        have hf : HasFDerivAt L (fderiv ℝ L (t, x, w)) (t, x, w) :=
          (hcd.differentiableAt two_ne_zero).hasFDerivAt
        have hd1 : HasDerivAt (fun u ↦ L (t, x, u)) (lagMom L t x w) w :=
          lagMom_eq_of_hasFDerivAt hf ▸ hasDerivAt_lagMom_of_hasFDerivAt hf
        have hd2 : HasDerivAt (fun u ↦ B (x, t) * u + Q (x, t)) (B (x, t)) w := by
          simpa using
            ((hasDerivAt_id w).const_mul (B (x, t))).fun_add (hasDerivAt_const w (Q (x, t)))
        simp [(hd1.fun_sub hd2).deriv, hmom_const w]
    have h0 : L (t, x, 0) - (B (x, t) * 0 + Q (x, t)) = 0 := by simp [Q]
    rw [h0, sub_eq_zero] at hdiff_const
    simpa [affineVelLagrangian_apply] using hdiff_const
  refine ⟨B, Q, hB_cd, hQ_cd, ?_, haff⟩
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have heq : EqOn L (affineVelLagrangian B Q) {z : ℝ × ℝ × ℝ | z.1 ∈ J ∧ z.2.1 ∈ I} :=
    fun z hz ↦ haff z.1 hz.1 z.2.1 hz.2 z.2.2
  have hev : L =ᶠ[𝓝 (t, x, (0 : ℝ))] affineVelLagrangian B Q :=
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds ⟨ht, hx⟩) heq
  have hcongr : eulerLagrangeOp L (fun _ ↦ x) t =
      eulerLagrangeOp (affineVelLagrangian B Q) (fun _ ↦ x) t :=
    eulerLagrangeOp_congr_of_eventuallyEq (q := fun _ ↦ x) (t := t)
      (by simpa using hev) continuousAt_const (by simpa using continuousAt_const)
  rw [isNullLagrangianOn_iff] at hnull
  have h0 : eulerLagrangeOp L (fun _ ↦ x) t = 0 :=
    hnull (fun _ ↦ x) t contDiffAt_const (by simpa using ⟨ht, hx⟩)
  rw [h0, eulerLagrangeOp_affineVelLagrangian (hI.prod hJ) hB_cd hQ_cd
    (differentiableAt_const x) ⟨hx, ht⟩] at hcongr
  exact sub_eq_zero.mp hcongr.symm

/-- **Poincaré characterization of null Lagrangians on open convex rectangles**: every `C²` null
Lagrangian on `{z | z.1 ∈ J ∧ z.2.1 ∈ I}` with `I, J` open and convex is globally equal on
`J ×ˢ I ×ˢ univ` to `gaugeLagrangian Φ` for a `C²` gauge potential `Φ` on `I ×ˢ J`. -/
theorem exists_gauge_potential_of_isNullLagrangianOn {I J : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J) {L : ℝ × ℝ × ℝ → ℝ}
    (hL : ContDiffOn ℝ 2 L {z | z.1 ∈ J ∧ z.2.1 ∈ I})
    (hnull : IsNullLagrangianOn L {z | z.1 ∈ J ∧ z.2.1 ∈ I}) :
    ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Φ (I ×ˢ J) ∧
      ∀ t ∈ J, ∀ x ∈ I, ∀ v : ℝ, L (t, x, v) = gaugeLagrangian Φ (t, x, v) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, contDiffOn_const, fun _ _ _ hx ↦ False.elim hx⟩
  rcases J.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨0, contDiffOn_const, fun _ ht _ _ ↦ False.elim ht⟩
  obtain ⟨B, Q, hB, hQ, hclosed, haff⟩ :=
    exists_affine_decomposition_of_isNullLagrangianOn hI hJ hL hnull
  obtain ⟨Φ, hΦ_cd, _, hΦ_fst, hΦ_snd⟩ :=
    exists_potential_of_closed_rect (n := (1 : ℕ∞)) le_rfl hI hIc hJ hJc hz₀ hy₀ (c₀ := 0)
      hB hQ hclosed
  refine ⟨Φ, (by norm_num : ((1 + 1 : ℕ∞) : WithTop ℕ∞) = 2) ▸ hΦ_cd, fun t ht x hx v ↦ ?_⟩
  rw [haff t ht x hx v, affineVelLagrangian_apply, gaugeLagrangian_apply,
    hΦ_fst (x, t) ⟨hx, ht⟩, hΦ_snd (x, t) ⟨hx, ht⟩]

/-- Global Poincaré characterization of `C²` null Lagrangians on `ℝ × ℝ × ℝ`: every globally `C²`
null Lagrangian equals `gaugeLagrangian Φ` for a globally `C²` gauge potential `Φ : ℝ × ℝ → ℝ`. -/
theorem exists_gauge_potential_of_isNullLagrangian {L : ℝ × ℝ × ℝ → ℝ}
    (hL : ContDiff ℝ 2 L) (hnull : IsNullLagrangian L) :
    ∃ Φ : ℝ × ℝ → ℝ, ContDiff ℝ 2 Φ ∧ ∀ z : ℝ × ℝ × ℝ, L z = gaugeLagrangian Φ z := by
  obtain ⟨Φ, hΦ_cd, hΦ_eq⟩ := exists_gauge_potential_of_isNullLagrangianOn isOpen_univ convex_univ
    isOpen_univ convex_univ hL.contDiffOn (hnull.isNullLagrangianOn _)
  refine ⟨Φ, contDiffOn_univ.mp (by simpa using hΦ_cd), fun ⟨t, x, v⟩ ↦ ?_⟩
  exact hΦ_eq t (mem_univ t) x (mem_univ x) v

end ConversePoincare

/-! ### 3. Standard and Nonstandard Lagrangian Examples and Witnesses -/

section Examples

/-- Constant-acceleration nonstandard reciprocal Lagrangian
`(t, x, v) ↦ (a₁ * v + a₂ * t + a₃)⁻¹`. -/
noncomputable def testNonstandardLagrangian (a₁ a₂ a₃ : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun z ↦ (a₁ * z.2.2 + a₂ * z.1 + a₃)⁻¹

/-- Definitional unfolding of `testNonstandardLagrangian`. -/
theorem testNonstandardLagrangian_def (a₁ a₂ a₃ : ℝ) (z : ℝ × ℝ × ℝ) :
    testNonstandardLagrangian a₁ a₂ a₃ z = (a₁ * z.2.2 + a₂ * z.1 + a₃)⁻¹ := (rfl)

@[simp, grind =]
theorem testNonstandardLagrangian_apply (a₁ a₂ a₃ t x v : ℝ) :
    testNonstandardLagrangian a₁ a₂ a₃ (t, x, v) = (a₁ * v + a₂ * t + a₃)⁻¹ := (rfl)

@[simp, grind =]
theorem lagPosDeriv_testNonstandardLagrangian (a₁ a₂ a₃ t x v : ℝ) :
    lagPosDeriv (testNonstandardLagrangian a₁ a₂ a₃) t x v = 0 := by
  simp [lagPosDeriv_def]

/-- Canonical momentum of `testNonstandardLagrangian a₁ a₂ a₃` away from the vanishing
denominator locus. -/
theorem lagMom_testNonstandardLagrangian {a₁ a₂ a₃ t x v : ℝ} (hden : a₁ * v + a₂ * t + a₃ ≠ 0) :
    lagMom (testNonstandardLagrangian a₁ a₂ a₃) t x v = -a₁ / (a₁ * v + a₂ * t + a₃) ^ 2 := by
  rw [lagMom_def]
  have hd : HasDerivAt (fun w ↦ a₁ * w + a₂ * t + a₃) a₁ v := by
    simpa using (((hasDerivAt_id v).const_mul a₁).add_const (a₂ * t)).add_const a₃
  simp only [testNonstandardLagrangian_apply]
  exact (hd.fun_inv hden).deriv

/-- Euler–Lagrange equation for `testNonstandardLagrangian a₁ a₂ a₃`: along a `C²` trajectory `q`
with nonvanishing denominator `a₁ * deriv q t + a₂ * t + a₃ ≠ 0` and `a₁ ≠ 0`,
`eulerLagrangeOp` vanishes if and only if `q''(t) + a₂ / a₁ = 0`. -/
theorem eulerLagrangeOp_testNonstandard {a₁ a₂ a₃ : ℝ} (ha₁ : a₁ ≠ 0)
    {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t)
    (hden : a₁ * deriv q t + a₂ * t + a₃ ≠ 0) :
    eulerLagrangeOp (testNonstandardLagrangian a₁ a₂ a₃) q t = 0 ↔
      iteratedDeriv 2 q t + a₂ / a₁ = 0 := by
  let u : ℝ → ℝ := fun s ↦ a₁ * deriv q s + a₂ * s + a₃
  have hq'_diff : DifferentiableAt ℝ (deriv q) t :=
    (hq.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hu_deriv : HasDerivAt u (a₁ * iteratedDeriv 2 q t + a₂) t := by
    have h1 : HasDerivAt (fun s ↦ a₁ * deriv q s) (a₁ * deriv (deriv q) t) t :=
      hq'_diff.hasDerivAt.const_mul a₁
    have h2 : HasDerivAt (fun s ↦ a₂ * s + a₃) a₂ t := by
      simpa using ((hasDerivAt_id t).const_mul a₂).add_const a₃
    simpa [u, iteratedDeriv_succ, iteratedDeriv_one, add_assoc] using h1.fun_add h2
  have hden_ev : ∀ᶠ s in 𝓝 t, u s ≠ 0 := hu_deriv.continuousAt.eventually_ne hden
  have hmom_ev : (fun s ↦ lagMom (testNonstandardLagrangian a₁ a₂ a₃) s (q s) (deriv q s)) =ᶠ[𝓝 t]
      fun s ↦ -a₁ / (u s) ^ 2 := by
    filter_upwards [hden_ev] with s hs
    exact lagMom_testNonstandardLagrangian hs
  have hsq_deriv : HasDerivAt (fun s ↦ (u s) ^ 2)
      (2 * u t * (a₁ * iteratedDeriv 2 q t + a₂)) t := by
    simpa [mul_assoc] using hu_deriv.fun_pow 2
  have hquot_deriv : HasDerivAt (fun s ↦ -a₁ / (u s) ^ 2)
      ((0 * (u t) ^ 2 - (-a₁) * (2 * u t * (a₁ * iteratedDeriv 2 q t + a₂))) / ((u t) ^ 2) ^ 2)
      t :=
    (hasDerivAt_const t (-a₁)).fun_div hsq_deriv (pow_ne_zero 2 hden)
  have hel : eulerLagrangeOp (testNonstandardLagrangian a₁ a₂ a₃) q t =
      2 * a₁ * (a₁ * iteratedDeriv 2 q t + a₂) / (u t) ^ 3 := by
    rw [eulerLagrangeOp_def, hmom_ev.deriv_eq, hquot_deriv.deriv,
      lagPosDeriv_testNonstandardLagrangian, sub_zero]
    field_simp [hden]; ring
  rw [hel]
  have hpow3 : (u t) ^ 3 ≠ 0 := pow_ne_zero 3 hden
  constructor
  · intro h
    have hnum := (div_eq_zero_iff.mp h).resolve_right hpow3
    have hlin := (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero two_ne_zero ha₁)
    field_simp [ha₁]; linarith
  · intro h
    have hlin : a₁ * iteratedDeriv 2 q t + a₂ = 0 := by
      have hmul := congrArg (a₁ * ·) h; field_simp [ha₁] at hmul; linarith
    simp [hlin]

/-- Constant-acceleration witness for `testNonstandardLagrangian`: for `a₁ ≠ 0` and `a₃ ≠ 0`,
`q s = -(a₂ / (2 * a₁)) * s ^ 2` satisfies the Euler–Lagrange equation identically. -/
theorem eulerLagrangeOp_testNonstandard_constAccel_witness {a₁ a₂ a₃ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₃ : a₃ ≠ 0) (t : ℝ) :
    eulerLagrangeOp (testNonstandardLagrangian a₁ a₂ a₃)
      (fun s ↦ -(a₂ / (2 * a₁)) * s ^ 2) t = 0 := by
  let q : ℝ → ℝ := fun s ↦ -(a₂ / (2 * a₁)) * s ^ 2
  have hq_cd : ContDiff ℝ 2 q := contDiff_const.mul (contDiff_id.pow 2)
  have hq1 : ∀ s : ℝ, HasDerivAt q (-(a₂ / a₁) * s) s := fun s ↦ by
    convert (hasDerivAt_pow 2 s).const_mul (-(a₂ / (2 * a₁))) using 1; field_simp [ha₁]; ring
  have hq'_fn : deriv q = fun s ↦ -(a₂ / a₁) * s := funext fun s ↦ (hq1 s).deriv
  have hden : a₁ * deriv q t + a₂ * t + a₃ ≠ 0 := by
    rw [hq'_fn, show a₁ * (-(a₂ / a₁) * t) + a₂ * t + a₃ = a₃ by field_simp [ha₁]; ring]
    exact ha₃
  rw [eulerLagrangeOp_testNonstandard ha₁ hq_cd.contDiffAt hden]
  have hq2 : HasDerivAt (deriv q) (-(a₂ / a₁)) t := by
    rw [hq'_fn]; simpa using (hasDerivAt_id t).const_mul (-(a₂ / a₁))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hq2.deriv]; ring

/-- Quadratic time-dependent gauge function `Φ (x, t) = f₁ t * x ^ 2 + f₂ t`. -/
def quadTimeGauge (f₁ f₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := f₁ p.2 * p.1 ^ 2 + f₂ p.2

/-- Definitional unfolding of `quadTimeGauge`. -/
theorem quadTimeGauge_def (f₁ f₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    quadTimeGauge f₁ f₂ p = f₁ p.2 * p.1 ^ 2 + f₂ p.2 := (rfl)

@[simp, grind =]
theorem quadTimeGauge_apply (f₁ f₂ : ℝ → ℝ) (x t : ℝ) :
    quadTimeGauge f₁ f₂ (x, t) = f₁ t * x ^ 2 + f₂ t := (rfl)

/-- First partial derivative of `quadTimeGauge f₁ f₂` equals `2 * f₁ t * x`. -/
@[simp, grind =]
theorem partialFst_quadTimeGauge (f₁ f₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (quadTimeGauge f₁ f₂) p = 2 * f₁ p.2 * p.1 := by
  rw [partialFst_def]
  have h1 : HasDerivAt (fun x ↦ f₁ p.2 * x ^ 2) (2 * f₁ p.2 * p.1) p.1 := by
    simpa [quadTimeGauge_apply, mul_assoc, mul_comm, mul_left_comm] using
      (hasDerivAt_pow 2 p.1).const_mul (f₁ p.2)
  have hd : HasDerivAt (fun x ↦ quadTimeGauge f₁ f₂ (x, p.2)) (2 * f₁ p.2 * p.1) p.1 := by
    simpa [quadTimeGauge_apply] using h1.fun_add (hasDerivAt_const p.1 (f₂ p.2))
  exact hd.deriv

/-- Second partial derivative of `quadTimeGauge f₁ f₂` at a differentiable point equals
`deriv f₁ t * x ^ 2 + deriv f₂ t`. -/
theorem partialSnd_quadTimeGauge {f₁ f₂ : ℝ → ℝ} {p : ℝ × ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ p.2) (hf₂ : DifferentiableAt ℝ f₂ p.2) :
    partialSnd (quadTimeGauge f₁ f₂) p = deriv f₁ p.2 * p.1 ^ 2 + deriv f₂ p.2 := by
  rw [partialSnd_def]
  have hd : HasDerivAt (fun y ↦ quadTimeGauge f₁ f₂ (p.1, y))
      (deriv f₁ p.2 * p.1 ^ 2 + deriv f₂ p.2) p.2 := by
    simpa [quadTimeGauge_apply] using (hf₁.hasDerivAt.mul_const (p.1 ^ 2)).fun_add hf₂.hasDerivAt
  exact hd.deriv

/-- Explicit formula for the gauge Lagrangian generated by `quadTimeGauge f₁ f₂`:
`2 * f₁ t * x * v + deriv f₁ t * x ^ 2 + deriv f₂ t`. -/
theorem gaugeLagrangian_quadTimeGauge {f₁ f₂ : ℝ → ℝ} {t x v : ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ t) (hf₂ : DifferentiableAt ℝ f₂ t) :
    gaugeLagrangian (quadTimeGauge f₁ f₂) (t, x, v) =
      2 * f₁ t * x * v + deriv f₁ t * x ^ 2 + deriv f₂ t := by
  rw [gaugeLagrangian_apply, partialFst_quadTimeGauge, partialSnd_quadTimeGauge hf₁ hf₂]; ring

/-- For `C²` time-coefficient functions `f₁, f₂`, `gaugeLagrangian (quadTimeGauge f₁ f₂)` is
globally a null Lagrangian. -/
theorem isNullLagrangian_quadTimeGauge {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) :
    IsNullLagrangian (gaugeLagrangian (quadTimeGauge f₁ f₂)) := by
  have heq : quadTimeGauge f₁ f₂ = fun p : ℝ × ℝ ↦ f₁ p.2 * p.1 ^ 2 + f₂ p.2 :=
    funext (quadTimeGauge_def f₁ f₂)
  have hΦ : ContDiffOn ℝ 2 (quadTimeGauge f₁ f₂) Set.univ := by
    rw [heq]
    exact (((hf₁.comp contDiff_snd).mul (contDiff_fst.pow 2)).add
      (hf₂.comp contDiff_snd)).contDiffOn
  simpa [isNullLagrangian_def] using isNullLagrangianOn_gaugeLagrangian isOpen_univ hΦ

/-- Logarithmic-affine gauge potential `Φ (x, t) = (a₁ / a₂) * Real.log |a₂ * x + a₄|`. -/
noncomputable def logAffineGauge (a₁ a₂ a₄ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (a₁ / a₂) * Real.log |a₂ * p.1 + a₄|

/-- Nonstandard null Lagrangian `(t, x, v) ↦ (a₁ * v) / (a₂ * x + a₄)`. -/
noncomputable def nsTest1Lagrangian (a₁ a₂ a₄ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  (a₁ * z.2.2) / (a₂ * z.2.1 + a₄)

/-- Definitional unfolding of `logAffineGauge`. -/
theorem logAffineGauge_def (a₁ a₂ a₄ : ℝ) (p : ℝ × ℝ) :
    logAffineGauge a₁ a₂ a₄ p = (a₁ / a₂) * Real.log |a₂ * p.1 + a₄| := (rfl)

@[simp, grind =]
theorem logAffineGauge_apply (a₁ a₂ a₄ x t : ℝ) :
    logAffineGauge a₁ a₂ a₄ (x, t) = (a₁ / a₂) * Real.log |a₂ * x + a₄| := (rfl)

/-- Definitional unfolding of `nsTest1Lagrangian`. -/
theorem nsTest1Lagrangian_def (a₁ a₂ a₄ : ℝ) (z : ℝ × ℝ × ℝ) :
    nsTest1Lagrangian a₁ a₂ a₄ z = (a₁ * z.2.2) / (a₂ * z.2.1 + a₄) := (rfl)

@[simp, grind =]
theorem nsTest1Lagrangian_apply (a₁ a₂ a₄ t x v : ℝ) :
    nsTest1Lagrangian a₁ a₂ a₄ (t, x, v) = (a₁ * v) / (a₂ * x + a₄) := (rfl)

/-- Under the nondegeneracy conditions `a₂ ≠ 0` and `a₂ * x + a₄ ≠ 0` (ensuring
`0 < |a₂ * x + a₄|`), `gaugeLagrangian (logAffineGauge a₁ a₂ a₄)` coincides pointwise with
`nsTest1Lagrangian a₁ a₂ a₄`. -/
theorem gaugeLagrangian_logAffineGauge {a₁ a₂ a₄ t x v : ℝ}
    (ha₂ : a₂ ≠ 0) (hx : a₂ * x + a₄ ≠ 0) :
    gaugeLagrangian (logAffineGauge a₁ a₂ a₄) (t, x, v) = nsTest1Lagrangian a₁ a₂ a₄ (t, x, v) := by
  have hlog_eq : (fun y : ℝ ↦ (a₁ / a₂) * Real.log |a₂ * y + a₄|) =
      fun y : ℝ ↦ (a₁ / a₂) * Real.log (a₂ * y + a₄) := by ext y; rw [Real.log_abs]
  have hfst : partialFst (logAffineGauge a₁ a₂ a₄) (x, t) = a₁ / (a₂ * x + a₄) := by
    rw [partialFst_def]
    simp only [logAffineGauge_apply, hlog_eq]
    have hlin : HasDerivAt (fun y ↦ a₂ * y + a₄) a₂ x := by
      simpa using ((hasDerivAt_id x).const_mul a₂).add_const a₄
    rw [((hlin.log hx).const_mul (a₁ / a₂)).deriv]
    field_simp [ha₂, hx]
  have hsnd : partialSnd (logAffineGauge a₁ a₂ a₄) (x, t) = 0 := by
    simp [partialSnd_def, logAffineGauge_apply]
  rw [gaugeLagrangian_apply, hfst, hsnd, add_zero, nsTest1Lagrangian_apply]; ring

/-- The nonstandard Lagrangian `nsTest1Lagrangian a₁ a₂ a₄` is a null Lagrangian on the open
nonvanishing-denominator locus `{z | a₂ * z.2.1 + a₄ ≠ 0}`. -/
theorem isNullLagrangianOn_nsTest1Lagrangian (a₁ a₂ a₄ : ℝ) :
    IsNullLagrangianOn (nsTest1Lagrangian a₁ a₂ a₄) {z | a₂ * z.2.1 + a₄ ≠ 0} := by
  by_cases ha₂ : a₂ = 0
  · subst ha₂
    rw [isNullLagrangianOn_iff]
    intro q t hq _
    have hfst : ∀ x s, partialFst (fun p : ℝ × ℝ ↦ (a₁ / a₄) * p.1) (x, s) = a₁ / a₄ :=
      fun _ _ ↦ by rw [partialFst_def]; simp
    have hsnd : ∀ x s, partialSnd (fun p : ℝ × ℝ ↦ (a₁ / a₄) * p.1) (x, s) = 0 :=
      fun _ _ ↦ by simp [partialSnd_def]
    have heq : nsTest1Lagrangian a₁ 0 a₄ = gaugeLagrangian (fun p : ℝ × ℝ ↦ (a₁ / a₄) * p.1) := by
      ext ⟨s, x, v⟩; simp [nsTest1Lagrangian_apply, gaugeLagrangian_apply, hfst, hsnd]; ring
    rw [heq]
    exact eulerLagrangeOp_gaugeLagrangian_eq_zero isOpen_univ
      (contDiff_const.mul contDiff_fst).contDiffOn (hq.differentiableAt two_ne_zero) (mem_univ _)
  · let U : Set (ℝ × ℝ) := {p | a₂ * p.1 + a₄ ≠ 0}
    have hU : IsOpen U := (continuous_const.mul continuous_fst |>.add
      continuous_const).isOpen_preimage {0}ᶜ isOpen_compl_singleton
    have hΦ : ContDiffOn ℝ 2 (logAffineGauge a₁ a₂ a₄) U := by
      have heq : logAffineGauge a₁ a₂ a₄ =
          fun p : ℝ × ℝ ↦ (a₁ / a₂) * Real.log (a₂ * p.1 + a₄) := by
        ext p; rw [logAffineGauge_def, Real.log_abs]
      rw [heq]
      refine contDiffOn_const.mul fun p hp ↦ (Real.contDiffAt_log.2 hp).comp p
        (contDiff_const.mul contDiff_fst |>.add contDiff_const).contDiffAt |>.contDiffWithinAt
    have hΩ : IsOpen {z : ℝ × ℝ × ℝ | a₂ * z.2.1 + a₄ ≠ 0} :=
      (continuous_const.mul (continuous_fst.comp continuous_snd) |>.add
        continuous_const).isOpen_preimage {0}ᶜ isOpen_compl_singleton
    exact (isNullLagrangianOn_congrOn hΩ fun z hz ↦
      gaugeLagrangian_logAffineGauge ha₂ hz).mp (isNullLagrangianOn_gaugeLagrangian hU hΦ)

/-- Non-vacuity witness for `nsTest1Lagrangian`: for `(a₁, a₂, a₄) = (1, 2, 3)` along
`q t = Real.sin t`, the denominator `2 * Real.sin t + 3` stays strictly positive for all `t`,
the Lagrangian is non-zero at `t = 0`, and `eulerLagrangeOp` vanishes at every time `t`. -/
theorem nsTest1Lagrangian_sin_witness :
    nsTest1Lagrangian 1 2 3 (0, Real.sin 0, deriv Real.sin 0) ≠ 0 ∧
      ∀ t : ℝ, eulerLagrangeOp (nsTest1Lagrangian 1 2 3) Real.sin t = 0 := by
  refine ⟨by simp [nsTest1Lagrangian_apply, Real.deriv_sin], fun t ↦ ?_⟩
  have hmem : (t, Real.sin t, deriv Real.sin t) ∈ {z : ℝ × ℝ × ℝ | 2 * z.2.1 + 3 ≠ 0} := by
    have hsin : -1 ≤ Real.sin t := Real.neg_one_le_sin t; change 2 * Real.sin t + 3 ≠ 0; linarith
  have hnull := isNullLagrangianOn_nsTest1Lagrangian 1 2 3
  rw [isNullLagrangianOn_iff] at hnull
  exact hnull Real.sin t Real.contDiff_sin.contDiffAt hmem

end Examples

end Papers.arxiv_2203_04470

end
