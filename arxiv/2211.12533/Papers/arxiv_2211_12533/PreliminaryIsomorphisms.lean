module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Molinarolo, "Existence of
   solutions for a singularly perturbed nonlinear non-autonomous transmission problem",
   arXiv:2211.12533, https://arxiv.org/abs/2211.12533. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12533.Defs
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation

/-!
# Section 4: Preliminary Isomorphism Results

This module formalizes Section 4 (`\label{preliminaryresults}`) of Riccardo Molinarolo,
*Existence of solutions for a singularly perturbed nonlinear non-autonomous transmission problem*
(`arXiv:2211.12533v1`), proving the two Fredholm layer-potential representation isomorphisms on
perforated and inner boundaries.

## Main declarations

* `Papers.arxiv_2211_12533.integral_laplaceFundamentalSolution_frontier_neg`: strict negativity
  `∫_{∂Ωh} S_n dσ < 0` (`Sn<0`).
* `Papers.arxiv_2211_12533.doubleLayerMinusOnCLM`: continuous linear exterior double-layer
  restriction `w^-_{Ωh}[μ]|_{\overline{V}}` onto any bounded open `V ⊆ (closure Ωh)ᶜ`.
* `Papers.arxiv_2211_12533.perforatedHarmonicRepCLE`: Lemma 4.1 (`isolem`), the Banach
  space isomorphism
  `C^{1,α}(∂Ωo) × C^{1,α}_0(∂Ωh) × ℝ ≃L[ℝ] C^{1,α}_{harm}(\overline{Ωo \ \overline{Ωh}})`
  given by `(μo, μh, ξ) ↦ (w^+_{Ωo}[μo] + w^-_{Ωh}[μh] + ρ ξ S_n)|_{\overline{Ω}}` for `ρ ≠ 0`.
* `Papers.arxiv_2211_12533.innerBoundaryRepCLE`: Lemma 4.2 (`isolem2`), the Banach space
  isomorphism `C^{1,α}_0(∂Ωi) × ℝ ≃L[ℝ] C^{1,α}(∂Ωi)` given by
  `(μ, ξ) ↦ (-1/2 I + W_{∂Ωi})[μ] + ξ S_n|_{∂Ωi}`.

## Source correspondence

* `main.tex` (`arXiv:2211.12533v1`, lines 275–385):
  Equation `Sn<0`, Lemma 4.1 (`isolem`), and Lemma 4.2 (`isolem2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12533

open Filter HolderPotential InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

section HelpersAndExteriorRestriction

/-- Equation `\eqref{Sn<0}` of Section 4: for a bounded `C^{1,α}` transmission domain pair,
the surface integral of the fundamental solution `S_n` over `∂Ωi` is strictly negative. -/
theorem integral_laplaceFundamentalSolution_frontier_neg {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi) :
    ∫ x, laplaceFundamentalSolution n x ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωi) < 0 :=
  integral_laplaceFundamentalSolution_neg hdom.hn hdom.hΩi.isBoundedLipschitzDomain
    ⟨0, hdom.h0_mem_Ωi⟩ hdom.h0_notMem_frontier_Ωi

theorem boundaryIntegral_laplaceFundamentalSolution_neg {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi) :
    boundaryIntegralCLM hdom.hfin_i
      (laplaceFundamentalSolutionBoundaryC1Holder hdom.hΩi hdom.h0_notMem_frontier_Ωi) < 0 := by
  rw [boundaryIntegralCLM_eq_integral_of_eqOn hdom.hfin_i _
    (g := laplaceFundamentalSolution n) fun z ↦
      (laplaceFundamentalSolutionBoundaryC1Holder_apply hdom.hΩi
        hdom.h0_notMem_frontier_Ωi z).symm]
  exact integral_laplaceFundamentalSolution_frontier_neg hdom

private lemma boundaryIntegral_const_eq_zero_imp {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {u : BoundaryC1HolderZero α Ω} {c : ℝ}
    (hc : ∀ z : frontier Ω, u z = c) : u = 0 := by
  have hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤ :=
    TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
      hΩ.isBoundedLipschitzDomain
  have hpos : 0 < TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) :=
    TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
      hΩ.isBoundedLipschitzDomain hΩ.nonempty
  have hint0 : ∫ _, c ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) = 0 :=
    (u.integral_eq_zero_of_eqOn (g := fun _ ↦ c) fun z ↦ (hc z).symm)
  rw [integral_const, smul_eq_mul, Measure.real_def] at hint0
  have hmeas_pos : 0 < (TauCeti.PDE.euclideanSurfaceMeasure Ω univ).toReal := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
    rw [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet,
      inter_self] at hpos hfin
    exact ENNReal.toReal_pos hpos.ne' hfin.ne
  have hc0 : c = 0 := (mul_eq_zero.mp hint0).resolve_left hmeas_pos.ne'
  ext z
  rw [hc z, hc0, BoundaryC1HolderZero.zero_apply]

private def cleOfEquivAddCompact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (K : E →L[ℝ] F) (hK : IsCompactOperator K)
    (hinj : ∀ x : E, (e.toContinuousLinearMap + K) x = 0 → x = 0) : E ≃L[ℝ] F :=
  let T : E →L[ℝ] F := e.toContinuousLinearMap + K
  let K₀ : E →L[ℝ] E := e.symm.toContinuousLinearMap.comp K
  let I_K : E →L[ℝ] E := 1 + K₀
  have hK₀ : IsCompactOperator K₀ := hK.clm_comp e.symm.toContinuousLinearMap
  have hcomp : e.symm.toContinuousLinearMap.comp T = I_K := by
    ext x
    simp [T, K₀, I_K, ContinuousLinearMap.one_def]
  have hfred : I_K.IsFredholm := TauCeti.isFredholm_one_add hK₀
  have hind : I_K.index = 0 := ContinuousLinearMap.index_one_add_eq_zero hK₀
  have hinj₀ : Function.Injective I_K :=
    (injective_iff_map_eq_zero _).mpr fun x hx ↦
      hinj x (e.symm.injective (by
        rw [map_zero]
        change (e.symm.toContinuousLinearMap.comp T) x = 0
        rwa [hcomp]))
  have hinv : I_K.IsInvertible :=
    hfred.isInvertible_of_injective_of_index_eq_zero hinj₀ hind
  ContinuousLinearEquiv.equivOfInverse T (I_K.inverse.comp e.symm.toContinuousLinearMap)
    (fun x ↦ by
      change I_K.inverse ((e.symm.toContinuousLinearMap.comp T) x) = x
      rw [hcomp]
      exact hinv.inverse_apply_self x)
    (fun y ↦ e.symm.injective (by
      change (e.symm.toContinuousLinearMap.comp T) (I_K.inverse (e.symm y)) = e.symm y
      rw [hcomp]
      exact hinv.self_apply_inverse (e.symm y)))

private lemma cleOfEquivAddCompact_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (K : E →L[ℝ] F) (hK : IsCompactOperator K)
    (hinj : ∀ x : E, (e.toContinuousLinearMap + K) x = 0 → x = 0) (x : E) :
    cleOfEquivAddCompact e K hK hinj x = e x + K x := by
  dsimp only [cleOfEquivAddCompact]
  rw [ContinuousLinearEquiv.equivOfInverse_apply]
  rfl

private lemma exists_enclosing_ball_of_bounded {n : ℕ}
    {V Ωh : Set (EuclideanSpace ℝ (Fin n))}
    (hV_bdd : Bornology.IsBounded V) (hΩh_bdd : Bornology.IsBounded Ωh) :
    ∃ R : ℝ, 0 < R ∧ closure V ⊆ Metric.ball 0 R ∧ closure Ωh ⊆ Metric.ball 0 R := by
  obtain ⟨R₁, hR₁⟩ := hV_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨R₂, hR₂⟩ := hΩh_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max (max R₁ R₂) 0 + 1
  have hR : 0 < R := by positivity
  refine ⟨R, hR, ?_, ?_⟩
  · refine (closure_minimal hR₁ isClosed_closedBall).trans fun x hx ↦ mem_ball_zero_iff.mpr ?_
    have hx1 := mem_closedBall_zero_iff.mp hx
    linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) 0]
  · refine (closure_minimal hR₂ isClosed_closedBall).trans fun x hx ↦ mem_ball_zero_iff.mpr ?_
    have hx2 := mem_closedBall_zero_iff.mp hx
    linarith [le_max_right R₁ R₂, le_max_left (max R₁ R₂) 0]

private lemma two_le_of_three_le {n : ℕ} (hn : 3 ≤ n) : 2 ≤ n := by omega

private lemma subset_sdiff_closure_of_compl {n : ℕ} {V Ωh : Set (EuclideanSpace ℝ (Fin n))}
    {R : ℝ} (hclV : closure V ⊆ Metric.ball 0 R) (hV_sub : V ⊆ (closure Ωh)ᶜ) :
    V ⊆ Metric.ball 0 R \ closure Ωh :=
  fun _ hx ↦ ⟨hclV (subset_closure hx), hV_sub hx⟩

/-- Continuous linear restriction `w^-_{Ωh}[μ]|_{\overline{V}}` of the exterior double-layer
potential onto any bounded open set `V ⊆ (closure Ωh)ᶜ`. -/
def doubleLayerMinusOnCLM {n : ℕ} {α : ℝ≥0} {V Ωh : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωh)
    (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hV_sub : V ⊆ (closure Ωh)ᶜ) :
    BoundaryC1Holder α Ωh →L[ℝ] HarmonicClosureC1Holder α V :=
  let hball := exists_enclosing_ball_of_bounded hV_bdd hΩh.isBounded
  let hR := hball.choose_spec.1
  let hclV := hball.choose_spec.2.1
  let hclΩ := hball.choose_spec.2.2
  let hΩsh := isBoundedCkHolderDomain_sdiff_closure
    (TauCeti.PDE.isBoundedCkHolderDomain_ball (two_le_of_three_le hn) le_rfl hα₀.le hα₁.le hR 0)
    hΩh hclΩ
  (HarmonicClosureC1Holder.restrictCLM hV (subset_sdiff_closure_of_compl hclV hV_sub)).comp
    (doubleLayerMinusShellCLM hn hα₀ hα₁ hΩh hR hclΩ hΩsh)

theorem toClosureC1Holder_restrictCLM_eq {n : ℕ} {α : ℝ≥0}
    {V U : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hVU : V ⊆ U)
    (u : HarmonicClosureC1Holder α U) :
    (HarmonicClosureC1Holder.restrictCLM hV hVU u).toClosureC1Holder =
      ClosureC1Holder.restrictCLM hV hVU u.toClosureC1Holder := by
  apply ClosureC1Holder.ext; intro z
  rw [HarmonicClosureC1Holder.toClosureC1Holder_apply, ClosureC1Holder.restrictCLM_apply,
    ← HarmonicClosureC1Holder.toClosureC1Holder_apply]
  exact HarmonicClosureC1Holder.restrictCLM_apply hV hVU u z

theorem harmonicRestrictCLM_apply_eucl {n : ℕ} {α : ℝ≥0}
    {V U : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hVU : V ⊆ U)
    (u : HarmonicClosureC1Holder α U) (z : closure V) :
    HarmonicClosureC1Holder.restrictCLM hV hVU u z = u ⟨z.1, closure_mono hVU z.2⟩ :=
  HarmonicClosureC1Holder.restrictCLM_apply hV hVU u z

theorem gradHolder_harmonicRestrictCLM_apply {n : ℕ} {α : ℝ≥0}
    {V U : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hVU : V ⊆ U)
    (u : HarmonicClosureC1Holder α U) (z : closure V) :
    (HarmonicClosureC1Holder.restrictCLM hV hVU u).gradHolder z =
      u.gradHolder ⟨z.1, closure_mono hVU z.2⟩ := by
  rw [HarmonicClosureC1Holder.gradHolder_eq, toClosureC1Holder_restrictCLM_eq,
    ClosureC1Holder.gradHolder_restrictCLM_apply, HarmonicClosureC1Holder.gradHolder_eq]

theorem doubleLayerMinusOnCLM_apply_of_compl_closure {n : ℕ} {α : ℝ≥0}
    {V Ωh : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωh)
    (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hV_sub : V ⊆ (closure Ωh)ᶜ)
    (μ : BoundaryC1Holder α Ωh) {z : closure V} (hz : z.1 ∈ (closure Ωh)ᶜ) :
    doubleLayerMinusOnCLM hn hα₀ hα₁ hΩh hV hV_bdd hV_sub μ z =
      doubleLayerPotential (by omega) Ωh (extFrontierFun Ωh fun w ↦ μ w) z.1 := by
  dsimp only [doubleLayerMinusOnCLM]
  rw [ContinuousLinearMap.comp_apply, harmonicRestrictCLM_apply_eucl]
  exact doubleLayerMinusShellCLM_apply_of_compl_closure hn hα₀ hα₁ hΩh _ _ _ μ hz

theorem doubleLayerMinusOnCLM_apply_of_frontier {n : ℕ} {α : ℝ≥0}
    {V Ωh : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωh)
    (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hV_sub : V ⊆ (closure Ωh)ᶜ)
    (μ : BoundaryC1Holder α Ωh) {z : closure V} (hz : z.1 ∈ frontier Ωh) :
    doubleLayerMinusOnCLM hn hα₀ hα₁ hΩh hV hV_bdd hV_sub μ z =
      -(2 : ℝ)⁻¹ * μ ⟨z.1, hz⟩ + doubleLayerBoundaryCLM hn hα₀ hα₁ hΩh μ ⟨z.1, hz⟩ := by
  dsimp only [doubleLayerMinusOnCLM]
  rw [ContinuousLinearMap.comp_apply, harmonicRestrictCLM_apply_eucl]
  exact doubleLayerMinusShellCLM_apply_of_frontier hn hα₀ hα₁ hΩh _ _ _ μ hz

theorem gradHolder_doubleLayerMinusOnCLM_normal {n : ℕ} {α : ℝ≥0}
    {V Ωh : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωh)
    (hV : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hV_sub : V ⊆ (closure Ωh)ᶜ)
    (μ : BoundaryC1Holder α Ωh) (z : frontier Ωh) (hzV : z.1 ∈ closure V) :
    (doubleLayerMinusOnCLM hn hα₀ hα₁ hΩh hV hV_bdd hV_sub μ).gradHolder ⟨z.1, hzV⟩
        (TauCeti.PDE.c1OutwardNormal (by omega : 0 < n) Ωh z.1) =
      HarmonicClosureC1Holder.normalDerivCLM hΩh (doubleLayerPlusCLM hn hα₀ hα₁ hΩh μ) z := by
  let hball := exists_enclosing_ball_of_bounded hV_bdd hΩh.isBounded
  let R := hball.choose
  let hR := hball.choose_spec.1
  let hclV := hball.choose_spec.2.1
  let hclΩ := hball.choose_spec.2.2
  let hΩsh := isBoundedCkHolderDomain_sdiff_closure
    (TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega : 2 ≤ n) le_rfl hα₀.le hα₁.le hR 0)
    hΩh hclΩ
  have hsub_sh : V ⊆ Metric.ball 0 R \ closure Ωh :=
    fun x hx ↦ ⟨hclV (subset_closure hx), hV_sub hx⟩
  let wM := doubleLayerMinusShellCLM hn hα₀ hα₁ hΩh hR hclΩ hΩsh μ
  have hz_sh_fr : z.1 ∈ frontier (Metric.ball 0 R \ closure Ωh) :=
    (frontier_sdiff_closure_of_isC1Domain (TauCeti.PDE.isC1Domain_ball (by omega) 0 hR)
      (isC1Domain_of_isBoundedCkHolderDomain hΩh) hclΩ).symm ▸ Set.mem_union_right _ z.2
  have hgrad : (doubleLayerMinusOnCLM hn hα₀ hα₁ hΩh hV hV_bdd hV_sub μ).gradHolder ⟨z.1, hzV⟩ =
      wM.gradHolder ⟨z.1, frontier_subset_closure hz_sh_fr⟩ := by
    dsimp only [doubleLayerMinusOnCLM]
    rw [ContinuousLinearMap.comp_apply]
    exact gradHolder_harmonicRestrictCLM_apply hV hsub_sh wM ⟨z.1, hzV⟩
  have hnorm_neg : TauCeti.PDE.c1OutwardNormal (by omega : 0 < n)
        (Metric.ball 0 R \ closure Ωh) z.1 =
      -TauCeti.PDE.c1OutwardNormal (by omega : 0 < n) Ωh z.1 :=
    c1OutwardNormal_sdiff_closure_inner (TauCeti.PDE.isC1Domain_ball (by omega) 0 hR)
      (isC1Domain_of_isBoundedCkHolderDomain hΩh) hclΩ z.2
  have hjump := normalDeriv_doubleLayerPlus_add_doubleLayerMinusShell hn hα₀ hα₁ hΩh hR hclΩ
    hΩsh μ z
  change HarmonicClosureC1Holder.normalDerivCLM hΩh (doubleLayerPlusCLM hn hα₀ hα₁ hΩh μ) z +
      HarmonicClosureC1Holder.normalDerivCLM hΩsh wM ⟨z.1, hz_sh_fr⟩ = 0 at hjump
  rw [HarmonicClosureC1Holder.normalDerivCLM_apply hΩsh, hnorm_neg, map_neg] at hjump
  rw [hgrad]
  linarith

/-- Outward-to-`Ωh` normal derivative `ν_{Ωh} · ∇ w^-_{Ωh}[μ]` on `∂Ωh`, defined from the
exterior shell extension `doubleLayerMinusShellCLM` with `-ν_{B_R \ \overline{Ωh}} = ν_{Ωh}`. -/
def doubleLayerMinusNormalDerivCLM {n : ℕ} {α : ℝ≥0} {Ωh : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωh) :
    BoundaryC1Holder α Ωh →L[ℝ] TauCeti.HolderSpace α (frontier Ωh) ℝ :=
  let hball := exists_enclosing_ball_of_bounded hΩh.isBounded hΩh.isBounded
  let R := hball.choose
  have hR := hball.choose_spec.1
  have hclΩ := hball.choose_spec.2.1
  have hΩsh := isBoundedCkHolderDomain_sdiff_closure
    (TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega : 2 ≤ n) le_rfl hα₀.le hα₁.le hR 0)
    hΩh hclΩ
  have hsub_fr : frontier Ωh ⊆ frontier (Metric.ball 0 R \ closure Ωh) := fun _ hx ↦
    (frontier_sdiff_closure_of_isC1Domain (TauCeti.PDE.isC1Domain_ball (by omega) 0 hR)
      (isC1Domain_of_isBoundedCkHolderDomain hΩh) hclΩ).symm ▸ Set.mem_union_right _ hx
  have lipInc : LipschitzWith 1 (Set.inclusion hsub_fr) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      change dist a.1 b.1 ≤ 1 * dist a.1 b.1
      rw [one_mul]
  Neg.neg ((TauCeti.HolderSpace.compLipschitzL (Set.inclusion hsub_fr) lipInc).comp
    ((HarmonicClosureC1Holder.normalDerivCLM hΩsh).comp
      (doubleLayerMinusShellCLM hn hα₀ hα₁ hΩh hR hclΩ hΩsh)))

/-- By Theorem 3.4(vi), the exterior normal derivative `ν_{Ωh} · ∇ w^-_{Ωh}[μ]` equals the
interior normal derivative `ν_{Ωh} · ∇ w^+_{Ωh}[μ]`. -/
theorem doubleLayerMinusNormalDerivCLM_eq_normalDeriv_plus {n : ℕ} {α : ℝ≥0}
    {Ωh : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωh) :
    doubleLayerMinusNormalDerivCLM hn hα₀ hα₁ hΩh =
      (HarmonicClosureC1Holder.normalDerivCLM hΩh).comp
        (doubleLayerPlusCLM hn hα₀ hα₁ hΩh) := by
  let hball := exists_enclosing_ball_of_bounded hΩh.isBounded hΩh.isBounded
  let R := hball.choose
  have hR := hball.choose_spec.1
  have hclΩ := hball.choose_spec.2.1
  have hΩsh := isBoundedCkHolderDomain_sdiff_closure
    (TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega : 2 ≤ n) le_rfl hα₀.le hα₁.le hR 0)
    hΩh hclΩ
  ext μ z
  dsimp only [doubleLayerMinusNormalDerivCLM]
  simp only [_root_.neg_apply, ContinuousLinearMap.comp_apply,
    TauCeti.HolderSpace.neg_apply, TauCeti.HolderSpace.compLipschitzL_apply]
  have hjump := normalDeriv_doubleLayerPlus_add_doubleLayerMinusShell hn hα₀ hα₁ hΩh hR hclΩ
    hΩsh μ z
  linarith

theorem doubleLayerMinusNormalDerivCLM_apply {n : ℕ} {α : ℝ≥0}
    {Ωh : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωh)
    (μ : BoundaryC1Holder α Ωh) (z : frontier Ωh) :
    doubleLayerMinusNormalDerivCLM hn hα₀ hα₁ hΩh μ z =
      HarmonicClosureC1Holder.normalDerivCLM hΩh (doubleLayerPlusCLM hn hα₀ hα₁ hΩh μ) z := by
  rw [doubleLayerMinusNormalDerivCLM_eq_normalDeriv_plus, ContinuousLinearMap.comp_apply]

end HelpersAndExteriorRestriction

section Lemma4_1_and_4_2

/-- Mean-zero plus fundamental-solution splitting isomorphism
`(μ, ξ) ↦ -1/2 μ + ρ ξ S_n|_{∂Ωh}` from `C^{1,α}_0(∂Ωh) × ℝ` to `C^{1,α}(∂Ωh)` (`ρ ≠ 0`). -/
private def meanZeroSnSplitCLE {n : ℕ} {α : ℝ≥0}
    {Ωo Ωh : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωh)
    {ρ : ℝ} (hρ : ρ ≠ 0) :
    (BoundaryC1HolderZero α Ωh × ℝ) ≃L[ℝ] BoundaryC1Holder α Ωh :=
  let SnB := laplaceFundamentalSolutionBoundaryC1Holder hdom.hΩi hdom.h0_notMem_frontier_Ωi
  let IS : ℝ := boundaryIntegralCLM hdom.hfin_i SnB
  have hIS_ne : IS ≠ 0 := (boundaryIntegral_laplaceFundamentalSolution_neg hdom).ne
  let fwd : (BoundaryC1HolderZero α Ωh × ℝ) →L[ℝ] BoundaryC1Holder α Ωh :=
    (-(2 : ℝ)⁻¹ • BoundaryC1HolderZero.toBoundaryC1HolderCLM).comp
        (ContinuousLinearMap.fst ℝ (BoundaryC1HolderZero α Ωh) ℝ) +
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ρ • SnB)).comp
        (ContinuousLinearMap.snd ℝ (BoundaryC1HolderZero α Ωh) ℝ))
  let intCLM : BoundaryC1Holder α Ωh →L[ℝ] ℝ := boundaryIntegralCLM hdom.hfin_i
  let projCLM : BoundaryC1Holder α Ωh →L[ℝ] BoundaryC1Holder α Ωh :=
    (-2 : ℝ) • (ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ωh) -
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (IS⁻¹ • SnB)).comp intCLM)
  have hproj_int : ∀ φ : BoundaryC1Holder α Ωh, intCLM (projCLM φ) = 0 := fun φ ↦ by
    dsimp only [projCLM, IS]
    simp only [_root_.smul_apply, _root_.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      map_smul, map_sub, smul_eq_mul]
    have hmul : intCLM φ * (IS⁻¹ * intCLM SnB) = intCLM φ := by
      change intCLM φ * (IS⁻¹ * IS) = intCLM φ
      rw [inv_mul_cancel₀ hIS_ne, mul_one]
    rw [hmul, sub_self, mul_zero]
  let invZeroCLM : BoundaryC1Holder α Ωh →L[ℝ] BoundaryC1HolderZero α Ωh :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦ BoundaryC1HolderZero.mkOfIntegralZero hdom.hfin_i (projCLM φ)
          (hproj_int φ)
        map_add' := fun φ ψ ↦ by
          apply BoundaryC1HolderZero.toBoundaryC1Holder_injective
          simp [map_add]
        map_smul' := fun c φ ↦ by
          apply BoundaryC1HolderZero.toBoundaryC1Holder_injective
          simp [map_smul] }
      ‖projCLM‖ fun φ ↦ by
        rw [BoundaryC1HolderZero.norm_def]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [BoundaryC1HolderZero.toBoundaryC1Holder_mkOfIntegralZero]
        exact projCLM.le_opNorm φ
  let invXiCLM : BoundaryC1Holder α Ωh →L[ℝ] ℝ := ((ρ * IS)⁻¹ : ℝ) • intCLM
  let bwd : BoundaryC1Holder α Ωh →L[ℝ] (BoundaryC1HolderZero α Ωh × ℝ) :=
    invZeroCLM.prod invXiCLM
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun ⟨μ, ξ⟩ ↦ by
      have hint_μ : intCLM μ.toBoundaryC1Holder = 0 :=
        BoundaryC1HolderZero.boundaryIntegralCLM_toBoundaryC1Holder hdom.hfin_i μ
      have hint_fwd : intCLM (fwd (μ, ξ)) = ξ * ρ * IS := by
        dsimp only [fwd, IS]
        simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
          _root_.smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply,
          map_add, map_smul, hint_μ, smul_eq_mul]
        ring
      have hxi : invXiCLM (fwd (μ, ξ)) = ξ := by
        dsimp only [invXiCLM]
        rw [_root_.smul_apply, smul_eq_mul, hint_fwd]
        field_simp [hρ, hIS_ne]
      refine Prod.ext ?_ hxi
      apply BoundaryC1HolderZero.toBoundaryC1Holder_injective
      dsimp only [bwd, invZeroCLM]
      rw [ContinuousLinearMap.prod_apply, LinearMap.mkContinuous_apply]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [BoundaryC1HolderZero.toBoundaryC1Holder_mkOfIntegralZero]
      dsimp only [projCLM]
      ext z
      simp only [_root_.smul_apply, _root_.sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        BoundaryC1Holder.sub_apply, BoundaryC1Holder.smul_apply, hint_fwd, smul_eq_mul]
      dsimp only [fwd]
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
        _root_.smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply,
        BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply, smul_eq_mul]
      field_simp [hIS_ne]
      ring)
    (fun φ ↦ by
      dsimp only [fwd, bwd, invZeroCLM, invXiCLM, projCLM]
      ext z
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
        _root_.smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
        _root_.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply,
        BoundaryC1HolderZero.toBoundaryC1Holder_mkOfIntegralZero,
        BoundaryC1Holder.add_apply, BoundaryC1Holder.sub_apply, BoundaryC1Holder.smul_apply,
        smul_eq_mul]
      field_simp [hρ, hIS_ne]
      ring)

private lemma meanZeroSnSplitCLE_apply {n : ℕ} {α : ℝ≥0}
    {Ωo Ωh : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωh)
    {ρ : ℝ} (hρ : ρ ≠ 0) (p : BoundaryC1HolderZero α Ωh × ℝ) :
    meanZeroSnSplitCLE hdom hρ p =
      -(2 : ℝ)⁻¹ • p.1.toBoundaryC1Holder +
        (p.2 * ρ) •
          laplaceFundamentalSolutionBoundaryC1Holder hdom.hΩi hdom.h0_notMem_frontier_Ωi := by
  dsimp only [meanZeroSnSplitCLE]
  rw [ContinuousLinearEquiv.equivOfInverse_apply]
  ext z
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    _root_.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply,
    BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply,
    smul_eq_mul]
  ring

/-- Operator of Lemma 4.2 (`\label{isolem2}`):
`J(μ, ξ) = (-1/2 I + W_{∂Ωi})[μ] + ξ S_n|_{∂Ωi}`. -/
def innerBoundaryRepCLM {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωi) :
    (BoundaryC1HolderZero α Ωi × ℝ) →L[ℝ] BoundaryC1Holder α Ωi :=
  ((-(2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ωi) +
      doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi).comp
    BoundaryC1HolderZero.toBoundaryC1HolderCLM).comp
      (ContinuousLinearMap.fst ℝ (BoundaryC1HolderZero α Ωi) ℝ) +
  (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (laplaceFundamentalSolutionBoundaryC1Holder hdom.hΩi hdom.h0_notMem_frontier_Ωi)).comp
    (ContinuousLinearMap.snd ℝ (BoundaryC1HolderZero α Ωi) ℝ)

@[simp]
theorem innerBoundaryRepCLM_apply {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωi) (μ : BoundaryC1HolderZero α Ωi) (ξ : ℝ)
    (z : frontier Ωi) :
    innerBoundaryRepCLM hdom (μ, ξ) z =
      -(2 : ℝ)⁻¹ * μ z + doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
        μ.toBoundaryC1Holder z + ξ * laplaceFundamentalSolution n z.1 := by
  dsimp only [innerBoundaryRepCLM]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply, BoundaryC1HolderZero.toBoundaryC1Holder_apply,
    BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply,
    laplaceFundamentalSolutionBoundaryC1Holder_apply, smul_eq_mul]

private lemma doubleLayerPotential_mul_rpow_tendsto_zero {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi)
    (μ : BoundaryC1Holder α Ωi) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) - 2) * unitSphereArea n * ‖x‖ ^ ((n : ℝ) - 2) *
        doubleLayerPotential hdom.hn_pos Ωi (extFrontierFun Ωi fun w ↦ μ w) x)
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
  have hw_harm := doubleLayer_isHarmonicAtInfinity hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi μ
  obtain ⟨R₀, hR₀⟩ := hdom.hΩi.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := 2 * (max R₀ 0 + 1)
  have hR_pos : 0 < R := by positivity
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ωi) := by
    refine ⟨?_⟩
    rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
    have hf := hdom.hfin_i
    rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ωi isClosed_frontier.measurableSet,
      inter_self] at hf
  let area : ℝ := (TauCeti.PDE.euclideanSurfaceMeasure Ωi).real univ
  let cn : ℝ := ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  let C : ℝ := ((n : ℝ) - 2) * unitSphereArea n * (cn * (2 : ℝ) ^ ((n : ℝ) - 1) * ‖μ‖ * area)
  have hC_nn : 0 ≤ C := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hdom.hn
    have hs := (unitSphereArea_pos (by have := hdom.hn; omega : 1 ≤ n)).le
    have hvol := (TauCeti.volume_real_unitBall_pos n).le
    have hcn : 0 ≤ cn := inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) hvol)
    exact mul_nonneg (mul_nonneg (by linarith) hs)
      (mul_nonneg (mul_nonneg (mul_nonneg hcn (by positivity)) (norm_nonneg μ))
        MeasureTheory.measureReal_nonneg)
  have hrpow : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ C * ‖x‖ ^ (-1 : ℝ))
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop zero_lt_one).comp
      (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin n)))
    have h2 : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ C * ((fun r : ℝ ↦ r ^ (-1 : ℝ)) ∘ norm) x)
        (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
      simpa only [mul_zero] using h1.const_mul C
    exact h2.congr fun _ ↦ rfl
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hrpow (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [(tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin n))).eventually
    (eventually_ge_atTop R)] with x hx
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR_pos hx
  have hbd_int : ∀ᵐ y ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωi),
      ‖fderiv ℝ (laplaceFundamentalSolution n) (x - y)
          (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi y) *
          extFrontierFun Ωi (fun w ↦ μ w) y‖ ≤
        cn * (2 : ℝ) ^ ((n : ℝ) - 1) * ‖x‖ ^ (1 - (n : ℝ)) * ‖μ‖ := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    have hyR₀ : ‖y‖ ≤ R₀ :=
      mem_closedBall_zero_iff.mp
        (closure_minimal hR₀ isClosed_closedBall (frontier_subset_closure hy))
    have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by
      have htri := norm_sub_norm_le x y
      have h2 : 2 * ‖y‖ ≤ ‖x‖ := by
        calc
          2 * ‖y‖ ≤ 2 * (max R₀ 0 + 1) := by gcongr; linarith [le_max_left R₀ 0]
          _ ≤ ‖x‖ := hx
      linarith
    have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (half_pos hx_pos) hxy_ge
    have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp hxy_pos
    have hnorm_ν : ‖TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi y‖ = 1 :=
      TauCeti.PDE.norm_c1OutwardNormal hdom.hC1i hy
    have hfd_le : ‖fderiv ℝ (laplaceFundamentalSolution n) (x - y)
          (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi y)‖ ≤
        cn * (2 : ℝ) ^ ((n : ℝ) - 1) * ‖x‖ ^ (1 - (n : ℝ)) := by
      have hop := (fderiv ℝ (laplaceFundamentalSolution n) (x - y)).le_opNorm
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωi y)
      rw [hnorm_ν, mul_one, norm_fderiv_laplaceFundamentalSolution hdom.hn_ne_two hxy_ne] at hop
      refine hop.trans ?_
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hdom.hn
      have hrp : ‖x - y‖ ^ (1 - (n : ℝ)) ≤ (‖x‖ / 2) ^ (1 - (n : ℝ)) := by
        rw [show (1 : ℝ) - n = -((n : ℝ) - 1) by ring, Real.rpow_neg hxy_pos.le,
          Real.rpow_neg (half_pos hx_pos).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hx_pos) _)
          (Real.rpow_le_rpow (half_pos hx_pos).le hxy_ge (by linarith))
      have hdiv_rpow : (‖x‖ / 2) ^ (1 - (n : ℝ)) =
          (2 : ℝ) ^ ((n : ℝ) - 1) * ‖x‖ ^ (1 - (n : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by positivity),
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
          show -((1 : ℝ) - n) = (n : ℝ) - 1 by ring, mul_comm]
      have hcn_nn : 0 ≤ cn := inv_nonneg.mpr
        (mul_nonneg (Nat.cast_nonneg n) (TauCeti.volume_real_unitBall_pos n).le)
      dsimp only [cn] at hcn_nn ⊢
      calc
        cn * ‖x - y‖ ^ (1 - (n : ℝ)) ≤ cn * (‖x‖ / 2) ^ (1 - (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hrp hcn_nn
        _ = cn * (2 : ℝ) ^ ((n : ℝ) - 1) * ‖x‖ ^ (1 - (n : ℝ)) := by rw [hdiv_rpow]; ring
    rw [norm_mul, extFrontierFun_of_mem _ hy]
    exact mul_le_mul hfd_le (μ.norm_apply_le ⟨y, hy⟩) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n)
        (TauCeti.volume_real_unitBall_pos n).le)) (by positivity))
        (Real.rpow_nonneg hx_pos.le _))
  have hint_le : ‖doubleLayerPotential hdom.hn_pos Ωi (extFrontierFun Ωi fun w ↦ μ w) x‖ ≤
      (cn * (2 : ℝ) ^ ((n : ℝ) - 1) * ‖x‖ ^ (1 - (n : ℝ)) * ‖μ‖) * area := by
    rw [doubleLayerPotential_def, norm_neg]
    exact MeasureTheory.norm_integral_le_of_norm_le_const hbd_int
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hdom.hn
  have hs_nn := (unitSphereArea_pos (by have := hdom.hn; omega : 1 ≤ n)).le
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) hs_nn) (Real.rpow_nonneg hx_pos.le _)),
    ← Real.norm_eq_abs]
  have hrp_prod : ‖x‖ ^ ((n : ℝ) - 2) * ‖x‖ ^ (1 - (n : ℝ)) = ‖x‖ ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hx_pos, show (n : ℝ) - 2 + (1 - (n : ℝ)) = -1 by ring]
  calc
    ((n : ℝ) - 2) * unitSphereArea n * ‖x‖ ^ ((n : ℝ) - 2) *
        ‖doubleLayerPotential hdom.hn_pos Ωi (extFrontierFun Ωi fun w ↦ μ w) x‖
      ≤ ((n : ℝ) - 2) * unitSphereArea n * ‖x‖ ^ ((n : ℝ) - 2) *
          ((cn * (2 : ℝ) ^ ((n : ℝ) - 1) * ‖x‖ ^ (1 - (n : ℝ)) * ‖μ‖) * area) :=
        mul_le_mul_of_nonneg_left hint_le
          (mul_nonneg (mul_nonneg (by linarith) hs_nn) (Real.rpow_nonneg hx_pos.le _))
    _ = C * (‖x‖ ^ ((n : ℝ) - 2) * ‖x‖ ^ (1 - (n : ℝ))) := by dsimp only [C]; ring
    _ = C * ‖x‖ ^ (-1 : ℝ) := by rw [hrp_prod]

private def innerBoundaryCompactCLM {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi) :
    (BoundaryC1HolderZero α Ωi × ℝ) →L[ℝ] BoundaryC1Holder α Ωi :=
  ((doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi).comp
    BoundaryC1HolderZero.toBoundaryC1HolderCLM).comp
      (ContinuousLinearMap.fst ℝ (BoundaryC1HolderZero α Ωi) ℝ)

private lemma isCompactOperator_innerBoundaryCompactCLM {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi) :
    IsCompactOperator (innerBoundaryCompactCLM hdom) :=
  ((isCompactOperator_doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi).comp_clm
    BoundaryC1HolderZero.toBoundaryC1HolderCLM).comp_clm _

private lemma innerBoundarySplit_add_compact_eq {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi) :
    (meanZeroSnSplitCLE hdom one_ne_zero).toContinuousLinearMap +
        innerBoundaryCompactCLM hdom =
      innerBoundaryRepCLM hdom := by
  apply ContinuousLinearMap.ext
  rintro ⟨μ, ξ⟩
  ext z
  rw [_root_.add_apply, ContinuousLinearEquiv.coe_coe, BoundaryC1Holder.add_apply,
    meanZeroSnSplitCLE_apply hdom one_ne_zero (μ, ξ), innerBoundaryRepCLM_apply]
  dsimp only [innerBoundaryCompactCLM]
  simp only [mul_one, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply, BoundaryC1Holder.add_apply,
    BoundaryC1Holder.smul_apply,
    BoundaryC1HolderZero.toBoundaryC1Holder_apply,
    laplaceFundamentalSolutionBoundaryC1Holder_apply, smul_eq_mul]
  ring

private lemma innerBoundaryRep_injective {n : ℕ} {α : ℝ≥0}
    {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωi) :
    ∀ x : BoundaryC1HolderZero α Ωi × ℝ,
      ((meanZeroSnSplitCLE hdom one_ne_zero).toContinuousLinearMap +
        innerBoundaryCompactCLM hdom) x = 0 → x = 0 := by
  rintro ⟨μ, ξ⟩ hker
  rw [innerBoundarySplit_add_compact_eq hdom] at hker
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hdom.hn_pos
  obtain ⟨R₀, hR₀⟩ := hdom.hΩi.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 0 + 1
  have hR : 0 < R := by positivity
  have hclR : closure Ωi ⊆ Metric.ball 0 R :=
    (closure_minimal hR₀ isClosed_closedBall).trans fun x hx ↦
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt
        (by linarith [le_max_left R₀ 0]))
  have hΩsh := isBoundedCkHolderDomain_sdiff_closure
    (TauCeti.PDE.isBoundedCkHolderDomain_ball (by have := hdom.hn; omega : 2 ≤ n) le_rfl
      hdom.hα₀.le hdom.hα₁.le hR 0) hdom.hΩi hclR
  let wM := doubleLayerMinusShellCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hR hclR hΩsh
    μ.toBoundaryC1Holder
  let uExt : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ by
    classical
    exact if x ∈ (closure Ωi)ᶜ then
      doubleLayerPotential hdom.hn_pos Ωi (extFrontierFun Ωi fun w ↦ μ.toBoundaryC1Holder w) x
    else wM.toClosureC1Holder.extZero x
  have huExt_compl : ∀ x ∈ (closure Ωi)ᶜ, uExt x =
      doubleLayerPotential hdom.hn_pos Ωi (extFrontierFun Ωi fun w ↦ μ.toBoundaryC1Holder w) x :=
    fun x hx ↦ by dsimp only [uExt]; classical exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have huExt_harm : HarmonicOnNhd uExt (closure Ωi)ᶜ := fun x hx ↦
    (harmonicAt_congr_nhds (Filter.eventuallyEq_of_mem
      (isClosed_closure.isOpen_compl.mem_nhds hx) huExt_compl)).mpr
      (doubleLayer_harmonicOnNhd hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi μ.toBoundaryC1Holder x
        fun hfr ↦ hx (frontier_subset_closure hfr))
  have huExt_inf : IsHarmonicAtInfinity uExt := by
    obtain ⟨v, hv_harm, hv_eq⟩ :=
      isHarmonicAtInfinity_iff.mp (doubleLayer_isHarmonicAtInfinity hdom.hn hdom.hα₀ hdom.hα₁
        hdom.hΩi μ.toBoundaryC1Holder)
    refine isHarmonicAtInfinity_iff.mpr ⟨v, hv_harm, ?_⟩
    filter_upwards [hv_eq, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (inv_pos.mpr hR)),
      self_mem_nhdsWithin] with y hyv hyb hy_ne
    have hy0 : y ≠ 0 := mem_compl_singleton_iff.mp hy_ne
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hR_lt : R < ‖(‖y‖ ^ 2)⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), sq, mul_inv, mul_assoc,
        inv_mul_cancel₀ hyn.ne', mul_one]
      exact (lt_inv_comm₀ hyn hR).mp (by simpa [Metric.mem_ball, dist_zero_right] using hyb)
    rw [hyv, InnerProductSpace.kelvinTransform_eq_smul_inv_norm_sq _ hy0,
      InnerProductSpace.kelvinTransform_eq_smul_inv_norm_sq uExt hy0,
      huExt_compl _ fun hm ↦ by linarith [mem_ball_zero_iff.mp (hclR hm)]]
  have huExt_eq_wM : ∀ z : closure (Metric.ball 0 R \ closure Ωi), wM z = uExt z.1 := fun z ↦ by
    by_cases hzc : z.1 ∈ (closure Ωi)ᶜ
    · rw [huExt_compl z.1 hzc]
      exact doubleLayerMinusShellCLM_apply_of_compl_closure hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
        hR hclR hΩsh μ.toBoundaryC1Holder hzc
    · dsimp only [uExt]
      classical
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzc,
        wM.toClosureC1Holder.extZero_of_mem z.2, HarmonicClosureC1Holder.toClosureC1Holder_apply]
  have huExt_cont : ContinuousOn uExt Ωiᶜ := fun x hx ↦ by
    by_cases hxc : x ∈ (closure Ωi)ᶜ
    · exact (huExt_harm x hxc).1.continuousAt.continuousWithinAt
    · have hfr : x ∈ frontier Ωi := ⟨not_not.mp hxc, hdom.hΩi.isOpen.interior_eq.symm ▸ hx⟩
      have hfr_sh : x ∈ frontier (Metric.ball 0 R \ closure Ωi) :=
        (frontier_sdiff_closure_of_isC1Domain (TauCeti.PDE.isC1Domain_ball hdom.hn_pos 0 hR)
          hdom.hC1i hclR).symm ▸ Set.mem_union_right _ hfr
      have hcont_sh : ContinuousOn uExt (closure (Metric.ball 0 R \ closure Ωi)) :=
        continuousOn_iff_continuous_domRestrict.mpr
          (wM.toClosureC1Holder.valHolder.continuous.congr fun q ↦ by
            change wM.toClosureC1Holder.valHolder q = uExt q.1
            rw [ClosureC1Holder.valHolder_apply, HarmonicClosureC1Holder.toClosureC1Holder_apply,
              huExt_eq_wM q])
      refine (hcont_sh x (frontier_subset_closure hfr_sh)).mono_left
        (nhdsWithin_le_iff.mpr (Filter.eventually_of_mem
          (inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds (hclR (frontier_subset_closure hfr))))
          fun y ⟨hyc, hyb⟩ ↦ ?_))
      by_cases hy_comp : y ∈ (closure Ωi)ᶜ
      · exact subset_closure ⟨hyb, hy_comp⟩
      · exact frontier_subset_closure ((frontier_sdiff_closure_of_isC1Domain
          (TauCeti.PDE.isC1Domain_ball hdom.hn_pos 0 hR) hdom.hC1i hclR).symm ▸
            Set.mem_union_right _ ⟨not_not.mp hy_comp, hdom.hΩi.isOpen.interior_eq.symm ▸ hyc⟩)
  let rhs : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -ξ * laplaceFundamentalSolution n x
  have hrhs_cont : ContinuousOn rhs Ωiᶜ := fun x hx ↦
    (continuousAt_const.mul ((analyticOnNhd_laplaceFundamentalSolution n x
      (mem_compl_singleton_iff.mpr fun h0 ↦ hx (h0 ▸ hdom.h0_mem_Ωi))).continuousAt)
      ).continuousWithinAt
  have hrhs_harm : HarmonicOnNhd rhs (closure Ωi)ᶜ := fun x hx ↦
    (harmonicAt_laplaceFundamentalSolution n
      (fun h0 : x = 0 ↦ hx (subset_closure (h0.symm ▸ hdom.h0_mem_Ωi)))).const_smul
  have hrhs_inf : IsHarmonicAtInfinity rhs :=
    (isHarmonicAtInfinity_laplaceFundamentalSolution n).smul (-ξ)
  have hbdry : EqOn uExt rhs (frontier Ωi) := fun x hx ↦ by
    have hfr_sh : x ∈ frontier (Metric.ball 0 R \ closure Ωi) :=
      (frontier_sdiff_closure_of_isC1Domain (TauCeti.PDE.isC1Domain_ball hdom.hn_pos 0 hR)
        hdom.hC1i hclR).symm ▸ Set.mem_union_right _ hx
    have hw := (huExt_eq_wM ⟨x, frontier_subset_closure hfr_sh⟩).symm
    change uExt x = wM _ at hw
    rw [hw, doubleLayerMinusShellCLM_apply_of_frontier hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
      hR hclR hΩsh μ.toBoundaryC1Holder hx]
    have hk := congrArg (fun φ : BoundaryC1Holder α Ωi ↦ φ ⟨x, hx⟩) hker
    rw [innerBoundaryRepCLM_apply, BoundaryC1Holder.zero_apply] at hk
    dsimp only [rhs]
    rw [BoundaryC1HolderZero.toBoundaryC1Holder_apply]
    linarith
  have heq_ext : EqOn uExt rhs Ωiᶜ :=
    eqOn_exterior_of_harmonicOnNhd_isHarmonicAtInfinity hdom.hn hdom.hΩi.isOpen
      hdom.hΩi.isBounded huExt_cont hrhs_cont huExt_harm hrhs_harm huExt_inf hrhs_inf hbdry
  have hlim_lhs := doubleLayerPotential_mul_rpow_tendsto_zero hdom μ.toBoundaryC1Holder
  have hlim_rhs : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) - 2) * unitSphereArea n * ‖x‖ ^ ((n : ℝ) - 2) * rhs x)
      (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 ξ) := by
    have h1 := (tendsto_mul_rpow_laplaceFundamentalSolution_atTop hdom.hn).const_mul (-ξ)
    refine (h1.congr fun x ↦ ?_).trans (by simp)
    dsimp only [rhs]
    ring
  have hev_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((n : ℝ) - 2) * unitSphereArea n * ‖x‖ ^ ((n : ℝ) - 2) *
        doubleLayerPotential hdom.hn_pos Ωi (extFrontierFun Ωi fun w ↦ μ.toBoundaryC1Holder w) x)
      =ᶠ[cocompact (EuclideanSpace ℝ (Fin n))]
      (fun x ↦ ((n : ℝ) - 2) * unitSphereArea n * ‖x‖ ^ ((n : ℝ) - 2) * rhs x) := by
    filter_upwards [(tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin n))).eventually
      (eventually_ge_atTop R)] with x hx
    have hxc : x ∈ (closure Ωi)ᶜ := fun hm ↦ by linarith [mem_ball_zero_iff.mp (hclR hm)]
    rw [← huExt_compl x hxc, heq_ext fun ho ↦ hxc (subset_closure ho)]
  have hξ0 : ξ = 0 := (tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_rhs).symm
  have hμ_ker : (-(2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ωi) +
      doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi) μ.toBoundaryC1Holder = 0 := by
    ext z
    have hk := congrArg (fun φ : BoundaryC1Holder α Ωi ↦ φ z) hker
    rw [innerBoundaryRepCLM_apply, hξ0, zero_mul, add_zero, BoundaryC1Holder.zero_apply] at hk
    simpa [BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply, smul_eq_mul] using hk
  obtain ⟨c, hc⟩ := doubleLayerHalfSub_ker_eq_const_of_isPreconnected hdom.hn hdom.hα₀ hdom.hα₁
    hdom.hΩi hdom.hΩi_conn hμ_ker
  have hμ0 : μ = 0 := boundaryIntegral_const_eq_zero_imp hdom.hΩi hc
  exact Prod.ext hμ0 hξ0

/-- **Lemma 4.2** (`\label{isolem2}` of `arXiv:2211.12533v1`):
The map `(μ, ξ) ↦ (-1/2 I + W_{∂Ωi})[μ] + ξ S_n|_{∂Ωi}` is a topological linear isomorphism
`C^{1,α}_0(∂Ωi) × ℝ ≃L[ℝ] C^{1,α}(∂Ωi)`. -/
def innerBoundaryRepCLE {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωi) :
    (BoundaryC1HolderZero α Ωi × ℝ) ≃L[ℝ] BoundaryC1Holder α Ωi :=
  cleOfEquivAddCompact (meanZeroSnSplitCLE hdom one_ne_zero)
    (innerBoundaryCompactCLM hdom)
    (isCompactOperator_innerBoundaryCompactCLM hdom)
    (innerBoundaryRep_injective hdom)

@[simp]
theorem innerBoundaryRepCLE_apply {n : ℕ} {α : ℝ≥0} {Ωo Ωi : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωi) (p : BoundaryC1HolderZero α Ωi × ℝ)
    (z : frontier Ωi) :
    innerBoundaryRepCLE hdom p z =
      -(2 : ℝ)⁻¹ * p.1 z + doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
        p.1.toBoundaryC1Holder z + p.2 * laplaceFundamentalSolution n z.1 := by
  rcases p with ⟨μ, ξ⟩
  have h := DFunLike.congr_fun (innerBoundarySplit_add_compact_eq hdom) (μ, ξ)
  rw [_root_.add_apply, ContinuousLinearEquiv.coe_coe] at h
  have hp : innerBoundaryRepCLE hdom (μ, ξ) = innerBoundaryRepCLM hdom (μ, ξ) := by
    dsimp only [innerBoundaryRepCLE]
    rw [cleOfEquivAddCompact_apply, h]
  rw [hp, innerBoundaryRepCLM_apply]

theorem notMem_closure_sdiff_of_mem {n : ℕ} {α : ℝ≥0}
    {Ωo Ωh : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωh)
    (hcl : closure Ωh ⊆ Ωo) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ closure (Ωo \ closure Ωh) := by
  rw [closure_sdiff_closure_of_isC1Domain hdom.hC1o hdom.hC1i hcl]
  exact fun h0 ↦ h0.2 hdom.h0_mem_Ωi

/-- Continuous linear map of Lemma 4.1 (`\label{isolem}`):
`(μo, μh, ξ) ↦ (w^+_{Ωo}[μo] + w^-_{Ωh}[μh] + ρ ξ S_n)|_{\overline{Ωo \ \overline{Ωh}}}`. -/
@[expose] def perforatedHarmonicRepCLM {n : ℕ} {α : ℝ≥0} {Ωo Ωh : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωh) (hcl : closure Ωh ⊆ Ωo) (ρ : ℝ) :
    (BoundaryC1Holder α Ωo × BoundaryC1HolderZero α Ωh × ℝ) →L[ℝ]
      HarmonicClosureC1Holder α (Ωo \ closure Ωh) :=
  let hΩ := isBoundedCkHolderDomain_sdiff_closure hdom.hΩo hdom.hΩi hcl
  let termO : BoundaryC1Holder α Ωo →L[ℝ] HarmonicClosureC1Holder α (Ωo \ closure Ωh) :=
    (HarmonicClosureC1Holder.restrictCLM hΩ.isOpen sdiff_subset).comp
      (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo)
  let termH : BoundaryC1HolderZero α Ωh →L[ℝ] HarmonicClosureC1Holder α (Ωo \ closure Ωh) :=
    (doubleLayerMinusOnCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hΩ.isOpen hΩ.isBounded
      fun _ hx ↦ hx.2).comp BoundaryC1HolderZero.toBoundaryC1HolderCLM
  let SnH : HarmonicClosureC1Holder α (Ωo \ closure Ωh) :=
    laplaceFundamentalSolutionClosureC1Holder hΩ.isOpen hΩ.isBounded hdom.hα_le_one
      (notMem_closure_sdiff_of_mem hdom hcl)
  let termXi : ℝ →L[ℝ] HarmonicClosureC1Holder α (Ωo \ closure Ωh) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ρ • SnH)
  termO.comp (ContinuousLinearMap.fst ℝ _ _) +
    (termH.comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
      termXi.comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

theorem perforatedHarmonicRepCLM_apply_tuple {n : ℕ} {α : ℝ≥0}
    {Ωo Ωh : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωh)
    (hcl : closure Ωh ⊆ Ωo) (ρ : ℝ)
    (μo : BoundaryC1Holder α Ωo) (μh : BoundaryC1HolderZero α Ωh) (ξ : ℝ) :
    let hΩ := isBoundedCkHolderDomain_sdiff_closure hdom.hΩo hdom.hΩi hcl
    perforatedHarmonicRepCLM hdom hcl ρ (μo, μh, ξ) =
      HarmonicClosureC1Holder.restrictCLM hΩ.isOpen sdiff_subset
          (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo μo) +
        (doubleLayerMinusOnCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hΩ.isOpen hΩ.isBounded
            (fun _ hx ↦ hx.2) μh.toBoundaryC1Holder +
          ξ • (ρ • laplaceFundamentalSolutionClosureC1Holder hΩ.isOpen hΩ.isBounded
            hdom.hα_le_one (notMem_closure_sdiff_of_mem hdom hcl))) := by
  dsimp only [perforatedHarmonicRepCLM]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply]

private lemma perforatedHarmonicRepCLM_eval {n : ℕ} {α : ℝ≥0}
    {Ωo Ωh : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωh)
    (hcl : closure Ωh ⊆ Ωo) (ρ : ℝ)
    (μo : BoundaryC1Holder α Ωo) (μh : BoundaryC1HolderZero α Ωh) (ξ : ℝ)
    (z : closure (Ωo \ closure Ωh)) :
    let hΩ := isBoundedCkHolderDomain_sdiff_closure hdom.hΩo hdom.hΩi hcl
    perforatedHarmonicRepCLM hdom hcl ρ (μo, μh, ξ) z =
      doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo μo
          ⟨z.1, closure_mono sdiff_subset z.2⟩ +
        doubleLayerMinusOnCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi hΩ.isOpen hΩ.isBounded
          (fun _ hx ↦ hx.2) μh.toBoundaryC1Holder z +
        ρ * ξ * laplaceFundamentalSolution n z.1 := by
  rw [perforatedHarmonicRepCLM_apply_tuple]
  simp only [HarmonicClosureC1Holder.add_apply, HarmonicClosureC1Holder.smul_apply,
    harmonicRestrictCLM_apply_eucl, laplaceFundamentalSolutionClosureC1Holder_apply, smul_eq_mul]
  ring

theorem perforatedHarmonicRepCLM_apply_interior {n : ℕ} {α : ℝ≥0}
    {Ωo Ωh : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωh)
    (hcl : closure Ωh ⊆ Ωo) (ρ : ℝ)
    (μo : BoundaryC1Holder α Ωo) (μh : BoundaryC1HolderZero α Ωh) (ξ : ℝ)
    {z : closure (Ωo \ closure Ωh)} (hz : z.1 ∈ Ωo \ closure Ωh) :
    perforatedHarmonicRepCLM hdom hcl ρ (μo, μh, ξ) z =
      doubleLayerPotential hdom.hn_pos Ωo (extFrontierFun Ωo fun w ↦ μo w) z.1 +
        doubleLayerPotential hdom.hn_pos Ωh
          (extFrontierFun Ωh fun w ↦ μh.toBoundaryC1Holder w) z.1 +
        ρ * ξ * laplaceFundamentalSolution n z.1 := by
  let hΩ := isBoundedCkHolderDomain_sdiff_closure hdom.hΩo hdom.hΩi hcl
  rw [perforatedHarmonicRepCLM_eval,
    doubleLayerPlusCLM_apply_of_mem hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo μo hz.1,
    doubleLayerMinusOnCLM_apply_of_compl_closure hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
      hΩ.isOpen hΩ.isBounded (fun _ hx ↦ hx.2) μh.toBoundaryC1Holder hz.2]

theorem perforatedHarmonicRepCLM_apply_outer {n : ℕ} {α : ℝ≥0}
    {Ωo Ωh : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωh)
    (hcl : closure Ωh ⊆ Ωo) (ρ : ℝ)
    (μo : BoundaryC1Holder α Ωo) (μh : BoundaryC1HolderZero α Ωh) (ξ : ℝ)
    {z : closure (Ωo \ closure Ωh)} (hz : z.1 ∈ frontier Ωo) :
    perforatedHarmonicRepCLM hdom hcl ρ (μo, μh, ξ) z =
      (2 : ℝ)⁻¹ * μo ⟨z.1, hz⟩ +
        doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo μo ⟨z.1, hz⟩ +
        doubleLayerPotential hdom.hn_pos Ωh
          (extFrontierFun Ωh fun w ↦ μh.toBoundaryC1Holder w) z.1 +
        ρ * ξ * laplaceFundamentalSolution n z.1 := by
  let hΩ := isBoundedCkHolderDomain_sdiff_closure hdom.hΩo hdom.hΩi hcl
  have hz_compl : z.1 ∈ (closure Ωh)ᶜ :=
    fun hm ↦ (hdom.hΩo.isOpen.frontier_eq.symm ▸ hz).2 (hcl hm)
  rw [perforatedHarmonicRepCLM_eval,
    doubleLayerPlusCLM_apply_of_frontier hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo μo hz,
    doubleLayerMinusOnCLM_apply_of_compl_closure hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
      hΩ.isOpen hΩ.isBounded (fun _ hx ↦ hx.2) μh.toBoundaryC1Holder hz_compl]

theorem perforatedHarmonicRepCLM_apply_inner {n : ℕ} {α : ℝ≥0}
    {Ωo Ωh : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωh)
    (hcl : closure Ωh ⊆ Ωo) (ρ : ℝ)
    (μo : BoundaryC1Holder α Ωo) (μh : BoundaryC1HolderZero α Ωh) (ξ : ℝ)
    {z : closure (Ωo \ closure Ωh)} (hz : z.1 ∈ frontier Ωh) :
    perforatedHarmonicRepCLM hdom hcl ρ (μo, μh, ξ) z =
      -(2 : ℝ)⁻¹ * μh ⟨z.1, hz⟩ +
        doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
          μh.toBoundaryC1Holder ⟨z.1, hz⟩ +
        doubleLayerPotential hdom.hn_pos Ωo (extFrontierFun Ωo fun w ↦ μo w) z.1 +
        ρ * ξ * laplaceFundamentalSolution n z.1 := by
  let hΩ := isBoundedCkHolderDomain_sdiff_closure hdom.hΩo hdom.hΩi hcl
  have hz_Ωo : z.1 ∈ Ωo := hcl (frontier_subset_closure hz)
  rw [perforatedHarmonicRepCLM_eval,
    doubleLayerPlusCLM_apply_of_mem hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo μo hz_Ωo,
    doubleLayerMinusOnCLM_apply_of_frontier hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
      hΩ.isOpen hΩ.isBounded (fun _ hx ↦ hx.2) μh.toBoundaryC1Holder hz,
    BoundaryC1HolderZero.toBoundaryC1Holder_apply]
  ring

private lemma perforated_injective_of_rep_eq_zero {n : ℕ} {α : ℝ≥0}
    {Ωo Ωh : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωh)
    (hcl : closure Ωh ⊆ Ωo) {ρ : ℝ} (hρ : ρ ≠ 0)
    {μo : BoundaryC1Holder α Ωo} {μh : BoundaryC1HolderZero α Ωh} {ξ : ℝ}
    (hzero : perforatedHarmonicRepCLM hdom hcl ρ (μo, μh, ξ) = 0) :
    (μo, μh, ξ) = 0 := by
  let hΩ := isBoundedCkHolderDomain_sdiff_closure hdom.hΩo hdom.hΩi hcl
  have hfr_sub : ∀ z : frontier Ωh, z.1 ∈ closure (Ωo \ closure Ωh) := fun z ↦
    frontier_subset_closure (frontier_inner_subset hdom.hC1o hdom.hC1i hcl z.2)
  have hΩh_sub_Ωo : Ωh ⊆ Ωo := subset_closure.trans hcl
  let wPlusO := doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo μo
  let wPlusO_on_h := HarmonicClosureC1Holder.restrictCLM hdom.hΩi.isOpen hΩh_sub_Ωo wPlusO
  have hgrad_sum : ∀ z : frontier Ωh,
      HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi wPlusO_on_h z +
        HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi
          (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi μh.toBoundaryC1Holder) z +
        (ρ * ξ) * fderiv ℝ (laplaceFundamentalSolution n) z.1
          (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωh z.1) = 0 := fun z ↦ by
    have hz_grad : (perforatedHarmonicRepCLM hdom hcl ρ (μo, μh, ξ)).gradHolder
        ⟨z.1, hfr_sub z⟩ (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωh z.1) = 0 := by
      rw [hzero, HarmonicClosureC1Holder.gradHolder_eq,
        HarmonicClosureC1Holder.toClosureC1Holder_zero,
        ClosureC1Holder.gradHolder_zero, TauCeti.HolderSpace.zero_apply, zero_apply]
    dsimp only [perforatedHarmonicRepCLM] at hz_grad
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply,
      HarmonicClosureC1Holder.gradHolder_eq, HarmonicClosureC1Holder.toClosureC1Holder_add,
      HarmonicClosureC1Holder.toClosureC1Holder_smul,
      ClosureC1Holder.gradHolder_add, ClosureC1Holder.gradHolder_smul,
      TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.smul_apply,
      _root_.smul_apply, smul_eq_mul] at hz_grad
    have h1 : (HarmonicClosureC1Holder.restrictCLM hΩ.isOpen sdiff_subset
        wPlusO).toClosureC1Holder.gradHolder ⟨z.1, hfr_sub z⟩
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωh z.1) =
        HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi wPlusO_on_h z := by
      rw [HarmonicClosureC1Holder.normalDerivCLM_apply, ← HarmonicClosureC1Holder.gradHolder_eq,
        gradHolder_harmonicRestrictCLM_apply hΩ.isOpen sdiff_subset wPlusO,
        gradHolder_harmonicRestrictCLM_apply hdom.hΩi.isOpen hΩh_sub_Ωo wPlusO]
    have h2 := gradHolder_doubleLayerMinusOnCLM_normal hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
      hΩ.isOpen hΩ.isBounded (fun _ hx ↦ hx.2) μh.toBoundaryC1Holder z (hfr_sub z)
    rw [HarmonicClosureC1Holder.gradHolder_eq] at h2
    have h3 := gradHolder_laplaceFundamentalSolutionClosureC1Holder_apply hΩ.isOpen hΩ.isBounded
      hdom.hα_le_one (notMem_closure_sdiff_of_mem hdom hcl) ⟨z.1, hfr_sub z⟩
    rw [HarmonicClosureC1Holder.gradHolder_eq] at h3
    rw [h1, h2, h3] at hz_grad
    linarith
  have hint1 := integral_normalDeriv_eq_zero_of_harmonic hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
    wPlusO_on_h
  have hint2 := integral_normalDeriv_eq_zero_of_harmonic hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi
    (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi μh.toBoundaryC1Holder)
  have hint3 := integral_normalDeriv_laplaceFundamentalSolution_eq_one hdom.hn hdom.hα₀ hdom.hα₁
    hdom.hΩi hdom.h0_mem_Ωi
  let snND := laplaceFundamentalSolutionNormalDerivHolder hdom.hΩi hdom.h0_notMem_frontier_Ωi
  let hbInt := holderBoundaryIntegralCLM (α := α) hdom.hfin_i
  have hb1 : hbInt (HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi wPlusO_on_h) = 0 := by
    rw [holderBoundaryIntegralCLM_eq_integral_of_eqOn hdom.hfin_i _
      (g := extFrontierFun Ωh fun w ↦ HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi wPlusO_on_h w)
      fun z ↦ extFrontierFun_of_mem _ z.2]
    exact hint1
  have hb2 : hbInt (HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi
      (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi μh.toBoundaryC1Holder)) = 0 := by
    rw [holderBoundaryIntegralCLM_eq_integral_of_eqOn hdom.hfin_i _
      (g := extFrontierFun Ωh fun w ↦ HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi
        (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi μh.toBoundaryC1Holder) w)
      fun z ↦ extFrontierFun_of_mem _ z.2]
    exact hint2
  have hb3 : hbInt snND = 1 := by
    rw [holderBoundaryIntegralCLM_eq_integral_of_eqOn hdom.hfin_i snND
      (g := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) y
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωh y))
      fun z ↦ (laplaceFundamentalSolutionNormalDerivHolder_apply hdom.hΩi
        hdom.h0_notMem_frontier_Ωi z).symm]
    exact hint3
  have hsum_holder : HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi wPlusO_on_h +
      HarmonicClosureC1Holder.normalDerivCLM hdom.hΩi
        (doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi μh.toBoundaryC1Holder) +
      (ρ * ξ) • snND = 0 := by
    ext z
    simpa [snND, TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.smul_apply, smul_eq_mul] using
      hgrad_sum z
  have hb_zero : ρ * ξ = 0 := by
    have h := congrArg hbInt hsum_holder
    rw [map_add, map_add, map_smul, hb1, hb2, hb3, map_zero, smul_eq_mul] at h
    linarith
  have hξ0 : ξ = 0 := (mul_eq_zero.mp hb_zero).resolve_left hρ
  let μ_glue : BoundaryC1Holder α (Ωo \ closure Ωh) :=
    (BoundaryC1Holder.twoBoundaryCLE hdom.hΩo hdom.hΩi hcl).symm (μo, -μh.toBoundaryC1Holder)
  have hdl_zero : ∀ x ∈ Ωo \ closure Ωh,
      doubleLayerPotential hdom.hn_pos (Ωo \ closure Ωh)
        (extFrontierFun (Ωo \ closure Ωh) fun w ↦ μ_glue w) x = 0 := fun x hx ↦ by
    have hval := congrArg (fun u : HarmonicClosureC1Holder α (Ωo \ closure Ωh) ↦
      u ⟨x, subset_closure hx⟩) hzero
    rw [perforatedHarmonicRepCLM_apply_interior hdom hcl ρ μo μh ξ hx, hξ0, mul_zero,
      zero_mul, add_zero, HarmonicClosureC1Holder.zero_apply] at hval
    rw [doubleLayerPotential_def, euclideanSurfaceMeasure_sdiff_closure hdom.hC1o hdom.hC1i hcl]
    let f_int : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      fderiv ℝ (laplaceFundamentalSolution n) (x - y)
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos (Ωo \ closure Ωh) y) *
        extFrontierFun (Ωo \ closure Ωh) (fun w ↦ μ_glue w) y
    have hf_o : Integrable f_int (TauCeti.PDE.euclideanSurfaceMeasure Ωo) := by
      have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ωo) := by
        refine ⟨?_⟩
        rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
        have hf := hdom.hfin_o
        rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ωo isClosed_frontier.measurableSet,
          inter_self] at hf
      have hae : f_int =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure Ωo] fun y ↦
          fderiv ℝ (laplaceFundamentalSolution n) (x - y)
            (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωo y) *
            extFrontierFun Ωo (fun w ↦ μo w) y := by
        rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
          ae_restrict_iff' isClosed_frontier.measurableSet]
        refine Filter.Eventually.of_forall fun y hy ↦ ?_
        have hy_fr := frontier_outer_subset hdom.hC1o hdom.hC1i hcl hy
        dsimp only [f_int, μ_glue]
        rw [c1OutwardNormal_sdiff_closure_outer hdom.hC1o hdom.hC1i hcl hy,
          extFrontierFun_of_mem _ hy_fr,
          BoundaryC1Holder.twoBoundaryCLE_symm_apply_of_outer hdom.hΩo hdom.hΩi hcl _ hy,
          extFrontierFun_of_mem _ hy]
      refine (Integrable.congr ?_ hae.symm)
      have hcont_k : ContinuousOn (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y))
          (frontier Ωo) := fun y hy ↦
        ((analyticOnNhd_fderiv_laplaceFundamentalSolution n (x - y)
          (mem_compl_singleton_iff.mpr (sub_ne_zero.mpr fun heq ↦
            (hdom.hΩo.isOpen.frontier_eq.symm ▸ hy).2 (heq ▸ hx.1)))).continuousAt.comp
          (continuousAt_const.sub continuousAt_id)).continuousWithinAt
      have hcomp_o : IsCompact (frontier Ωo) :=
        hdom.hΩo.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier
          frontier_subset_closure
      obtain ⟨B, hB⟩ := hcomp_o.exists_bound_of_continuousOn hcont_k
      have hmeas : AEStronglyMeasurable (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)
          (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωo y) * extFrontierFun Ωo (fun w ↦ μo w) y)
          (TauCeti.PDE.euclideanSurfaceMeasure Ωo) := by
        rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
        refine ContinuousOn.aestronglyMeasurable (fun y hy ↦ ?_) isClosed_frontier.measurableSet
        have hcont_n : ContinuousWithinAt (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωo)
            (frontier Ωo) y := by
          have hc := continuousOn_iff_continuous_domRestrict.mpr
            ((c1OutwardNormalHolder hdom.hα_le_one hdom.hΩo).continuous.congr
              fun z ↦ c1OutwardNormalHolder_apply hdom.hα_le_one hdom.hΩo z)
          exact hc y hy
        have hcont_m : ContinuousWithinAt (extFrontierFun Ωo fun w ↦ μo w) (frontier Ωo) y := by
          have hc := continuousOn_iff_continuous_domRestrict.mpr
            (μo.valHolder.continuous.congr fun z ↦
              (BoundaryC1Holder.valHolder_apply μo z).trans (extFrontierFun_of_mem _ z.2).symm)
          exact hc y hy
        exact ((hcont_k y hy).clm_apply hcont_n).mul hcont_m
      refine Integrable.of_bound hmeas (B * ‖μo‖) ?_
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      rw [norm_mul, extFrontierFun_of_mem _ hy]
      have h1 := (fderiv ℝ (laplaceFundamentalSolution n) (x - y)).le_opNorm
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωo y)
      rw [TauCeti.PDE.norm_c1OutwardNormal hdom.hC1o hy, mul_one] at h1
      exact mul_le_mul (h1.trans (hB y hy)) (μo.norm_apply_le ⟨y, hy⟩) (norm_nonneg _)
        ((norm_nonneg _).trans (hB y hy))
    have hf_h : Integrable f_int (TauCeti.PDE.euclideanSurfaceMeasure Ωh) := by
      have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ωh) := by
        refine ⟨?_⟩
        rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
        have hf := hdom.hfin_i
        rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ωh isClosed_frontier.measurableSet,
          inter_self] at hf
      have hae : f_int =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure Ωh] fun y ↦
          fderiv ℝ (laplaceFundamentalSolution n) (x - y)
            (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωh y) *
            extFrontierFun Ωh (fun w ↦ μh.toBoundaryC1Holder w) y := by
        rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
          ae_restrict_iff' isClosed_frontier.measurableSet]
        refine Filter.Eventually.of_forall fun y hy ↦ ?_
        have hy_fr := frontier_inner_subset hdom.hC1o hdom.hC1i hcl hy
        dsimp only [f_int, μ_glue]
        rw [c1OutwardNormal_sdiff_closure_inner hdom.hC1o hdom.hC1i hcl hy, map_neg,
          extFrontierFun_of_mem _ hy_fr,
          BoundaryC1Holder.twoBoundaryCLE_symm_apply_of_inner hdom.hΩo hdom.hΩi hcl _ hy,
          BoundaryC1Holder.neg_apply, extFrontierFun_of_mem _ hy, neg_mul_neg]
      refine (Integrable.congr ?_ hae.symm)
      have hcont_k : ContinuousOn (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y))
          (frontier Ωh) := fun y hy ↦
        ((analyticOnNhd_fderiv_laplaceFundamentalSolution n (x - y)
          (mem_compl_singleton_iff.mpr (sub_ne_zero.mpr fun heq ↦
            hx.2 (heq ▸ frontier_subset_closure hy)))).continuousAt.comp
          (continuousAt_const.sub continuousAt_id)).continuousWithinAt
      have hcomp_h : IsCompact (frontier Ωh) :=
        hdom.hΩi.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier
          frontier_subset_closure
      obtain ⟨B, hB⟩ := hcomp_h.exists_bound_of_continuousOn hcont_k
      have hmeas : AEStronglyMeasurable (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)
          (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωh y) *
            extFrontierFun Ωh (fun w ↦ μh.toBoundaryC1Holder w) y)
          (TauCeti.PDE.euclideanSurfaceMeasure Ωh) := by
        rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
        refine ContinuousOn.aestronglyMeasurable (fun y hy ↦ ?_) isClosed_frontier.measurableSet
        have hcont_n : ContinuousWithinAt (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωh)
            (frontier Ωh) y := by
          have hc := continuousOn_iff_continuous_domRestrict.mpr
            ((c1OutwardNormalHolder hdom.hα_le_one hdom.hΩi).continuous.congr
              fun z ↦ c1OutwardNormalHolder_apply hdom.hα_le_one hdom.hΩi z)
          exact hc y hy
        have hcont_m : ContinuousWithinAt (extFrontierFun Ωh fun w ↦ μh.toBoundaryC1Holder w)
            (frontier Ωh) y := by
          have hc := continuousOn_iff_continuous_domRestrict.mpr
            (μh.toBoundaryC1Holder.valHolder.continuous.congr fun z ↦
              (BoundaryC1Holder.valHolder_apply μh.toBoundaryC1Holder z).trans
                (extFrontierFun_of_mem _ z.2).symm)
          exact hc y hy
        exact ((hcont_k y hy).clm_apply hcont_n).mul hcont_m
      refine Integrable.of_bound hmeas (B * ‖μh.toBoundaryC1Holder‖) ?_
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      rw [norm_mul, extFrontierFun_of_mem _ hy]
      have h1 := (fderiv ℝ (laplaceFundamentalSolution n) (x - y)).le_opNorm
        (TauCeti.PDE.c1OutwardNormal hdom.hn_pos Ωh y)
      rw [TauCeti.PDE.norm_c1OutwardNormal hdom.hC1i hy, mul_one] at h1
      exact mul_le_mul (h1.trans (hB y hy)) (μh.toBoundaryC1Holder.norm_apply_le ⟨y, hy⟩)
        (norm_nonneg _) ((norm_nonneg _).trans (hB y hy))
    change -∫ y, f_int y ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωo +
      TauCeti.PDE.euclideanSurfaceMeasure Ωh) = 0
    rw [integral_add_measure hf_o hf_h]
    have heq_o : ∫ y, f_int y ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωo) =
        -doubleLayerPotential hdom.hn_pos Ωo (extFrontierFun Ωo fun w ↦ μo w) x := by
      rw [doubleLayerPotential_def, neg_neg]
      refine integral_congr_ae ?_
      rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
        ae_restrict_iff' isClosed_frontier.measurableSet]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      have hy_fr := frontier_outer_subset hdom.hC1o hdom.hC1i hcl hy
      dsimp only [f_int, μ_glue]
      rw [c1OutwardNormal_sdiff_closure_outer hdom.hC1o hdom.hC1i hcl hy,
        extFrontierFun_of_mem _ hy_fr,
        BoundaryC1Holder.twoBoundaryCLE_symm_apply_of_outer hdom.hΩo hdom.hΩi hcl _ hy,
        extFrontierFun_of_mem _ hy]
    have heq_h : ∫ y, f_int y ∂(TauCeti.PDE.euclideanSurfaceMeasure Ωh) =
        -doubleLayerPotential hdom.hn_pos Ωh
          (extFrontierFun Ωh fun w ↦ μh.toBoundaryC1Holder w) x := by
      rw [doubleLayerPotential_def, neg_neg]
      refine integral_congr_ae ?_
      rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
        ae_restrict_iff' isClosed_frontier.measurableSet]
      refine Filter.Eventually.of_forall fun y hy ↦ ?_
      have hy_fr := frontier_inner_subset hdom.hC1o hdom.hC1i hcl hy
      dsimp only [f_int, μ_glue]
      rw [c1OutwardNormal_sdiff_closure_inner hdom.hC1o hdom.hC1i hcl hy, map_neg,
        extFrontierFun_of_mem _ hy_fr,
        BoundaryC1Holder.twoBoundaryCLE_symm_apply_of_inner hdom.hΩo hdom.hΩi hcl _ hy,
        BoundaryC1Holder.neg_apply, extFrontierFun_of_mem _ hy, neg_mul_neg]
    rw [heq_o, heq_h]
    linarith
  have hw_plus_zero : doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hΩ μ_glue = 0 := by
    let wGlue := doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hΩ μ_glue
    apply HarmonicClosureC1Holder.ext; intro z
    rw [HarmonicClosureC1Holder.zero_apply]
    by_contra hne
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      wGlue.toClosureC1Holder.valHolder.continuous.continuousAt
      |wGlue z| (abs_pos.mpr hne)
    obtain ⟨y, hy_mem, hyd⟩ := Metric.mem_closure_iff.mp z.2 δ hδ
    have hwy : wGlue ⟨y, subset_closure hy_mem⟩ = 0 := by
      dsimp only [wGlue]
      rw [doubleLayerPlusCLM_apply_of_mem hdom.hn hdom.hα₀ hdom.hα₁ hΩ μ_glue hy_mem,
        hdl_zero y hy_mem]
    have hd := hball (x := ⟨y, subset_closure hy_mem⟩)
      (by simpa [Subtype.dist_eq, dist_comm] using hyd)
    rw [ClosureC1Holder.valHolder_apply, ClosureC1Holder.valHolder_apply,
      HarmonicClosureC1Holder.toClosureC1Holder_apply,
      HarmonicClosureC1Holder.toClosureC1Holder_apply, hwy,
      Real.dist_eq, zero_sub, abs_neg] at hd
    exact lt_irrefl _ hd
  have hker_glue : ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α (Ωo \ closure Ωh)) +
      doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hΩ) μ_glue = 0 := by
    rw [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      ← boundaryTrace_doubleLayerPlusCLM hdom.hn hdom.hα₀ hdom.hα₁ hΩ μ_glue,
      hw_plus_zero, map_zero]
  obtain ⟨hker_o, c, hker_h⟩ := doubleLayerHalfAdd_ker_perforated hdom.hn hdom.hα₀ hdom.hα₁
    hdom.hΩo hdom.hΩi hcl hdom.hΩo_ext_conn hdom.hΩi_conn hker_glue
  have hμo_zero : μo = 0 := by
    ext x
    have hx_fr := frontier_outer_subset hdom.hC1o hdom.hC1i hcl x.2
    have h := hker_o ⟨x.1, hx_fr⟩ x.2
    dsimp only [μ_glue] at h
    rw [BoundaryC1Holder.twoBoundaryCLE_symm_apply_of_outer hdom.hΩo hdom.hΩi hcl _ x.2] at h
    rw [h, BoundaryC1Holder.zero_apply]
  have hμh_const : ∀ y : frontier Ωh, μh y = -c := fun y ↦ by
    have hy_fr := frontier_inner_subset hdom.hC1o hdom.hC1i hcl y.2
    have h := hker_h ⟨y.1, hy_fr⟩ y.2
    dsimp only [μ_glue] at h
    rw [BoundaryC1Holder.twoBoundaryCLE_symm_apply_of_inner hdom.hΩo hdom.hΩi hcl _ y.2,
      BoundaryC1Holder.neg_apply, BoundaryC1HolderZero.toBoundaryC1Holder_apply] at h
    linarith
  have hμh_zero : μh = 0 := boundaryIntegral_const_eq_zero_imp hdom.hΩi hμh_const
  exact Prod.ext hμo_zero (Prod.ext hμh_zero hξ0)

/-- **Lemma 4.1** (`\label{isolem}` of `arXiv:2211.12533v1`):
For `ρ ≠ 0`, the map
`(μo, μh, ξ) ↦ (w^+_{Ωo}[μo] + w^-_{Ωh}[μh] + ρ ξ S_n)|_{\overline{Ωo \ \overline{Ωh}}}`
is a topological linear isomorphism
`C^{1,α}(∂Ωo) × C^{1,α}_0(∂Ωh) × ℝ ≃L[ℝ] C^{1,α}_{harm}(\overline{Ωo \ \overline{Ωh}})`. -/
def perforatedHarmonicRepCLE {n : ℕ} {α : ℝ≥0} {Ωo Ωh : Set (EuclideanSpace ℝ (Fin n))}
    (hdom : IsTransmissionDomainPair α Ωo Ωh) (hcl : closure Ωh ⊆ Ωo) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (BoundaryC1Holder α Ωo × BoundaryC1HolderZero α Ωh × ℝ) ≃L[ℝ]
      HarmonicClosureC1Holder α (Ωo \ closure Ωh) :=
  let hΩ := isBoundedCkHolderDomain_sdiff_closure hdom.hΩo hdom.hΩi hcl
  let halfCLE : BoundaryC1Holder α Ωo ≃L[ℝ] BoundaryC1Holder α Ωo :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ)⁻¹ (inv_ne_zero two_ne_zero))
  let Lhat : (BoundaryC1Holder α Ωo × BoundaryC1HolderZero α Ωh × ℝ) ≃L[ℝ]
      (BoundaryC1Holder α Ωo × BoundaryC1Holder α Ωh) :=
    halfCLE.prodCongr (meanZeroSnSplitCLE hdom hρ)
  let hdisj : Disjoint (frontier Ωo) (frontier Ωh) :=
    disjoint_frontier_of_closure_subset_open hdom.hΩo.isOpen hcl
  let prO := ContinuousLinearMap.fst ℝ (BoundaryC1Holder α Ωo) (BoundaryC1HolderZero α Ωh × ℝ)
  let prH := (ContinuousLinearMap.fst ℝ (BoundaryC1HolderZero α Ωh) ℝ).comp
    (ContinuousLinearMap.snd ℝ (BoundaryC1Holder α Ωo) (BoundaryC1HolderZero α Ωh × ℝ))
  let prXi := (ContinuousLinearMap.snd ℝ (BoundaryC1HolderZero α Ωh) ℝ).comp
    (ContinuousLinearMap.snd ℝ (BoundaryC1Holder α Ωo) (BoundaryC1HolderZero α Ωh × ℝ))
  let K1a := (doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo).comp prO
  let K1b := ((offBoundaryDoubleLayerBoundaryCLM hdom.hn_pos hdom.hΩo hdom.hΩi hdisj).comp
    (BoundaryC1Holder.valHolderCLM.comp BoundaryC1HolderZero.toBoundaryC1HolderCLM)).comp prH
  let K1c := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (ρ • laplaceFundamentalSolutionBoundaryC1Holder hdom.hΩo hdom.h0_notMem_frontier_Ωo)).comp prXi
  let K2a := (doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi).comp
    (BoundaryC1HolderZero.toBoundaryC1HolderCLM.comp prH)
  let K2b := ((offBoundaryDoubleLayerBoundaryCLM hdom.hn_pos hdom.hΩi hdom.hΩo hdisj.symm).comp
    BoundaryC1Holder.valHolderCLM).comp prO
  let inl1 := ContinuousLinearMap.inl ℝ (BoundaryC1Holder α Ωo) (BoundaryC1Holder α Ωh)
  let inr2 := ContinuousLinearMap.inr ℝ (BoundaryC1Holder α Ωo) (BoundaryC1Holder α Ωh)
  let Ltilde := inl1.comp (K1a + K1b + K1c) + inr2.comp (K2a + K2b)
  have hK1a : IsCompactOperator K1a :=
    (isCompactOperator_doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩo).comp_clm prO
  have hK1b : IsCompactOperator K1b :=
    (((isCompactOperator_offBoundaryDoubleLayerBoundaryCLM hdom.hn_pos hdom.hΩo hdom.hα₁
      hdom.hΩi hdisj).comp_clm _).comp_clm _)
  have hK1c : IsCompactOperator K1c :=
    (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (ρ • laplaceFundamentalSolutionBoundaryC1Holder hdom.hΩo
          hdom.h0_notMem_frontier_Ωo))).comp_clm prXi
  have hK2a : IsCompactOperator K2a :=
    (isCompactOperator_doubleLayerBoundaryCLM hdom.hn hdom.hα₀ hdom.hα₁ hdom.hΩi).comp_clm _
  have hK2b : IsCompactOperator K2b :=
    ((isCompactOperator_offBoundaryDoubleLayerBoundaryCLM hdom.hn_pos hdom.hΩi hdom.hα₁
      hdom.hΩo hdisj.symm).comp_clm _).comp_clm _
  have hLtilde : IsCompactOperator Ltilde :=
    (((hK1a.add hK1b).add hK1c).clm_comp inl1).add ((hK2a.add hK2b).clm_comp inr2)
  let bdryEquiv : HarmonicClosureC1Holder α (Ωo \ closure Ωh) ≃L[ℝ]
      (BoundaryC1Holder α Ωo × BoundaryC1Holder α Ωh) :=
    (dirichletCLE hdom.hn hdom.hα₀ hdom.hα₁ hΩ).symm.trans
      (BoundaryC1Holder.twoBoundaryCLE hdom.hΩo hdom.hΩi hcl)
  have hL_eq : Lhat.toContinuousLinearMap + Ltilde =
      bdryEquiv.toContinuousLinearMap.comp (perforatedHarmonicRepCLM hdom hcl ρ) := by
    apply ContinuousLinearMap.ext
    rintro ⟨μo, μh, ξ⟩
    refine Prod.ext ?_ ?_
    · ext x
      rw [_root_.add_apply, Prod.fst_add, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
      dsimp only [bdryEquiv]
      rw [ContinuousLinearEquiv.trans_apply, dirichletCLE_symm,
        BoundaryC1Holder.twoBoundaryCLE_apply_fst,
        HarmonicClosureC1Holder.boundaryTraceCLM_apply,
        perforatedHarmonicRepCLM_apply_outer hdom hcl ρ μo μh ξ x.2]
      dsimp only [Lhat, Ltilde, halfCLE, inl1, inr2, K1a, K1b, K1c, prO, prH, prXi]
      simp only [ContinuousLinearEquiv.prodCongr_apply,
        ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0, Subtype.coe_eta,
        _root_.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        Prod.fst_add, add_zero, BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply,
        BoundaryC1Holder.valHolderCLM_apply, BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply,
        offBoundaryDoubleLayerBoundaryCLM_apply, BoundaryC1Holder.valHolder_apply,
        laplaceFundamentalSolutionBoundaryC1Holder_apply, smul_eq_mul]
      ring
    · ext y
      rw [_root_.add_apply, Prod.snd_add, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
      dsimp only [bdryEquiv]
      rw [ContinuousLinearEquiv.trans_apply, dirichletCLE_symm,
        BoundaryC1Holder.twoBoundaryCLE_apply_snd,
        HarmonicClosureC1Holder.boundaryTraceCLM_apply,
        perforatedHarmonicRepCLM_apply_inner hdom hcl ρ μo μh ξ y.2]
      dsimp only [Lhat, Ltilde, inl1, inr2, K2a, K2b, prO, prH]
      simp only [ContinuousLinearEquiv.prodCongr_apply, Subtype.coe_eta,
        meanZeroSnSplitCLE_apply hdom hρ (μh, ξ),
        _root_.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Prod.snd_add, zero_add, BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply,
        BoundaryC1Holder.valHolderCLM_apply,
        BoundaryC1HolderZero.toBoundaryC1HolderCLM_apply,
        BoundaryC1HolderZero.toBoundaryC1Holder_apply,
        offBoundaryDoubleLayerBoundaryCLM_apply, BoundaryC1Holder.valHolder_apply,
        laplaceFundamentalSolutionBoundaryC1Holder_apply, smul_eq_mul]
      ring
  let L_CLE := cleOfEquivAddCompact Lhat Ltilde hLtilde fun x hx ↦ by
    rw [hL_eq] at hx
    exact perforated_injective_of_rep_eq_zero hdom hcl hρ
      (bdryEquiv.injective (by simpa using hx))
  ContinuousLinearEquiv.equivOfInverse
    (perforatedHarmonicRepCLM hdom hcl ρ)
    (L_CLE.symm.toContinuousLinearMap.comp bdryEquiv.toContinuousLinearMap)
    (fun x ↦ by
      have h1 : L_CLE x = bdryEquiv (perforatedHarmonicRepCLM hdom hcl ρ x) := by
        dsimp only [L_CLE]
        rw [cleOfEquivAddCompact_apply]
        simpa [_root_.add_apply, ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hL_eq x
      change L_CLE.symm (bdryEquiv (perforatedHarmonicRepCLM hdom hcl ρ x)) = x
      rw [← h1, L_CLE.symm_apply_apply])
    (fun u ↦ bdryEquiv.injective (by
      have h1 : bdryEquiv (perforatedHarmonicRepCLM hdom hcl ρ (L_CLE.symm (bdryEquiv u))) =
          L_CLE (L_CLE.symm (bdryEquiv u)) := by
        symm
        dsimp only [L_CLE]
        rw [cleOfEquivAddCompact_apply]
        simpa [_root_.add_apply, ContinuousLinearMap.comp_apply] using
          DFunLike.congr_fun hL_eq (L_CLE.symm (bdryEquiv u))
      change bdryEquiv (perforatedHarmonicRepCLM hdom hcl ρ (L_CLE.symm (bdryEquiv u))) =
        bdryEquiv u
      rw [h1, L_CLE.apply_symm_apply]))

@[simp]
theorem perforatedHarmonicRepCLE_apply {n : ℕ} {α : ℝ≥0}
    {Ωo Ωh : Set (EuclideanSpace ℝ (Fin n))} (hdom : IsTransmissionDomainPair α Ωo Ωh)
    (hcl : closure Ωh ⊆ Ωo) {ρ : ℝ} (hρ : ρ ≠ 0)
    (q : BoundaryC1Holder α Ωo × BoundaryC1HolderZero α Ωh × ℝ) :
    perforatedHarmonicRepCLE hdom hcl hρ q = perforatedHarmonicRepCLM hdom hcl ρ q := by
  dsimp only [perforatedHarmonicRepCLE]
  rw [ContinuousLinearEquiv.equivOfInverse_apply]

end Lemma4_1_and_4_2

end Papers.arxiv_2211_12533

end
