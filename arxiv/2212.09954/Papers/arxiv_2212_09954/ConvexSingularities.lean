module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Singularities
   of Fitzpatrick and convex functions", arXiv:2212.09954, https://arxiv.org/abs/2212.09954.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_09954.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Convex.ClusterSubdiff
import PaperLib.Optimization.VariationalAnalysis.NormalCone
import Papers.arxiv_2212_09954.Parametrization
import Papers.arxiv_2212_09954.SaddleAndEnvelope
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Singular Points of Convex Functions (`lem:3`–`lem:5`, `th:2`, `prop:1`)

Main convex-singularity results of Section 3 of Kramkov and Sîrbu, *Singularities of Fitzpatrick
and convex functions* (`arXiv:2212.09954`):

1. Strict-minimum separation outside a closed ball (`lem:3`).
2. Minimal closed envelope representation `f_A = f` on `cl(dom f)` iff `range ∇f ⊆ A` (`lem:4`).
3. Rockafellar Clarke-type subdifferential identities and envelope-subdifferential duality
   (`lem:5`).
4. Countable `c-c` surface covering of coordinate singular sets and full singular sets (`th:2`).
5. Exposed-point characterization of `range ∇f` on the epigraph of `f^*` (`prop:1`).

## Main declarations

* `exists_gap_of_strict_min`, `strict_min_lt_iInf_sphere_compl`,
  `strict_min_lt_iInf_sphere_compl_of_nontrivial`: strict-minimum separation (`lem:3`).
* `rangeGrad_nonempty_of_interior_nonempty`,
  `envelopeFun_eq_on_closure_iff_rangeGrad_subset`: closed-envelope representation (`lem:4`).
* `clarkeConvexSubdiff_subset_subdifferential`, `multivaluedDom_clarkeConvexSubdiff_eq`,
  `clarkeConvexSubdiff_eq_subdifferential_of_mem_interior`: Rockafellar identities
  (`eq:7`–`eq:9`).
* `subdifferential_inter_eq_argMaxEnvelope`, `gradClusterSet_subset_subdifferential_inter`,
  `multivaluedDom_argMaxEnvelope_inter_closure_eq`,
  `subdifferential_eq_convexHull_inter_of_mem_interior`,
  `clarkeConvexSubdiff_subset_closure_convexHull_inter`, `lemma_5`: envelope-subdifferential
  duality (`lem:5`).
* `convex_coordSingSet_eq_and_subset`, `convex_coordSingSet_empty_of_const_coord`,
  `exists_ccSurfaceFamily_coordSingSet`, `exists_ccSurfaceFamily_singSet`: singular-set covering
  (`th:2`).
* `image_rangeGrad_eq_exposedPoints_epigraph_fenchelConjugate`: exposed-point characterization
  (`prop:1`).

## Source correspondence

Corresponds to Section 3 (`main.tex` lines 710–1018) of `arXiv:2212.09954`, proved under
standard Lean axioms.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_09954

open Filter Metric Set TauCeti Topology
open scoped InnerProductSpace Pointwise

public section

/-! ### Strict-minimum separation (`lem:3`) -/

/-- A closed convex extended-real function never attaining `⊥` with a finite strict global minimum
at `x₀` stays strictly bounded above `f x₀` by a uniform positive gap outside any open ball
`ball x₀ ε`. -/
theorem exists_gap_of_strict_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) (hmin : ∀ x, x ≠ x₀ → f x₀ < f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x : E, ε ≤ ‖x - x₀‖ → (((f x₀).toReal + δ : ℝ) : EReal) ≤ f x := by
  by_cases hne : (Metric.sphere x₀ ε).Nonempty
  · have hcomp : IsCompact (Metric.sphere x₀ ε) := isCompact_sphere x₀ ε
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      LowerSemicontinuousOn.exists_isMinOn hne hcomp (hlsc.lowerSemicontinuousOn _)
    have hz₀_ne : z₀ ≠ x₀ := by
      intro heq
      rw [Metric.mem_sphere, heq, dist_self] at hz₀_mem
      linarith
    obtain ⟨r, hr_low, hr_high⟩ := EReal.exists_between_coe_real (hmin z₀ hz₀_ne)
    have hr_gt : (f x₀).toReal < r := by
      rw [← EReal.coe_toReal hx₀ (hbot x₀), EReal.coe_lt_coe_iff] at hr_low
      exact hr_low
    refine ⟨r - (f x₀).toReal, sub_pos.mpr hr_gt, fun x hx ↦ ?_⟩
    rw [show (f x₀).toReal + (r - (f x₀).toReal) = r by ring]
    by_cases hfx_top : f x = ⊤
    · simp [hfx_top]
    · have hx_pos : 0 < ‖x - x₀‖ := lt_of_lt_of_le hε hx
      set t : ℝ := ε / ‖x - x₀‖
      have ht_pos : 0 < t := div_pos hε hx_pos
      have ht_le : t ≤ 1 := (div_le_one hx_pos).mpr hx
      set z : E := (1 - t) • x₀ + t • x
      have hz_sphere : z ∈ Metric.sphere x₀ ε := by
        rw [Metric.mem_sphere, dist_eq_norm]
        have hz_sub : z - x₀ = t • (x - x₀) := by dsimp only [z]; module
        rw [hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hx_pos.ne']
      have hz_ge : (r : EReal) ≤ f z := hr_high.le.trans (hz₀_min hz_sphere)
      have hz_conv := le_coe_of_convex_epigraph hconv hx₀ hfx_top
        (sub_nonneg.mpr ht_le) ht_pos.le (by ring)
      change f z ≤ _ at hz_conv
      have hreal := hz_ge.trans hz_conv
      rw [EReal.coe_le_coe_iff] at hreal
      have hmul : t * r ≤ t * (f x).toReal := by
        have h1 : r - (f x₀).toReal ≤ t * ((f x).toReal - (f x₀).toReal) := by linarith
        have h2 : t * (r - (f x₀).toReal) ≤ r - (f x₀).toReal :=
          mul_le_of_le_one_left (sub_pos.mpr hr_gt).le ht_le
        linarith
      have hfx_coe : ((f x).toReal : EReal) = f x := EReal.coe_toReal hfx_top (hbot x)
      rw [← hfx_coe, EReal.coe_le_coe_iff]
      exact le_of_mul_le_mul_left hmul ht_pos
  · refine ⟨1, zero_lt_one, fun x hx ↦ False.elim (hne ?_)⟩
    have hx_pos : 0 < ‖x - x₀‖ := lt_of_lt_of_le hε hx
    refine ⟨x₀ + (ε / ‖x - x₀‖) • (x - x₀), ?_⟩
    rw [Metric.mem_sphere, dist_self_add_left, norm_smul,
      Real.norm_of_nonneg (div_pos hε hx_pos).le, div_mul_cancel₀ _ hx_pos.ne']

/-- A closed convex extended-real function never attaining `⊥` with a finite strict global minimum
at `x₀` satisfies `f x₀ < ⨅ x ∈ {z | ε ≤ ‖z - x₀‖}, f x` for every `ε > 0`. -/
theorem strict_min_lt_iInf_sphere_compl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) (hmin : ∀ x, x ≠ x₀ → f x₀ < f x)
    {ε : ℝ} (hε : 0 < ε) :
    f x₀ < ⨅ x ∈ {z : E | ε ≤ ‖z - x₀‖}, f x := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap_of_strict_min hconv hlsc hbot hx₀ hmin hε
  have hlt : f x₀ < (((f x₀).toReal + δ : ℝ) : EReal) := by
    nth_rw 1 [← EReal.coe_toReal hx₀ (hbot x₀)]
    rw [EReal.coe_lt_coe_iff]
    linarith
  exact lt_of_lt_of_le hlt (le_iInf fun x ↦ le_iInf fun hx ↦ hgap x hx)

/-- Version of `strict_min_lt_iInf_sphere_compl` on a nontrivial space dropping `f x₀ ≠ ⊤`, since
the strict minimum condition forces `f x₀ < f x ≤ ⊤`. -/
theorem strict_min_lt_iInf_sphere_compl_of_nontrivial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    {x₀ : E} (hmin : ∀ x, x ≠ x₀ → f x₀ < f x)
    {ε : ℝ} (hε : 0 < ε) :
    f x₀ < ⨅ x ∈ {z : E | ε ≤ ‖z - x₀‖}, f x := by
  obtain ⟨x, hx⟩ := exists_ne x₀
  have hx₀ : f x₀ ≠ ⊤ := ne_top_of_lt ((hmin x hx).trans_le le_top)
  exact strict_min_lt_iInf_sphere_compl hconv hlsc hbot hx₀ hmin hε

/-! ### Minimal closed envelope representation (`lem:4`) -/

/-- If `interior {z | f z ≠ ⊤}` is nonempty for a convex `EReal` function never taking `⊥`, then
`rangeGrad f` is nonempty. -/
theorem rangeGrad_nonempty_of_interior_nonempty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) (hbot : ∀ x, f x ≠ ⊥)
    (hne : (interior {z | f z ≠ ⊤}).Nonempty) :
    (rangeGrad f).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_cl : x₀ ∈ closure (domGrad f) := interior_subset_closure_domGrad hconv hbot hx₀
  obtain ⟨x, hx, _⟩ := Metric.mem_closure_iff.mp hx₀_cl 1 zero_lt_one
  exact ⟨gradient (fun z ↦ (f z).toReal) x, mem_rangeGrad_iff.mpr ⟨x, hx, rfl⟩⟩

private lemma openSegment_closure_interior_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : Convex ℝ S) {x x₀ : E}
    (hx : x ∈ closure S) (hx₀ : x₀ ∈ interior S) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - t) • x + t • x₀ ∈ interior S := by
  have ht1 : 0 < t := ht.1
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨t * r / 2, by positivity, ?_⟩)
  intro w hw
  have hw_norm : ‖w - ((1 - t) • x + t • x₀)‖ < t * r / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  obtain ⟨x', hx'_S, hx'_dist⟩ :=
    Metric.mem_closure_iff.mp hx (t * r / (2 * (1 - t))) (by positivity)
  set v : E := x₀ + t⁻¹ • (w - ((1 - t) • x + t • x₀) + (1 - t) • (x - x'))
  have hv_ball : v ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht1.le)]
    have hnorm1 : ‖(1 - t) • (x - x')‖ < t * r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg h1t.le, ← dist_eq_norm]
      calc (1 - t) * dist x x'
          < (1 - t) * (t * r / (2 * (1 - t))) := mul_lt_mul_of_pos_left hx'_dist h1t
        _ = t * r / 2 := by field_simp [h1t.ne']
    have hsum : ‖w - ((1 - t) • x + t • x₀) + (1 - t) • (x - x')‖ < t * r :=
      (norm_add_le _ _).trans_lt (by linarith)
    calc t⁻¹ * ‖w - ((1 - t) • x + t • x₀) + (1 - t) • (x - x')‖
        < t⁻¹ * (t * r) := mul_lt_mul_of_pos_left hsum (inv_pos.mpr ht1)
      _ = r := inv_mul_cancel_left₀ ht1.ne' r
  have hw_eq : w = (1 - t) • x' + t • v := by
    dsimp only [v]
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht1.ne', one_smul]
    module
  rw [hw_eq]
  exact hS hx'_S (hball hv_ball) h1t.le ht1.le (by ring)

private lemma lsc_fenchelConjugate_sub_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → EReal) (x₀ : E) :
    LowerSemicontinuous
      (fun y ↦ fenchelConjugate (innerₗ E) f y - ((⟪x₀, y⟫_ℝ : ℝ) : EReal)) := by
  have hcont : Continuous (fun y : E ↦ -⟪x₀, y⟫_ℝ) :=
    (continuous_inner.comp (continuous_const.prodMk continuous_id)).neg
  have hadd : LowerSemicontinuous
      (fun y ↦ fenchelConjugate (innerₗ E) f y + ((-⟪x₀, y⟫_ℝ : ℝ) : EReal)) :=
    (lowerSemicontinuous_fenchelConjugate_innerₗ f).add'
      (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous
      fun _ ↦ EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  simpa [sub_eq_add_neg, EReal.coe_neg] using hadd

private lemma mem_subdifferential_of_toReal_add_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} {x y : E}
    (hx_top : f x ≠ ⊤) (hx_bot : f x ≠ ⊥)
    (hy_top : fenchelConjugate (innerₗ E) f y ≠ ⊤)
    (hy_bot : fenchelConjugate (innerₗ E) f y ≠ ⊥)
    (heq : (f x).toReal + (fenchelConjugate (innerₗ E) f y).toReal = ⟪x, y⟫_ℝ) :
    y ∈ subdifferential (innerₗ E) f x := by
  rw [mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ E),
    ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hy_top hy_bot,
    ← EReal.coe_add, innerₗ_apply_apply, EReal.coe_eq_coe_iff]
  exact heq

private lemma envelopeFun_eq_of_mem_domGrad_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) (C : Set E) {x : E}
    (hx_dom : x ∈ domGrad f) (hy_C : gradient (fun z ↦ (f z).toReal) x ∈ C) :
    envelopeFun f C x = f x := by
  obtain ⟨hx_int, hx_diff⟩ := mem_domGrad_iff.mp hx_dom
  have hx_ne : f x ≠ ⊤ := interior_subset hx_int
  set y : E := gradient (fun z ↦ (f z).toReal) x
  have hy_sub : y ∈ subdifferential (innerₗ E) f x :=
    gradient_toReal_mem_subdifferential hconv hbot hx_ne hx_diff
  have hy_top : fenchelConjugate (innerₗ E) f y ≠ ⊤ :=
    fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hy_sub
  have hy_bot : fenchelConjugate (innerₗ E) f y ≠ ⊥ :=
    fenchelConjugate_ne_bot (innerₗ E) hx_ne y
  have heq_add := toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hy_sub
  simp only [innerₗ_apply_apply] at heq_add
  have hf_coe : ((f x).toReal : EReal) = f x := EReal.coe_toReal hx_ne (hbot x)
  have hf_eq_sub : f x = ((⟪x, y⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f y := by
    rw [← hf_coe, ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    linarith
  refine le_antisymm (envelopeFun_le hconv hlsc hbot C x) ?_
  rw [hf_eq_sub, envelopeFun_apply]
  exact le_iSup₂ (f := fun z _ ↦
    ((⟪x, z⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f z) y hy_C

private lemma envelopeFun_eqOn_open_of_eqOn_domGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    {U : Set E} (hU_open : IsOpen U) (hU_sub : U ⊆ interior {z | f z ≠ ⊤})
    {C : Set E} (hC_bot : ∀ x, envelopeFun f C x ≠ ⊥)
    (hdom : ∀ x ∈ U ∩ domGrad f, envelopeFun f C x = f x) :
    ∀ x ∈ U, envelopeFun f C x = f x := by
  have hU_env : U ⊆ interior {z | envelopeFun f C z ≠ ⊤} :=
    interior_maximal (fun z hz ↦ ne_top_of_le_ne_top (interior_subset (hU_sub hz))
      (envelopeFun_le hconv hlsc hbot C z)) hU_open
  have hcont_env : ContinuousOn (fun z ↦ (envelopeFun f C z).toReal) U :=
    (continuousOn_toReal_of_convex (envelopeFun_convex_epigraph f C) hC_bot).mono hU_env
  have hcont_f : ContinuousOn (fun z ↦ (f z).toReal) U :=
    (continuousOn_toReal_of_convex hconv hbot).mono hU_sub
  intro x hxU
  have hx_int : x ∈ interior {z | f z ≠ ⊤} := hU_sub hxU
  have hx_ne : f x ≠ ⊤ := interior_subset hx_int
  have hx_env_ne : envelopeFun f C x ≠ ⊤ :=
    ne_top_of_le_ne_top hx_ne (envelopeFun_le hconv hlsc hbot C x)
  have hcl_dom : x ∈ closure (U ∩ domGrad f) := by
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hxU)
    obtain ⟨z, hz_dom, hz_dist⟩ := Metric.mem_closure_iff.mp
      (interior_subset_closure_domGrad hconv hbot hx_int) (min r δ) (lt_min hr hδ)
    have hz_ball : z ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_comm]
      exact hz_dist.trans_le (min_le_right r δ)
    refine ⟨z, ⟨hδ_ball hz_ball, hz_dom⟩, hz_dist.trans_le (min_le_left r δ)⟩
  have hne_flt : (𝓝[U ∩ domGrad f] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl_dom
  have hlim_env : Tendsto (fun z ↦ (envelopeFun f C z).toReal)
      (𝓝[U ∩ domGrad f] x) (𝓝 (envelopeFun f C x).toReal) :=
    (hcont_env.continuousAt (hU_open.mem_nhds hxU)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_f : Tendsto (fun z ↦ (f z).toReal) (𝓝[U ∩ domGrad f] x) (𝓝 (f x).toReal) :=
    (hcont_f.continuousAt (hU_open.mem_nhds hxU)).tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun z ↦ (envelopeFun f C z).toReal) =ᶠ[𝓝[U ∩ domGrad f] x] fun z ↦ (f z).toReal :=
    eventually_nhdsWithin_of_forall fun z hz ↦ by dsimp only; rw [hdom z hz]
  have hreal_eq := tendsto_nhds_unique (hlim_env.congr' hev) hlim_f
  have h1 : ((envelopeFun f C x).toReal : EReal) = envelopeFun f C x :=
    EReal.coe_toReal hx_env_ne (hC_bot x)
  have h2 : ((f x).toReal : EReal) = f x := EReal.coe_toReal hx_ne (hbot x)
  rw [← h1, ← h2, hreal_eq]

/-- Closed convex envelope `envelopeFun f A` coincides with `f` on `closure {z | f z ≠ ⊤}` if
and only if `rangeGrad f ⊆ A`. -/
theorem envelopeFun_eq_on_closure_iff_rangeGrad_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    (hne : (interior {z | f z ≠ ⊤}).Nonempty)
    {A : Set E} (hA : IsClosed A) :
    (∀ x ∈ closure {z | f z ≠ ⊤}, envelopeFun f A x = f x) ↔ rangeGrad f ⊆ A := by
  constructor
  · intro heq y₀ hy₀
    obtain ⟨x₀, hx₀_dom, rfl⟩ := mem_rangeGrad_iff.mp hy₀
    set y₀ : E := gradient (fun z ↦ (f z).toReal) x₀
    obtain ⟨hx₀_int, hx₀_diff⟩ := mem_domGrad_iff.mp hx₀_dom
    have hx₀_ne : f x₀ ≠ ⊤ := interior_subset hx₀_int
    have hx₀_coe : ((f x₀).toReal : EReal) = f x₀ := EReal.coe_toReal hx₀_ne (hbot x₀)
    have hf_eq : envelopeFun f A x₀ = f x₀ := heq x₀ (subset_closure hx₀_ne)
    by_contra hy₀_not
    obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hA.isOpen_compl y₀ hy₀_not
    let g : E → EReal :=
      fun y ↦ fenchelConjugate (innerₗ E) f y - ((⟪x₀, y⟫_ℝ : ℝ) : EReal)
    have hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
      have heq_set : {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} =
          {p : E × ℝ | fenchelConjugate (innerₗ E) f p.1 +
            ((innerₗ E p.1 (-x₀) + 0 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
        ext p; simp [g, sub_eq_add_neg, innerₗ_apply_apply, real_inner_comm]
      rw [heq_set, convex_epigraph_add_affine_iff (innerₗ E) (-x₀) 0]
      exact convex_epigraph_fenchelConjugate (innerₗ E) f
    have hg_lsc : LowerSemicontinuous g := lsc_fenchelConjugate_sub_inner f x₀
    have hg_bot : ∀ y, g y ≠ ⊥ := fun y ↦ by
      have hf_bot := fenchelConjugate_ne_bot (innerₗ E) hx₀_ne y
      dsimp only [g]
      rw [sub_eq_add_neg, ← EReal.coe_neg]
      exact EReal.add_ne_bot_iff.mpr ⟨hf_bot, EReal.coe_ne_bot _⟩
    have hy₀_sub : y₀ ∈ subdifferential (innerₗ E) f x₀ :=
      gradient_toReal_mem_subdifferential hconv hbot hx₀_ne hx₀_diff
    have hy₀_top : fenchelConjugate (innerₗ E) f y₀ ≠ ⊤ :=
      fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hy₀_sub
    have hy₀_bot : fenchelConjugate (innerₗ E) f y₀ ≠ ⊥ :=
      fenchelConjugate_ne_bot (innerₗ E) hx₀_ne y₀
    have hconj_eq : (f x₀).toReal + (fenchelConjugate (innerₗ E) f y₀).toReal = ⟪x₀, y₀⟫_ℝ := by
      simpa [innerₗ_apply_apply] using
        toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hy₀_sub
    have hg_y₀ : g y₀ = ((-(f x₀).toReal : ℝ) : EReal) := by
      dsimp only [g]
      rw [← EReal.coe_toReal hy₀_top hy₀_bot, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      linarith
    have hg_y₀_top : g y₀ ≠ ⊤ := by rw [hg_y₀]; exact EReal.coe_ne_top _
    have hg_min : ∀ y, y ≠ y₀ → g y₀ < g y := fun y hy_ne ↦ by
      by_cases hy_top : fenchelConjugate (innerₗ E) f y = ⊤
      · have hgt : g y = ⊤ := by
          dsimp only [g]
          rw [hy_top, sub_eq_add_neg, ← EReal.coe_neg,
            EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        rw [hgt, lt_top_iff_ne_top]
        exact hg_y₀_top
      · have hy_bot : fenchelConjugate (innerₗ E) f y ≠ ⊥ :=
          fenchelConjugate_ne_bot (innerₗ E) hx₀_ne y
        have hfy := le_toReal_add_toReal_fenchelConjugate (innerₗ E) hx₀_ne hy_top
        simp only [innerₗ_apply_apply] at hfy
        rw [hg_y₀]
        dsimp only [g]
        rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
        by_contra! hle
        have hsub_y := mem_subdifferential_of_toReal_add_eq hx₀_ne (hbot x₀) hy_top hy_bot
          (by linarith)
        have hdom_nhds : ∀ᶠ z in 𝓝 x₀, f z ≠ ⊤ :=
          Filter.eventually_of_mem (isOpen_interior.mem_nhds hx₀_int) fun z hz ↦
            interior_subset hz
        exact hy_ne (gradient_toReal_eq_of_mem_subdifferential hsub_y hdom_nhds hx₀_diff).symm
    obtain ⟨δ, hδ, hgap⟩ :=
      exists_gap_of_strict_min hg_conv hg_lsc hg_bot hg_y₀_top hg_min hε
    have hg_toReal : (g y₀).toReal = -(f x₀).toReal := by rw [hg_y₀, EReal.toReal_coe]
    have hupp : envelopeFun f A x₀ ≤ (((f x₀).toReal - δ : ℝ) : EReal) := by
      rw [envelopeFun_apply]
      refine iSup₂_le fun z hzA ↦ ?_
      by_cases hz_top : fenchelConjugate (innerₗ E) f z = ⊤
      · simp [hz_top, EReal.sub_top]
      · have hz_bot : fenchelConjugate (innerₗ E) f z ≠ ⊥ :=
          fenchelConjugate_ne_bot (innerₗ E) hx₀_ne z
        have hz_dist : ε ≤ ‖z - y₀‖ := by
          by_contra! hlt
          exact hball_sub (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hlt)) hzA
        have hgap_z := hgap z hz_dist
        rw [hg_toReal] at hgap_z
        dsimp only [g] at hgap_z
        rw [← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_sub, EReal.coe_le_coe_iff]
          at hgap_z ⊢
        linarith
    have hlt_f : (((f x₀).toReal - δ : ℝ) : EReal) < f x₀ := by
      conv_rhs => rw [← hx₀_coe]
      rw [EReal.coe_lt_coe_iff]
      linarith
    exact not_le_of_gt (lt_of_le_of_lt hupp hlt_f) hf_eq.ge
  · intro hsub
    obtain ⟨y_g, hy_g⟩ := rangeGrad_nonempty_of_interior_nonempty hconv hbot hne
    obtain ⟨x_g, hx_g_dom, rfl⟩ := mem_rangeGrad_iff.mp hy_g
    obtain ⟨hx_g_int, hx_g_diff⟩ := mem_domGrad_iff.mp hx_g_dom
    have hx_g_ne : f x_g ≠ ⊤ := interior_subset hx_g_int
    set y_g : E := gradient (fun z ↦ (f z).toReal) x_g
    have hy_g_sub : y_g ∈ subdifferential (innerₗ E) f x_g :=
      gradient_toReal_mem_subdifferential hconv hbot hx_g_ne hx_g_diff
    have hy_g_top : fenchelConjugate (innerₗ E) f y_g ≠ ⊤ :=
      fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hy_g_sub
    have hy_g_bot : fenchelConjugate (innerₗ E) f y_g ≠ ⊥ :=
      fenchelConjugate_ne_bot (innerₗ E) hx_g_ne y_g
    have hy_g_A : y_g ∈ A := hsub (mem_rangeGrad_iff.mpr ⟨x_g, hx_g_dom, rfl⟩)
    have henv_bot : ∀ x, envelopeFun f A x ≠ ⊥ := fun x ↦ by
      have hlow : ((⟪x, y_g⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f y_g ≤
          envelopeFun f A x := by
        rw [envelopeFun_apply]
        exact le_iSup₂ (f := fun z _ ↦
          ((⟪x, z⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f z) y_g hy_g_A
      refine ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe
        (⟪x, y_g⟫_ℝ - (fenchelConjugate (innerₗ E) f y_g).toReal)) ?_)
      rw [EReal.coe_sub, EReal.coe_toReal hy_g_top hy_g_bot]
      exact hlow
    have hD_eq : ∀ x ∈ interior {z | f z ≠ ⊤}, envelopeFun f A x = f x :=
      envelopeFun_eqOn_open_of_eqOn_domGrad hconv hlsc hbot isOpen_interior Subset.rfl henv_bot
        fun x ⟨_, hx_dom⟩ ↦ envelopeFun_eq_of_mem_domGrad_mem hconv hlsc hbot A hx_dom
          (hsub (mem_rangeGrad_iff.mpr ⟨x, hx_dom, rfl⟩))
    intro x hx_cl
    refine le_antisymm (envelopeFun_le hconv hlsc hbot A x) ?_
    by_contra! hlt
    have henv_top : envelopeFun f A x ≠ ⊤ := ne_top_of_lt (hlt.trans_le le_top)
    obtain ⟨a, ha_low, ha_high⟩ := EReal.exists_between_coe_real hlt
    have ha_gt : (envelopeFun f A x).toReal < a := by
      rw [← EReal.coe_toReal henv_top (henv_bot x), EReal.coe_lt_coe_iff] at ha_low
      exact ha_low
    obtain ⟨x₀, hx₀_int⟩ := hne
    have hx₀_ne : f x₀ ≠ ⊤ := interior_subset hx₀_int
    have hseg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) • x + t • x₀ ∈ interior {z | f z ≠ ⊤} :=
      fun t ht ↦ openSegment_closure_interior_mem_interior (convex_setOf_ne_top hconv)
        hx_cl hx₀_int ht
    have hline : Tendsto (fun t : ℝ ↦ (1 - t) • x + t • x₀) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x + t • x₀) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have h0 : Tendsto (fun t : ℝ ↦ (1 - t) • x + t • x₀) (𝓝 (0 : ℝ)) (𝓝 x) := by
        simpa using hcont.tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    have hev_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), (a : EReal) < f ((1 - t) • x + t • x₀) :=
      hline.eventually (hlsc.lowerSemicontinuousAt x (a : EReal) ha_high)
    have hev_ineq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        a ≤ (1 - t) * (envelopeFun f A x).toReal + t * (f x₀).toReal := by
      filter_upwards [hev_lt, Ioo_mem_nhdsGT zero_lt_one] with t ht_lt ht_Ioo
      have hz_int := hseg t ht_Ioo
      have hfz_eq : f ((1 - t) • x + t • x₀) =
          envelopeFun f A ((1 - t) • x + t • x₀) := (hD_eq _ hz_int).symm
      have henv_x₀_top : envelopeFun f A x₀ ≠ ⊤ := (hD_eq x₀ hx₀_int).symm ▸ hx₀_ne
      have hconv_seg := le_coe_of_convex_epigraph (envelopeFun_convex_epigraph f A)
        henv_top henv_x₀_top (sub_nonneg.mpr ht_Ioo.2.le) ht_Ioo.1.le (by ring)
      change envelopeFun f A ((1 - t) • x + t • x₀) ≤ _ at hconv_seg
      rw [hD_eq x₀ hx₀_int] at hconv_seg
      have hle := ht_lt.le.trans (hfz_eq ▸ hconv_seg)
      rwa [EReal.coe_le_coe_iff] at hle
    have hlim_rhs :
        Tendsto (fun t : ℝ ↦ (1 - t) * (envelopeFun f A x).toReal + t * (f x₀).toReal)
          (𝓝[>] (0 : ℝ)) (𝓝 (envelopeFun f A x).toReal) := by
      have hcont : Continuous
          (fun t : ℝ ↦ (1 - t) * (envelopeFun f A x).toReal + t * (f x₀).toReal) := by
        fun_prop
      have h0 : Tendsto
          (fun t : ℝ ↦ (1 - t) * (envelopeFun f A x).toReal + t * (f x₀).toReal)
          (𝓝 (0 : ℝ)) (𝓝 (envelopeFun f A x).toReal) := by
        simpa using hcont.tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    have hle_lim : a ≤ (envelopeFun f A x).toReal := ge_of_tendsto hlim_rhs hev_ineq
    linarith

/-! ### Rockafellar identities (`eq:7`–`eq:9`) and envelope-subdifferential duality (`lem:5`) -/

/-- The Clarke-type convex subdifferential is always contained in the ordinary subdifferential
for a proper closed convex function. -/
theorem clarkeConvexSubdiff_subset_subdifferential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ z, f z ≠ ⊥) (x : E) :
    clarkeConvexSubdiff f x ⊆ subdifferential (innerₗ E) f x := by
  rw [clarkeConvexSubdiff_def]
  exact closure_minimal
    (convexHull_min (ConvexAnalysis.gradClusterSet_subset_subdifferential hconv hlsc hbot x)
      (convex_subdifferential (innerₗ E) f x))
    (isClosed_subdifferential (innerₗ E) (fun _ ↦ continuous_const.inner continuous_id) f x)

/-- The effective domains of `clarkeConvexSubdiff f` and `subdifferential (innerₗ E) f`
coincide for a closed convex function whose effective domain has nonempty interior. -/
theorem multivaluedDom_clarkeConvexSubdiff_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ z, f z ≠ ⊥)
    (hne : (interior {z | f z ≠ ⊤}).Nonempty) :
    multivaluedDom (clarkeConvexSubdiff f) = multivaluedDom (subdifferential (innerₗ E) f) := by
  ext x
  simp only [mem_multivaluedDom_iff]
  constructor
  · intro hne_c
    exact hne_c.mono (clarkeConvexSubdiff_subset_subdifferential hconv hlsc hbot x)
  · intro hne_s
    rw [clarkeConvexSubdiff_def]
    exact (ConvexAnalysis.nonempty_gradClusterSet_of_nonempty_subdifferential hconv hbot hne
      hne_s).mono ((subset_convexHull ℝ _).trans subset_closure)

/-- At any interior point of `{z | f z ≠ ⊤}`, `clarkeConvexSubdiff f x` coincides with
`subdifferential (innerₗ E) f x`. -/
theorem clarkeConvexSubdiff_eq_subdifferential_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) (hbot : ∀ z, f z ≠ ⊥)
    {x : E} (hx : x ∈ interior {z | f z ≠ ⊤}) :
    clarkeConvexSubdiff f x = subdifferential (innerₗ E) f x := by
  rw [clarkeConvexSubdiff_def]
  refine Subset.antisymm ?_ ?_
  · exact closure_minimal
      (convexHull_min
        (ConvexAnalysis.gradClusterSet_subset_subdifferential_of_mem_interior hconv hbot hx)
        (convex_subdifferential (innerₗ E) f x))
      (isClosed_subdifferential (innerₗ E) (fun _ ↦ continuous_const.inner continuous_id) f x)
  · rw [ConvexAnalysis.subdifferential_eq_convexHull_gradClusterSet_of_mem_interior hconv hbot hx]
    exact subset_closure

/-- When `envelopeFun f A = f` on `closure {z | f z ≠ ⊤}`, `∂f(x) ∩ A = Arg_A(x)` holds for
every `x ∈ closure {z | f z ≠ ⊤}`. -/
theorem subdifferential_inter_eq_argMaxEnvelope {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} (hproper : ∃ z, f z ≠ ⊤) {A : Set E}
    (heq : ∀ x ∈ closure {z | f z ≠ ⊤}, envelopeFun f A x = f x)
    {x : E} (hx : x ∈ closure {z | f z ≠ ⊤}) :
    subdifferential (innerₗ E) f x ∩ A = argMaxEnvelope f A x := by
  obtain ⟨x_p, hx_p⟩ := hproper
  have hfx_eq : envelopeFun f A x = f x := heq x hx
  ext y
  rw [Set.mem_inter_iff, mem_argMaxEnvelope_iff]
  constructor
  · rintro ⟨hy_sub, hyA⟩
    have hy_top := fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hy_sub
    have hy_bot := fenchelConjugate_ne_bot (innerₗ E) hx_p y
    have hx_top := ne_top_of_mem_subdifferential (innerₗ E) hy_sub
    have hx_bot := ne_bot_of_mem_subdifferential (innerₗ E) hy_sub
    have hadd := toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hy_sub
    simp only [innerₗ_apply_apply] at hadd
    refine ⟨hyA, hy_top, fun z hzA ↦ ?_⟩
    have hze : ((⟪x, z⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f z ≤ f x := by
      rw [← hfx_eq, envelopeFun_apply]
      exact le_iSup₂ (f := fun w _ ↦
        ((⟪x, w⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f w) z hzA
    refine hze.trans ?_
    have hx_coe : ((f x).toReal : EReal) = f x := EReal.coe_toReal hx_top hx_bot
    have hy_coe : ((fenchelConjugate (innerₗ E) f y).toReal : EReal) =
        fenchelConjugate (innerₗ E) f y := EReal.coe_toReal hy_top hy_bot
    rw [← hx_coe, ← hy_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  · rintro ⟨hyA, hy_top, hmax⟩
    have hy_bot := fenchelConjugate_ne_bot (innerₗ E) hx_p y
    have henv_eq : envelopeFun f A x =
        ((⟪x, y⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f y := by
      rw [envelopeFun_apply]
      exact le_antisymm (iSup₂_le fun z hz ↦ hmax z hz)
        (le_iSup₂ (f := fun z _ ↦
          ((⟪x, z⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f z) y hyA)
    have hf_val : f x = ((⟪x, y⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f y :=
      hfx_eq.symm.trans henv_eq
    have hy_coe : ((fenchelConjugate (innerₗ E) f y).toReal : EReal) =
        fenchelConjugate (innerₗ E) f y := EReal.coe_toReal hy_top hy_bot
    have hx_top : f x ≠ ⊤ := by
      rw [hf_val, ← hy_coe, ← EReal.coe_sub]
      exact EReal.coe_ne_top _
    have hx_bot : f x ≠ ⊥ := by
      rw [hf_val, ← hy_coe, ← EReal.coe_sub]
      exact EReal.coe_ne_bot _
    have hx_coe : ((f x).toReal : EReal) = f x := EReal.coe_toReal hx_top hx_bot
    have hf_real : (f x).toReal = ⟪x, y⟫_ℝ - (fenchelConjugate (innerₗ E) f y).toReal := by
      rw [← hx_coe, ← hy_coe, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hf_val
      exact hf_val
    exact ⟨mem_subdifferential_of_toReal_add_eq hx_top hx_bot hy_top hy_bot (by linarith), hyA⟩

/-- If `A` is closed and `rangeGrad f ⊆ A`, every gradient cluster point of a closed convex
function `f` at `x` lies in `subdifferential (innerₗ E) f x ∩ A`. -/
theorem gradClusterSet_subset_subdifferential_inter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    {A : Set E} (hA : IsClosed A) (hsub : rangeGrad f ⊆ A) (x : E) :
    ConvexAnalysis.gradClusterSet f x ⊆ subdifferential (innerₗ E) f x ∩ A := by
  intro z hz
  refine ⟨ConvexAnalysis.gradClusterSet_subset_subdifferential hconv hlsc hbot x hz, ?_⟩
  obtain ⟨u, _, hu_diff, hg_lim⟩ := ConvexAnalysis.mem_gradClusterSet_iff.mp hz
  have hmem_A : ∀ k, gradient (fun w ↦ (f w).toReal) (u k) ∈ A := fun k ↦
    hsub (mem_rangeGrad_iff.mpr ⟨u k, mem_domGrad_iff.mpr (hu_diff k), rfl⟩)
  exact hA.mem_of_tendsto hg_lim (Eventually.of_forall hmem_A)

/-- Domain identity `dom Arg_A ∩ cl(dom f) = dom ∂f` when `A` is closed and `f_A = f` on
`cl(dom f)`. -/
theorem multivaluedDom_argMaxEnvelope_inter_closure_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    (hne : (interior {z | f z ≠ ⊤}).Nonempty)
    {A : Set E} (hA : IsClosed A)
    (heq : ∀ x ∈ closure {z | f z ≠ ⊤}, envelopeFun f A x = f x) :
    multivaluedDom (argMaxEnvelope f A) ∩ closure {z | f z ≠ ⊤} =
      multivaluedDom (subdifferential (innerₗ E) f) := by
  have hproper : ∃ z, f z ≠ ⊤ := ⟨hne.choose, interior_subset hne.choose_spec⟩
  have hsub : rangeGrad f ⊆ A :=
    (envelopeFun_eq_on_closure_iff_rangeGrad_subset hconv hlsc hbot hne hA).mp heq
  ext x
  simp only [Set.mem_inter_iff, mem_multivaluedDom_iff]
  constructor
  · rintro ⟨hx_arg, hx_cl⟩
    rw [← subdifferential_inter_eq_argMaxEnvelope hproper heq hx_cl] at hx_arg
    exact hx_arg.mono Set.inter_subset_left
  · intro hx_sub
    obtain ⟨y, hy⟩ := hx_sub
    have hx_cl : x ∈ closure {z | f z ≠ ⊤} :=
      subset_closure (ne_top_of_mem_subdifferential (innerₗ E) hy)
    have hgrad_ne :=
      ConvexAnalysis.nonempty_gradClusterSet_of_nonempty_subdifferential hconv hbot hne ⟨y, hy⟩
    have hinter_ne : (subdifferential (innerₗ E) f x ∩ A).Nonempty :=
      hgrad_ne.mono (gradClusterSet_subset_subdifferential_inter hconv hlsc hbot hA hsub x)
    rw [subdifferential_inter_eq_argMaxEnvelope hproper heq hx_cl] at hinter_ne
    exact ⟨hinter_ne, hx_cl⟩

/-- At any interior point `x` of `{z | f z ≠ ⊤}`, `∂f(x) = conv(∂f(x) ∩ A)` whenever `A` is
closed and `f_A = f` on `cl(dom f)`. -/
theorem subdifferential_eq_convexHull_inter_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    (hne : (interior {z | f z ≠ ⊤}).Nonempty)
    {A : Set E} (hA : IsClosed A)
    (heq : ∀ x ∈ closure {z | f z ≠ ⊤}, envelopeFun f A x = f x)
    {x₀ : E} (hx₀ : x₀ ∈ interior {z | f z ≠ ⊤}) :
    subdifferential (innerₗ E) f x₀ = convexHull ℝ (subdifferential (innerₗ E) f x₀ ∩ A) := by
  have hproper : ∃ z, f z ≠ ⊤ := ⟨hne.choose, interior_subset hne.choose_spec⟩
  have hsub : rangeGrad f ⊆ A :=
    (envelopeFun_eq_on_closure_iff_rangeGrad_subset hconv hlsc hbot hne hA).mp heq
  obtain ⟨ε, hε, hball_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx₀)
  obtain ⟨R, hR⟩ := exists_norm_le_of_mem_subdifferential hconv hbot
    (isCompact_closedBall x₀ ε) hball_sub
  set K : ℝ := max R 0
  set A_K : Set E := A ∩ Metric.closedBall (0 : E) K
  have hA_K_comp : IsCompact A_K := (isCompact_closedBall (0 : E) K).inter_left hA
  obtain ⟨x₁, hx₁_dom, hx₁_dist⟩ := Metric.mem_closure_iff.mp
    (interior_subset_closure_domGrad hconv hbot hx₀) ε hε
  have hx₁_ball : x₁ ∈ Metric.ball x₀ ε :=
    Metric.mem_ball.mpr (by rw [dist_comm]; exact hx₁_dist)
  have hy₁_sub : gradient (fun z ↦ (f z).toReal) x₁ ∈ subdifferential (innerₗ E) f x₁ :=
    gradient_toReal_mem_subdifferential hconv hbot
      (interior_subset (mem_domGrad_iff.mp hx₁_dom).1) (mem_domGrad_iff.mp hx₁_dom).2
  have hAK_ne : (A_K ∩ {y | fenchelConjugate (innerₗ E) f y ≠ ⊤}).Nonempty :=
    ⟨gradient (fun z ↦ (f z).toReal) x₁, ⟨hsub (mem_rangeGrad_iff.mpr ⟨x₁, hx₁_dom, rfl⟩),
      mem_closedBall_zero_iff.mpr ((hR x₁ (Metric.ball_subset_closedBall hx₁_ball) _
        hy₁_sub).trans (le_max_left R 0))⟩,
      fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hy₁_sub⟩
  have hchar := envelopeFun_char_of_isCompact hconv hlsc hbot hproper hA_K_comp hAK_ne
  have hfin := hchar.2.1
  have hball_eq_AK : ∀ x ∈ Metric.ball x₀ ε, envelopeFun f A_K x = f x :=
    envelopeFun_eqOn_open_of_eqOn_domGrad hconv hlsc hbot Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hball_sub) (fun z ↦ (hfin z).1)
      fun x ⟨hx_b, hx_dom⟩ ↦ by
        have hy_sub := gradient_toReal_mem_subdifferential hconv hbot
          (interior_subset (mem_domGrad_iff.mp hx_dom).1) (mem_domGrad_iff.mp hx_dom).2
        exact envelopeFun_eq_of_mem_domGrad_mem hconv hlsc hbot A_K hx_dom
          ⟨hsub (mem_rangeGrad_iff.mpr ⟨x, hx_dom, rfl⟩), mem_closedBall_zero_iff.mpr
            ((hR x (Metric.ball_subset_closedBall hx_b) _ hy_sub).trans (le_max_left R 0))⟩
  have hx₀_eq := hball_eq_AK x₀ (Metric.mem_ball_self hε)
  have hsub_eq :
      subdifferential (innerₗ E) f x₀ = subdifferential (innerₗ E) (envelopeFun f A_K) x₀ := by
    ext y
    constructor
    · intro hy
      rw [mem_subdifferential_iff_forall_toReal_add_le (innerₗ E)
        (fun z ↦ (hfin z).1) (hfin x₀).2]
      intro x' _
      by_cases hx' : x' = x₀
      · simp [hx']
      · have hnorm_pos : 0 < ‖x' - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx')
        set t : ℝ := min 1 (ε / (2 * ‖x' - x₀‖))
        have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by positivity))
        have ht_le : t ≤ 1 := min_le_left _ _
        set x_t : E := x₀ + t • (x' - x₀)
        have hxt_ball : x_t ∈ Metric.ball x₀ ε := by
          rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
          calc t * ‖x' - x₀‖ ≤ (ε / (2 * ‖x' - x₀‖)) * ‖x' - x₀‖ :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
            _ = ε / 2 := by field_simp [hnorm_pos.ne']
            _ < ε := half_lt_self hε
        have hsub_t := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hy
          (interior_subset (hball_sub (Metric.ball_subset_closedBall hxt_ball)))
        have hconv_t := le_coe_of_convex_epigraph (envelopeFun_convex_epigraph f A_K)
          (hfin x₀).2 (hfin x').2 (sub_nonneg.mpr ht_le) ht_pos.le (by ring)
        have hcomb : (1 - t) • x₀ + t • x' = x_t := by
          dsimp only [x_t]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [hcomb, ← EReal.coe_toReal (hfin x_t).2 (hfin x_t).1, EReal.coe_le_coe_iff] at hconv_t
        have hinner_t : innerₗ E (x_t - x₀) y = t * innerₗ E (x' - x₀) y := by
          dsimp only [x_t]
          rw [add_sub_cancel_left, innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_left]
        rw [hinner_t, ← hx₀_eq, ← hball_eq_AK x_t hxt_ball] at hsub_t
        have hmul : t * innerₗ E (x' - x₀) y ≤
            t * ((envelopeFun f A_K x').toReal - (envelopeFun f A_K x₀).toReal) := by linarith
        linarith [le_of_mul_le_mul_left hmul ht_pos]
    · intro hy
      rw [mem_subdifferential_iff]
      refine ⟨hbot x₀, interior_subset hx₀, fun x' ↦ ?_⟩
      have h1 := add_le_of_mem_subdifferential (innerₗ E) hy x'
      rw [hx₀_eq] at h1
      exact h1.trans (envelopeFun_le hconv hlsc hbot A_K x')
  refine Subset.antisymm ?_
    (convexHull_min Set.inter_subset_left (convex_subdifferential (innerₗ E) f x₀))
  have h1 := hchar.2.2.2.1 x₀
  have h2 := (hchar.2.2.2.2.1 x₀).2.mp hx₀_eq.symm
  rw [← h2] at h1
  conv_lhs => rw [hsub_eq, h1]
  exact convexHull_mono (Set.inter_subset_inter_right _ Set.inter_subset_left)

/-- On `multivaluedDom (clarkeConvexSubdiff f)`, `clarkeConvexSubdiff f x` is contained in
`closure (convexHull ℝ (∂f(x) ∩ A))` whenever `A` is closed and `f_A = f` on `cl(dom f)`. -/
theorem clarkeConvexSubdiff_subset_closure_convexHull_inter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    (hne : (interior {z | f z ≠ ⊤}).Nonempty)
    {A : Set E} (hA : IsClosed A)
    (heq : ∀ x ∈ closure {z | f z ≠ ⊤}, envelopeFun f A x = f x)
    {x : E} (_hx : x ∈ multivaluedDom (clarkeConvexSubdiff f)) :
    clarkeConvexSubdiff f x ⊆ closure (convexHull ℝ (subdifferential (innerₗ E) f x ∩ A)) := by
  have hsub : rangeGrad f ⊆ A :=
    (envelopeFun_eq_on_closure_iff_rangeGrad_subset hconv hlsc hbot hne hA).mp heq
  rw [clarkeConvexSubdiff_def]
  exact closure_mono (convexHull_mono
    (gradClusterSet_subset_subdifferential_inter hconv hlsc hbot hA hsub x))

/-- Bundled envelope-subdifferential duality for a closed set `A` satisfying `f_A = f` on
`cl(dom f)`. -/
theorem lemma_5 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    (hne : (interior {z | f z ≠ ⊤}).Nonempty)
    {A : Set E} (hA : IsClosed A)
    (heq : ∀ x ∈ closure {z | f z ≠ ⊤}, envelopeFun f A x = f x) :
    (∀ x ∈ closure {z | f z ≠ ⊤},
      subdifferential (innerₗ E) f x ∩ A = argMaxEnvelope f A x) ∧
      (multivaluedDom (argMaxEnvelope f A) ∩ closure {z | f z ≠ ⊤} =
          multivaluedDom (subdifferential (innerₗ E) f) ∧
        multivaluedDom (subdifferential (innerₗ E) f) =
          multivaluedDom (clarkeConvexSubdiff f)) ∧
      (∀ x ∈ interior {z | f z ≠ ⊤},
        clarkeConvexSubdiff f x = subdifferential (innerₗ E) f x ∧
          subdifferential (innerₗ E) f x =
            convexHull ℝ (subdifferential (innerₗ E) f x ∩ A)) ∧
      (∀ x ∈ multivaluedDom (clarkeConvexSubdiff f),
        clarkeConvexSubdiff f x ⊆
          closure (convexHull ℝ (subdifferential (innerₗ E) f x ∩ A))) := by
  have hproper : ∃ z, f z ≠ ⊤ := ⟨hne.choose, interior_subset hne.choose_spec⟩
  refine ⟨fun x hx ↦ subdifferential_inter_eq_argMaxEnvelope hproper heq hx,
    ⟨multivaluedDom_argMaxEnvelope_inter_closure_eq hconv hlsc hbot hne hA heq,
      (multivaluedDom_clarkeConvexSubdiff_eq hconv hlsc hbot hne).symm⟩,
    fun x hx ↦ ⟨clarkeConvexSubdiff_eq_subdifferential_of_mem_interior hconv hbot hx,
      subdifferential_eq_convexHull_inter_of_mem_interior hconv hlsc hbot hne hA heq hx⟩,
    fun x hx ↦ clarkeConvexSubdiff_subset_closure_convexHull_inter hconv hlsc hbot hne hA heq hx⟩

/-! ### Covering of convex singular sets by `c-c` surfaces (`th:2`) -/

private lemma exists_coord_ne_of_subset_closure_convexHull {n : ℕ}
    {j : Fin (n + 1)} {T S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hT : T ⊆ closure (convexHull ℝ S))
    {y₁ y₂ : EuclideanSpace ℝ (Fin (n + 1))} (hy₁ : y₁ ∈ T) (hy₂ : y₂ ∈ T) (hne : y₁ j ≠ y₂ j) :
    ∃ w₁ ∈ S, ∃ w₂ ∈ S, w₁ j ≠ w₂ j := by
  by_contra! hconst
  have hS_ne : S.Nonempty := by
    by_contra h_emp
    rw [Set.not_nonempty_iff_eq_empty] at h_emp
    have hT_emp := hT hy₁
    rw [h_emp, convexHull_empty, closure_empty] at hT_emp
    exact hT_emp
  obtain ⟨w₀, hw₀⟩ := hS_ne
  let H : Set (EuclideanSpace ℝ (Fin (n + 1))) := {w | w j = w₀ j}
  have hS_H : S ⊆ H := fun w hw ↦ hconst w hw w₀ hw₀
  have hH_conv : Convex ℝ H := fun a ha b hb α β _ _ hαβ ↦ by
    change (α • a + β • b) j = w₀ j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show a j = w₀ j from ha, show b j = w₀ j from hb]
    calc α * w₀ j + β * w₀ j = (α + β) * w₀ j := by ring
      _ = w₀ j := by rw [hαβ, one_mul]
  have hH_cl : IsClosed H :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j) continuous_const
  have hcl_H : closure (convexHull ℝ S) ⊆ H := closure_minimal (convexHull_min hS_H hH_conv) hH_cl
  exact hne ((hcl_H (hT hy₁)).trans (hcl_H (hT hy₂)).symm)

/-- Coordinate singular-set identities and inclusions relating `∂f`, `\overline{∂} f`, and
`Σ^j_A(∂f)` for closed `A ⊇ range ∇f`. -/
theorem convex_coordSingSet_eq_and_subset {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    (hne : (interior {z | f z ≠ ⊤}).Nonempty)
    (j : Fin (n + 1)) {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hA : IsClosed A) (hsub : rangeGrad f ⊆ A) :
    (coordSingSet j Set.univ (subdifferential (innerₗ _) f) ∩ interior {z | f z ≠ ⊤} =
        coordSingSet j Set.univ (clarkeConvexSubdiff f) ∩ interior {z | f z ≠ ⊤}) ∧
      (coordSingSet j Set.univ (clarkeConvexSubdiff f) ∩ interior {z | f z ≠ ⊤} =
        coordSingSet j A (subdifferential (innerₗ _) f) ∩ interior {z | f z ≠ ⊤}) ∧
      (coordSingSet j Set.univ (clarkeConvexSubdiff f) ⊆
        coordSingSet j A (subdifferential (innerₗ _) f)) := by
  have heq : ∀ x ∈ closure {z | f z ≠ ⊤}, envelopeFun f A x = f x :=
    (envelopeFun_eq_on_closure_iff_rangeGrad_subset hconv hlsc hbot hne hA).mpr hsub
  have hdom_eq := multivaluedDom_clarkeConvexSubdiff_eq hconv hlsc hbot hne
  have hinc : coordSingSet j Set.univ (clarkeConvexSubdiff f) ⊆
      coordSingSet j A (subdifferential (innerₗ _) f) := by
    intro x hx
    rw [mem_coordSingSet_iff] at hx ⊢
    obtain ⟨hx_dom, y₁, ⟨hy₁, _⟩, y₂, ⟨hy₂, _⟩, hy_ne⟩ := hx
    have hx_dom' : x ∈ multivaluedDom (subdifferential (innerₗ _) f) :=
      hdom_eq ▸ (mem_multivaluedDom_iff.mpr hx_dom)
    have hcl_sub := clarkeConvexSubdiff_subset_closure_convexHull_inter hconv hlsc hbot hne hA heq
      (mem_multivaluedDom_iff.mpr hx_dom)
    exact ⟨mem_multivaluedDom_iff.mp hx_dom',
      exists_coord_ne_of_subset_closure_convexHull hcl_sub hy₁ hy₂ hy_ne⟩
  have heq₁ : coordSingSet j Set.univ (subdifferential (innerₗ _) f) ∩ interior {z | f z ≠ ⊤} =
      coordSingSet j Set.univ (clarkeConvexSubdiff f) ∩ interior {z | f z ≠ ⊤} := by
    ext x
    simp only [Set.mem_inter_iff, mem_coordSingSet_iff]
    refine and_congr_left fun hx_int ↦ ?_
    rw [clarkeConvexSubdiff_eq_subdifferential_of_mem_interior hconv hbot hx_int]
  have heq₂ : coordSingSet j Set.univ (clarkeConvexSubdiff f) ∩ interior {z | f z ≠ ⊤} =
      coordSingSet j A (subdifferential (innerₗ _) f) ∩ interior {z | f z ≠ ⊤} := by
    refine Subset.antisymm (fun x ⟨hx_c, hx_int⟩ ↦ ⟨hinc hx_c, hx_int⟩) ?_
    rintro x ⟨hx_A, hx_int⟩
    have hx_mem : x ∈ coordSingSet j Set.univ (subdifferential (innerₗ _) f) ∩
        interior {z | f z ≠ ⊤} := by
      rw [mem_coordSingSet_iff] at hx_A
      rw [Set.mem_inter_iff, mem_coordSingSet_iff]
      obtain ⟨y₁, ⟨hy₁_s, _⟩, y₂, ⟨hy₂_s, _⟩, hy_ne⟩ := hx_A.2
      exact ⟨⟨hx_A.1, y₁, ⟨hy₁_s, trivial⟩, y₂, ⟨hy₂_s, trivial⟩, hy_ne⟩, hx_int⟩
    rwa [heq₁] at hx_mem
  exact ⟨heq₁, heq₂, hinc⟩

/-- If the `j`-th coordinate is constant on `A`, then `coordSingSet j A (∂f)` is empty. -/
theorem convex_coordSingSet_empty_of_const_coord {n : ℕ}
    (f : EuclideanSpace ℝ (Fin (n + 1)) → EReal) (j : Fin (n + 1))
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hconst : ∀ y ∈ A, ∀ z ∈ A, y j = z j) :
    coordSingSet j A (subdifferential (innerₗ _) f) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨_, y₁, ⟨_, hy₁⟩, y₂, ⟨_, hy₂⟩, hne⟩ := mem_coordSingSet_iff.mp hx
  exact hne (hconst y₁ hy₁ y₂ hy₂)

private lemma exists_rat_ball_pair_of_coord_lt {n : ℕ} (j : Fin (n + 1))
    {A s : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hA_cl : A ⊆ closure s)
    {y₁ y₂ : EuclideanSpace ℝ (Fin (n + 1))} (hy₁ : y₁ ∈ A) (hy₂ : y₂ ∈ A)
    (hy_lt : y₁ j < y₂ j) {ε : ℝ} (hε : 0 < ε) :
    ∃ p₁ ∈ s, ∃ p₂ ∈ s, ∃ r₁ : ℚ, ∃ r₂ : ℚ, 0 < r₁ ∧ 0 < r₂ ∧
      y₁ ∈ A ∩ Metric.closedBall p₁ (r₁ : ℝ) ∧
      y₂ ∈ A ∩ Metric.closedBall p₂ (r₂ : ℝ) ∧
      (∀ y ∈ (A ∩ Metric.closedBall p₂ (r₂ : ℝ)) - (A ∩ Metric.closedBall p₁ (r₁ : ℝ)),
        0 < y j) ∧
      Metric.diam (rescaleSet j
        ((A ∩ Metric.closedBall p₂ (r₂ : ℝ)) - (A ∩ Metric.closedBall p₁ (r₁ : ℝ)))) < ε := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let Φ : E × E → E := fun p ↦ ((p.2 - p.1) j)⁻¹ • (p.2 - p.1)
  have hsub_cont : ContinuousAt (fun p : E × E ↦ p.2 - p.1) (y₁, y₂) :=
    continuousAt_snd.sub continuousAt_fst
  have hj_cont : Continuous (fun z : E ↦ z j) :=
    PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j
  have hΦ_cont : ContinuousAt Φ (y₁, y₂) := by
    have hj_ne : (y₂ - y₁) j ≠ 0 := (sub_pos.mpr hy_lt).ne'
    exact ((hj_cont.continuousAt.comp hsub_cont).inv₀ hj_ne).smul hsub_cont
  obtain ⟨δ₀, hδ₀, hδ₀_map⟩ := Metric.continuousAt_iff.mp hΦ_cont (ε / 4) (by positivity)
  set δ : ℝ := min δ₀ ((y₂ j - y₁ j) / 4)
  have hδ : 0 < δ := lt_min hδ₀ (div_pos (sub_pos.mpr hy_lt) (by norm_num))
  obtain ⟨p₁, hp₁_s, hp₁_dist⟩ := Metric.mem_closure_iff.mp (hA_cl hy₁) (δ / 3) (by positivity)
  obtain ⟨p₂, hp₂_s, hp₂_dist⟩ := Metric.mem_closure_iff.mp (hA_cl hy₂) (δ / 3) (by positivity)
  obtain ⟨r₁, hr₁_low, hr₁_high⟩ := exists_rat_btwn (show dist y₁ p₁ < δ / 2 by linarith)
  obtain ⟨r₂, hr₂_low, hr₂_high⟩ := exists_rat_btwn (show dist y₂ p₂ < δ / 2 by linarith)
  have hr₁_pos : (0 : ℚ) < r₁ := by
    exact_mod_cast (dist_nonneg (x := y₁) (y := p₁)).trans_lt hr₁_low
  have hr₂_pos : (0 : ℚ) < r₂ := by
    exact_mod_cast (dist_nonneg (x := y₂) (y := p₂)).trans_lt hr₂_low
  set B₁ : Set E := A ∩ Metric.closedBall p₁ (r₁ : ℝ)
  set B₂ : Set E := A ∩ Metric.closedBall p₂ (r₂ : ℝ)
  have hB₁_ball : B₁ ⊆ Metric.ball y₁ δ := fun u₁ hu₁ ↦ by
    have h1 : dist u₁ p₁ ≤ (r₁ : ℝ) := Metric.mem_closedBall.mp hu₁.2
    have h2 : dist p₁ y₁ < δ / 3 := by rwa [dist_comm]
    rw [Metric.mem_ball]
    exact (dist_triangle u₁ p₁ y₁).trans_lt (by linarith)
  have hB₂_ball : B₂ ⊆ Metric.ball y₂ δ := fun u₂ hu₂ ↦ by
    have h1 : dist u₂ p₂ ≤ (r₂ : ℝ) := Metric.mem_closedBall.mp hu₂.2
    have h2 : dist p₂ y₂ < δ / 3 := by rwa [dist_comm]
    rw [Metric.mem_ball]
    exact (dist_triangle u₂ p₂ y₂).trans_lt (by linarith)
  have hpos_pair : ∀ u₁ ∈ B₁, ∀ u₂ ∈ B₂, 0 < (u₂ - u₁) j := fun u₁ hu₁ u₂ hu₂ ↦ by
    have hd₁ : ‖u₁ - y₁‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp (hB₁_ball hu₁)
    have hd₂ : ‖u₂ - y₂‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp (hB₂_ball hu₂)
    have ha₁ : |(u₁ - y₁) j| < δ := (abs_coord_le_norm j (u₁ - y₁)).trans_lt hd₁
    have ha₂ : |(u₂ - y₂) j| < δ := (abs_coord_le_norm j (u₂ - y₂)).trans_lt hd₂
    have h1 := (abs_lt.mp ha₁).2
    have h2 := (abs_lt.mp ha₂).1
    have hδ_le : δ ≤ (y₂ j - y₁ j) / 4 := min_le_right _ _
    have hcoord : (u₂ - u₁) j = (y₂ j - y₁ j) + (u₂ - y₂) j - (u₁ - y₁) j := by
      change u₂ j - u₁ j = y₂ j - y₁ j + (u₂ j - y₂ j) - (u₁ j - y₁ j)
      ring
    linarith
  have hdiam : Metric.diam (rescaleSet j (B₂ - B₁)) < ε := by
    have hdist_Φ : ∀ z ∈ rescaleSet j (B₂ - B₁), dist z (Φ (y₁, y₂)) ≤ ε / 4 := by
      intro z hz
      obtain ⟨y, hy_sub, rfl⟩ := mem_rescaleSet_iff.mp hz
      obtain ⟨u₂, hu₂, u₁, hu₁, rfl⟩ := Set.mem_sub.mp hy_sub
      have hprod_dist : dist (u₁, u₂) (y₁, y₂) < δ₀ := by
        rw [Prod.dist_eq]
        exact max_lt ((Metric.mem_ball.mp (hB₁_ball hu₁)).trans_le (min_le_left _ _))
          ((Metric.mem_ball.mp (hB₂_ball hu₂)).trans_le (min_le_left _ _))
      exact (hδ₀_map hprod_dist).le
    have hdiam_le : Metric.diam (rescaleSet j (B₂ - B₁)) ≤ ε / 2 :=
      Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb ↦
        (dist_triangle a (Φ (y₁, y₂)) b).trans (by
          have ha' := hdist_Φ a ha
          have hb' : dist (Φ (y₁, y₂)) b ≤ ε / 4 := by rw [dist_comm]; exact hdist_Φ b hb
          linarith)
    linarith
  refine ⟨p₁, hp₁_s, p₂, hp₂_s, r₁, r₂, hr₁_pos, hr₂_pos,
    ⟨hy₁, Metric.mem_closedBall.mpr hr₁_low.le⟩,
    ⟨hy₂, Metric.mem_closedBall.mpr hr₂_low.le⟩, fun y hy ↦ ?_, hdiam⟩
  obtain ⟨u₂, hu₂, u₁, hu₁, rfl⟩ := Set.mem_sub.mp hy
  exact hpos_pair u₁ hu₁ u₂ hu₂

/-- If `A` is closed and takes at least two distinct values in the `j`-th coordinate, then
`coordSingSet j A (∂f)` is covered by countably many `c-c` surfaces
`h k ∈ ccSurfaceFamily j (rescaleSet j (C k))` with compact nonempty `C k ⊆ A - A`,
`0 < y j` on `C k`, and `diam (rescaleSet j (C k)) < ε`. -/
theorem exists_ccSurfaceFamily_coordSingSet {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    (j : Fin (n + 1)) {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hA : IsClosed A) (hne_diff : ∃ y ∈ A, ∃ z ∈ A, y j ≠ z j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))))
      (h : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      (∀ k, IsCompact (C k) ∧ (C k).Nonempty ∧ C k ⊆ A - A ∧ (∀ y ∈ C k, 0 < y j) ∧
        Metric.diam (rescaleSet j (C k)) < ε ∧ h k ∈ ccSurfaceFamily j (rescaleSet j (C k))) ∧
      coordSingSet j A (subdifferential (innerₗ _) f) ⊆ ⋃ k, {x | h k x = 0} := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  obtain ⟨s₀, hs₀_count, hs₀_dense⟩ := TopologicalSpace.exists_countable_dense (↥A)
  set s : Set E := Subtype.val '' s₀
  have hs_count : s.Countable := hs₀_count.image Subtype.val
  have hA_cl : A ⊆ closure s := fun y hy ↦ by
    rw [Metric.mem_closure_iff]
    intro r hr
    have hy_cl : (⟨y, hy⟩ : ↥A) ∈ closure s₀ := hs₀_dense.closure_eq ▸ Set.mem_univ _
    obtain ⟨⟨x, hxA⟩, hxs₀, hx_dist⟩ := Metric.mem_closure_iff.mp hy_cl r hr
    exact ⟨x, ⟨⟨x, hxA⟩, hxs₀, rfl⟩, hx_dist⟩
  let B₁Of : ↥s × ↥s × {q : ℚ // 0 < q} × {q : ℚ // 0 < q} → Set E :=
    fun p ↦ A ∩ Metric.closedBall p.1.1 (p.2.2.1.1 : ℝ)
  let B₂Of : ↥s × ↥s × {q : ℚ // 0 < q} × {q : ℚ // 0 < q} → Set E :=
    fun p ↦ A ∩ Metric.closedBall p.2.1.1 (p.2.2.2.1 : ℝ)
  let Idx := {p : ↥s × ↥s × {q : ℚ // 0 < q} × {q : ℚ // 0 < q} //
    (B₁Of p).Nonempty ∧ (B₂Of p).Nonempty ∧ (∀ y ∈ B₂Of p - B₁Of p, 0 < y j) ∧
      Metric.diam (rescaleSet j (B₂Of p - B₁Of p)) < ε}
  have : Countable ↥s := hs_count.to_subtype
  have h_good : ∀ {y₁ y₂ : E}, y₁ ∈ A → y₂ ∈ A → y₁ j < y₂ j →
      ∃ idx : Idx, y₁ ∈ B₁Of idx.1 ∧ y₂ ∈ B₂Of idx.1 := fun {y₁ y₂} hy₁ hy₂ hy_lt ↦ by
    obtain ⟨p₁, hp₁, p₂, hp₂, r₁, r₂, hr₁, hr₂, hy₁_B, hy₂_B, hpos, hdiam⟩ :=
      exists_rat_ball_pair_of_coord_lt j hA_cl hy₁ hy₂ hy_lt hε
    refine ⟨⟨(⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩),
      ⟨y₁, hy₁_B⟩, ⟨y₂, hy₂_B⟩, hpos, hdiam⟩, hy₁_B, hy₂_B⟩
  have hIdx_ne : Nonempty Idx := by
    obtain ⟨y, hy, z, hz, hyz⟩ := hne_diff
    rcases lt_or_gt_of_ne hyz with hlt | hgt
    · exact ⟨(h_good hy hz hlt).choose⟩
    · exact ⟨(h_good hz hy hgt).choose⟩
  obtain ⟨α, hα_surj⟩ := exists_surjective_nat Idx
  have hsurf : ∀ idx : Idx, ∃ h_fn ∈ ccSurfaceFamily j (rescaleSet j (B₂Of idx.1 - B₁Of idx.1)),
      pairSingSet (subdifferential (innerₗ _) f) (B₁Of idx.1) (B₂Of idx.1) ⊆
        {x | h_fn x = 0} := fun idx ↦ by
    have hB₁_comp : IsCompact (B₁Of idx.1) := (isCompact_closedBall _ _).inter_left hA
    have hB₂_comp : IsCompact (B₂Of idx.1) := (isCompact_closedBall _ _).inter_left hA
    exact exists_ccSurfaceFamily_pairSingSet hconv hlsc hbot j hB₁_comp idx.2.1 hB₂_comp
      idx.2.2.1 idx.2.2.2.1
  choose h_idx h_idx_mem h_idx_cov using hsurf
  refine ⟨fun k ↦ B₂Of (α k).1 - B₁Of (α k).1, fun k ↦ h_idx (α k), fun k ↦ ?_, ?_⟩
  · have hB₁_comp : IsCompact (B₁Of (α k).1) := (isCompact_closedBall _ _).inter_left hA
    have hB₂_comp : IsCompact (B₂Of (α k).1) := (isCompact_closedBall _ _).inter_left hA
    have hC_comp : IsCompact (B₂Of (α k).1 - B₁Of (α k).1) := by
      have heq_img : B₂Of (α k).1 - B₁Of (α k).1 =
          (fun p : E × E ↦ p.1 - p.2) '' (B₂Of (α k).1 ×ˢ B₁Of (α k).1) := by
        ext w
        simp [Set.mem_sub]
      rw [heq_img]
      exact (hB₂_comp.prod hB₁_comp).image continuous_sub
    exact ⟨hC_comp, (α k).2.2.1.sub (α k).2.1,
      Set.sub_subset_sub Set.inter_subset_left Set.inter_subset_left,
      (α k).2.2.2.1, (α k).2.2.2.2, h_idx_mem (α k)⟩
  · intro x hx
    obtain ⟨_, y₁, ⟨hy₁_s, hy₁_A⟩, y₂, ⟨hy₂_s, hy₂_A⟩, hy_ne⟩ := mem_coordSingSet_iff.mp hx
    obtain ⟨idx, hpair⟩ : ∃ idx : Idx,
        y₁ ∈ subdifferential (innerₗ _) f x ∩ B₁Of idx.1 ∧
          y₂ ∈ subdifferential (innerₗ _) f x ∩ B₂Of idx.1 ∨
        y₂ ∈ subdifferential (innerₗ _) f x ∩ B₁Of idx.1 ∧
          y₁ ∈ subdifferential (innerₗ _) f x ∩ B₂Of idx.1 := by
      rcases lt_or_gt_of_ne hy_ne with hlt | hgt
      · obtain ⟨idx, h1, h2⟩ := h_good hy₁_A hy₂_A hlt
        exact ⟨idx, Or.inl ⟨⟨hy₁_s, h1⟩, ⟨hy₂_s, h2⟩⟩⟩
      · obtain ⟨idx, h1, h2⟩ := h_good hy₂_A hy₁_A hgt
        exact ⟨idx, Or.inr ⟨⟨hy₂_s, h1⟩, ⟨hy₁_s, h2⟩⟩⟩
    obtain ⟨k, rfl⟩ := hα_surj idx
    refine Set.mem_iUnion.mpr ⟨k, h_idx_cov (α k) ?_⟩
    rw [mem_pairSingSet_iff]
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨y₁, h1⟩, ⟨y₂, h2⟩⟩
    · exact ⟨⟨y₂, h1⟩, ⟨y₁, h2⟩⟩

/-- Description of the full singular sets `singSet (∂f)` on `interior {z | f z ≠ ⊤}` and
`singSet (\overline{∂} f)` as unions of coordinate singular sets. -/
theorem exists_ccSurfaceFamily_singSet {n : ℕ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → EReal}
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    (hne : (interior {z | f z ≠ ⊤}).Nonempty)
    {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hA : IsClosed A) (hsub : rangeGrad f ⊆ A) :
    (singSet (subdifferential (innerₗ _) f) ∩ interior {z | f z ≠ ⊤} =
        ⋃ j : Fin (n + 1),
          coordSingSet j A (subdifferential (innerₗ _) f) ∩ interior {z | f z ≠ ⊤}) ∧
      (singSet (clarkeConvexSubdiff f) ⊆
        ⋃ j : Fin (n + 1), coordSingSet j A (subdifferential (innerₗ _) f)) := by
  have hsing_eq : ∀ Ψ : EuclideanSpace ℝ (Fin (n + 1)) → Set (EuclideanSpace ℝ (Fin (n + 1))),
      singSet Ψ = ⋃ j : Fin (n + 1), coordSingSet j Set.univ Ψ := fun Ψ ↦ by
    ext x
    simp only [mem_singSet_iff, Set.mem_iUnion, mem_coordSingSet_iff, Set.inter_univ]
    constructor
    · rintro ⟨hx_dom, hnot⟩
      rw [Set.not_subsingleton_iff] at hnot
      obtain ⟨y₁, hy₁, y₂, hy₂, hne_y⟩ := hnot
      have hj : ∃ j : Fin (n + 1), y₁ j ≠ y₂ j := by
        by_contra! hall
        exact hne_y (PiLp.ext hall)
      obtain ⟨j, hj⟩ := hj
      exact ⟨j, hx_dom, y₁, hy₁, y₂, hy₂, hj⟩
    · rintro ⟨j, hx_dom, y₁, hy₁, y₂, hy₂, hj⟩
      exact ⟨hx_dom, fun hsub_y ↦ hj (congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z j)
        (hsub_y hy₁ hy₂))⟩
  constructor
  · rw [hsing_eq, Set.iUnion_inter]
    refine Set.iUnion_congr fun j ↦ ?_
    have hcoord := convex_coordSingSet_eq_and_subset hconv hlsc hbot hne j hA hsub
    exact hcoord.1.trans hcoord.2.1
  · rw [hsing_eq]
    refine Set.iUnion_mono fun j ↦ ?_
    exact (convex_coordSingSet_eq_and_subset hconv hlsc hbot hne j hA hsub).2.2

/-! ### Exposed points of the conjugate epigraph (`prop:1`) -/

/-- The graph of `f^*` restricted to `rangeGrad f` coincides with the set of exposed points of
the epigraph of `f^*`. -/
theorem image_rangeGrad_eq_exposedPoints_epigraph_fenchelConjugate {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    (hne : (interior {z | f z ≠ ⊤}).Nonempty) :
    (fun y : E ↦ (y, (fenchelConjugate (innerₗ E) f y).toReal)) '' rangeGrad f =
      Set.exposedPoints ℝ
        {p : E × ℝ | fenchelConjugate (innerₗ E) f p.1 ≤ (p.2 : EReal)} := by
  rcases hne with ⟨x_p, hx_p_int⟩
  have hne_int : (interior {z | f z ≠ ⊤}).Nonempty := ⟨x_p, hx_p_int⟩
  have hx_p : f x_p ≠ ⊤ := interior_subset hx_p_int
  have hconj_bot : ∀ y, fenchelConjugate (innerₗ E) f y ≠ ⊥ := fun y ↦
    fenchelConjugate_ne_bot (innerₗ E) hx_p y
  ext ⟨y₀, r₀⟩
  rw [exposed_point_def]
  constructor
  · rintro ⟨y₁, hy₁_rg, hp_eq⟩
    have hy_eq : y₁ = y₀ := (Prod.ext_iff.mp hp_eq).1
    have hr_eq : (fenchelConjugate (innerₗ E) f y₁).toReal = r₀ := (Prod.ext_iff.mp hp_eq).2
    subst hy_eq
    obtain ⟨x₀, hx₀_dom, hy_grad⟩ := mem_rangeGrad_iff.mp hy₁_rg
    obtain ⟨hx₀_int, hx₀_diff⟩ := mem_domGrad_iff.mp hx₀_dom
    have hx₀_ne : f x₀ ≠ ⊤ := interior_subset hx₀_int
    have hy₁_sub : y₁ ∈ subdifferential (innerₗ E) f x₀ := by
      rw [← hy_grad]
      exact gradient_toReal_mem_subdifferential hconv hbot hx₀_ne hx₀_diff
    have hy₁_top : fenchelConjugate (innerₗ E) f y₁ ≠ ⊤ :=
      fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hy₁_sub
    have hepi : (y₁, r₀) ∈
        {p : E × ℝ | fenchelConjugate (innerₗ E) f p.1 ≤ (p.2 : EReal)} := by
      change fenchelConjugate (innerₗ E) f y₁ ≤ (r₀ : EReal)
      rw [← hr_eq, EReal.coe_toReal hy₁_top (hconj_bot y₁)]
    refine ⟨hepi, ?_⟩
    let l : StrongDual ℝ (E × ℝ) :=
      (InnerProductSpace.toDual ℝ E x₀).comp (ContinuousLinearMap.fst ℝ E ℝ) -
        ContinuousLinearMap.snd ℝ E ℝ
    have hl_apply : ∀ p : E × ℝ, l p = ⟪x₀, p.1⟫_ℝ - p.2 := fun p ↦ by
      simp [l, InnerProductSpace.toDual_apply_apply]
    have hadd_y₁ :=
      toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hy₁_sub
    simp only [innerₗ_apply_apply] at hadd_y₁
    have hl_max : l (y₁, r₀) = (f x₀).toReal := by
      rw [hl_apply, ← hr_eq]
      linarith
    refine ⟨l, fun ⟨y, r⟩ hy_epi ↦ ?_⟩
    change fenchelConjugate (innerₗ E) f y ≤ (r : EReal) at hy_epi
    have hy_top : fenchelConjugate (innerₗ E) f y ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top r) hy_epi
    have hy_real_le : (fenchelConjugate (innerₗ E) f y).toReal ≤ r := by
      rwa [← EReal.coe_toReal hy_top (hconj_bot y), EReal.coe_le_coe_iff] at hy_epi
    have hfy := le_toReal_add_toReal_fenchelConjugate (innerₗ E) hx₀_ne hy_top
    simp only [innerₗ_apply_apply] at hfy
    rw [hl_apply, hl_max]
    refine ⟨by linarith, fun hge ↦ ?_⟩
    have hy_sub := mem_subdifferential_of_toReal_add_eq hx₀_ne (hbot x₀) hy_top (hconj_bot y)
      (by linarith)
    have hdom_nhds : ∀ᶠ z in 𝓝 x₀, f z ≠ ⊤ :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds hx₀_int) fun z hz ↦ interior_subset hz
    have hy_eq_y₁ : y = y₁ := by
      rw [← hy_grad]
      exact (gradient_toReal_eq_of_mem_subdifferential hy_sub hdom_nhds hx₀_diff).symm
    subst hy_eq_y₁
    exact Prod.ext rfl (by linarith)
  · rintro ⟨hy₀_epi, l, hl⟩
    change fenchelConjugate (innerₗ E) f y₀ ≤ (r₀ : EReal) at hy₀_epi
    have hy₀_top : fenchelConjugate (innerₗ E) f y₀ ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top r₀) hy₀_epi
    have hr₀_ge : (fenchelConjugate (innerₗ E) f y₀).toReal ≤ r₀ := by
      rwa [← EReal.coe_toReal hy₀_top (hconj_bot y₀), EReal.coe_le_coe_iff] at hy₀_epi
    set u : E := (InnerProductSpace.toDual ℝ E).symm (l.comp (ContinuousLinearMap.inl ℝ E ℝ))
    set q₀ : ℝ := -l (0, 1)
    have hl_split : ∀ p : E × ℝ, l p = ⟪u, p.1⟫_ℝ - q₀ * p.2 := fun ⟨y, r⟩ ↦ by
      have hp_eq : (y, r) = (y, (0 : ℝ)) + r • ((0 : E), (1 : ℝ)) := by ext <;> simp
      have hu : l (y, (0 : ℝ)) = ⟪u, y⟫_ℝ := by
        change l.comp (ContinuousLinearMap.inl ℝ E ℝ) y = _
        rw [InnerProductSpace.toDual_symm_apply]
      conv_lhs => rw [hp_eq, map_add, map_smul, smul_eq_mul, hu]
      dsimp only [q₀]
      ring
    have hq₀_pos : 0 < q₀ := by
      have h1_epi : (y₀, r₀ + 1) ∈
          {p : E × ℝ | fenchelConjugate (innerₗ E) f p.1 ≤ (p.2 : EReal)} := by
        change fenchelConjugate (innerₗ E) f y₀ ≤ ((r₀ + 1 : ℝ) : EReal)
        exact hy₀_epi.trans (EReal.coe_le_coe_iff.mpr (by linarith))
      have h1 := hl (y₀, r₀ + 1) h1_epi
      have hlt : l (y₀, r₀ + 1) < l (y₀, r₀) := by
        refine lt_of_le_of_ne h1.1 fun heq ↦ ?_
        have h2 := congrArg Prod.snd (h1.2 heq.symm.le)
        linarith
      rw [hl_split, hl_split] at hlt
      linarith
    have hr₀_eq : r₀ = (fenchelConjugate (innerₗ E) f y₀).toReal := by
      have hepi_exact : (y₀, (fenchelConjugate (innerₗ E) f y₀).toReal) ∈
          {p : E × ℝ | fenchelConjugate (innerₗ E) f p.1 ≤ (p.2 : EReal)} := by
        change fenchelConjugate (innerₗ E) f y₀ ≤
          ((fenchelConjugate (innerₗ E) f y₀).toReal : EReal)
        rw [EReal.coe_toReal hy₀_top (hconj_bot y₀)]
      have hge : l (y₀, r₀) ≤ l (y₀, (fenchelConjugate (innerₗ E) f y₀).toReal) := by
        rw [hl_split, hl_split]
        nlinarith
      exact (congrArg Prod.snd ((hl _ hepi_exact).2 hge)).symm
    set x₀ : E := q₀⁻¹ • u
    have hx₀_inner (z : E) : q₀ * ⟪x₀, z⟫_ℝ = ⟪u, z⟫_ℝ := by
      dsimp only [x₀]
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hq₀_pos.ne', one_mul]
    have hbiconj := fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hbot
    have hf_val : f x₀ = ((⟪x₀, y₀⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f y₀ := by
      have hle_x₀ : f x₀ ≤ ((⟪x₀, y₀⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f y₀ := by
        rw [← congrFun hbiconj x₀, fenchelConjugate_apply]
        refine iSup_le fun y ↦ ?_
        by_cases hy_top : fenchelConjugate (innerₗ E) f y = ⊤
        · simp [hy_top, EReal.sub_top]
        · have hy_epi : (y, (fenchelConjugate (innerₗ E) f y).toReal) ∈
              {p : E × ℝ | fenchelConjugate (innerₗ E) f p.1 ≤ (p.2 : EReal)} := by
            change fenchelConjugate (innerₗ E) f y ≤
              ((fenchelConjugate (innerₗ E) f y).toReal : EReal)
            rw [EReal.coe_toReal hy_top (hconj_bot y)]
          have hle_l := (hl _ hy_epi).1
          rw [hl_split, hl_split, hr₀_eq] at hle_l
          have hdiv : q₀ * (⟪x₀, y⟫_ℝ - (fenchelConjugate (innerₗ E) f y).toReal) ≤
              q₀ * (⟪x₀, y₀⟫_ℝ - (fenchelConjugate (innerₗ E) f y₀).toReal) := by
            have hy1 := hx₀_inner y
            have hy2 := hx₀_inner y₀
            dsimp only at hle_l
            linarith
          have hle_r := le_of_mul_le_mul_left hdiv hq₀_pos
          rw [innerₗ_apply_apply, real_inner_comm,
            ← EReal.coe_toReal hy_top (hconj_bot y),
            ← EReal.coe_toReal hy₀_top (hconj_bot y₀),
            ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
          exact hle_r
      have hge_x₀ : ((⟪x₀, y₀⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f y₀ ≤ f x₀ := by
        rw [← congrFun hbiconj x₀]
        have hsub := sub_le_fenchelConjugate (innerₗ E)
          (fenchelConjugate (innerₗ E) f) y₀ x₀
        simpa [innerₗ_apply_apply, real_inner_comm] using hsub
      exact le_antisymm hle_x₀ hge_x₀
    have hy₀_coe : ((fenchelConjugate (innerₗ E) f y₀).toReal : EReal) =
        fenchelConjugate (innerₗ E) f y₀ := EReal.coe_toReal hy₀_top (hconj_bot y₀)
    have hx₀_ne : f x₀ ≠ ⊤ := by
      rw [hf_val, ← hy₀_coe, ← EReal.coe_sub]
      exact EReal.coe_ne_top _
    have hx₀_coe : ((f x₀).toReal : EReal) = f x₀ := EReal.coe_toReal hx₀_ne (hbot x₀)
    have hf_real : (f x₀).toReal = ⟪x₀, y₀⟫_ℝ - (fenchelConjugate (innerₗ E) f y₀).toReal := by
      rw [← hx₀_coe, ← hy₀_coe, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hf_val
      exact hf_val
    have hy₀_sub : y₀ ∈ subdifferential (innerₗ E) f x₀ :=
      mem_subdifferential_of_toReal_add_eq hx₀_ne (hbot x₀) hy₀_top (hconj_bot y₀) (by linarith)
    have hsub_eq : subdifferential (innerₗ E) f x₀ = {y₀} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨hy₀_sub, fun y hy_sub ↦ ?_⟩
      have hy_top := fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hy_sub
      have h1 := toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hy_sub
      have h2 := toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hy₀_sub
      simp only [innerₗ_apply_apply] at h1 h2
      have hy_epi : (y, (fenchelConjugate (innerₗ E) f y).toReal) ∈
          {p : E × ℝ | fenchelConjugate (innerₗ E) f p.1 ≤ (p.2 : EReal)} := by
        change fenchelConjugate (innerₗ E) f y ≤
          ((fenchelConjugate (innerₗ E) f y).toReal : EReal)
        rw [EReal.coe_toReal hy_top (hconj_bot y)]
      have hge_l : l (y₀, r₀) ≤ l (y, (fenchelConjugate (innerₗ E) f y).toReal) := by
        rw [hl_split, hl_split, hr₀_eq, ← hx₀_inner y, ← hx₀_inner y₀]
        dsimp only
        rw [← mul_sub, ← mul_sub]
        have hdiff_eq : ⟪x₀, y₀⟫_ℝ - (fenchelConjugate (innerₗ E) f y₀).toReal =
            ⟪x₀, y⟫_ℝ - (fenchelConjugate (innerₗ E) f y).toReal := by linarith
        rw [hdiff_eq]
      exact congrArg Prod.fst ((hl _ hy_epi).2 hge_l)
    have hx₀_int := mem_interior_of_subdifferential_eq_singleton hconv hne_int hsub_eq
    have hgrad := hasGradientAt_of_subdifferential_eq_singleton hconv hbot hx₀_int hsub_eq
    have hx₀_dom : x₀ ∈ domGrad f := mem_domGrad_iff.mpr ⟨hx₀_int, hgrad.differentiableAt⟩
    exact ⟨y₀, mem_rangeGrad_iff.mpr ⟨x₀, hx₀_dom, hgrad.gradient⟩, Prod.ext rfl hr₀_eq.symm⟩

end

end Papers.arxiv_2212_09954
