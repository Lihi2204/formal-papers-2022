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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_09954.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Convex.DenseDifferentiability
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Analytic Support: Envelopes, Differentiability, and Saddle Functions

Reusable paper-support lemmas for Sections 2 and 3 of Kramkov and Sîrbu, *Singularities of
Fitzpatrick and convex functions* (`arXiv:2212.09954`).

## Main declarations

* `convexOn_continuous_of_hasLinearGrowth`, `dense_domGradReal_inter`,
  `interior_subset_closure_domGrad`, `continuousOn_toReal_of_convex`: regularity and density of
  gradients for convex functions.
* `hasGradientAt_of_subdifferential_eq_singleton`, `mem_interior_of_subdifferential_eq_singleton`:
  characterizing differentiability and interiority via singleton subdifferentials.
* `envelopeFun_convex_epigraph`, `envelopeFun_lsc`, `envelopeFun_le`,
  `envelopeFun_compact_bounds`, `subdifferential_envelopeFun_inter`,
  `subdifferential_envelopeFun_eq_convexHull`: compact envelope duality.
* `saddleFun`, `saddleFun_convex_linearGrowth`, `saddleFun_concave`,
  `saddleFun_subdiff_iff`, `exists_mem_Icc_concave_mvt`: saddle-function duality and 1D concave
  mean-value subgradient existence.

## Source correspondence

Supports `lem:1`, `lem:2`, `th:1`, `lem:4`, `lem:5`, and `prop:1` in `main.tex`
(`arXiv:2212.09954`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2212_09954

open Filter MeasureTheory Metric Set TauCeti Topology
open scoped InnerProductSpace

public section

/-! ### Continuity, density of gradients, and singleton subdifferentials -/

section DifferentiabilityHelpers

/-- A convex function on a normed space with linear growth is continuous. -/
theorem convexOn_continuous_of_hasLinearGrowth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) (hlin : HasLinearGrowth g) :
    Continuous g := by
  obtain ⟨K, _, hK⟩ := hasLinearGrowth_iff.mp hlin
  refine ConvexOn.continuous_of_exists_bddAbove hg (x₀ := 0) (r := 1) (M := 2 * K) zero_lt_one
    fun y hy ↦ ?_
  have hy1 : ‖y‖ ≤ 1 := by
    rw [mem_ball_zero_iff] at hy
    exact hy.le
  have h1 := (le_abs_self (g y)).trans (hK y)
  nlinarith

/-- The intersection of differentiability sets of two convex linear-growth functions on `ℝ^n` is
dense. -/
theorem dense_domGradReal_inter {n : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : ConvexOn ℝ Set.univ g₁) (hlin₁ : HasLinearGrowth g₁)
    (hg₂ : ConvexOn ℝ Set.univ g₂) (hlin₂ : HasLinearGrowth g₂) :
    Dense (domGradReal g₁ ∩ domGradReal g₂) := by
  have hc₁ : Continuous g₁ := convexOn_continuous_of_hasLinearGrowth hg₁ hlin₁
  have hc₂ : Continuous g₂ := convexOn_continuous_of_hasLinearGrowth hg₂ hlin₂
  let f₁ : EuclideanSpace ℝ (Fin n) → EReal := fun u ↦ (g₁ u : EReal)
  let f₂ : EuclideanSpace ℝ (Fin n) → EReal := fun u ↦ (g₂ u : EReal)
  have hf₁ : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f₁ p.1 ≤ (p.2 : EReal)} :=
    convexOn_iff_convex_epigraph_ite.mp (by simpa [f₁] using hg₁)
  have hf₂ : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f₂ p.1 ≤ (p.2 : EReal)} :=
    convexOn_iff_convex_epigraph_ite.mp (by simpa [f₂] using hg₂)
  have hae₁ := ae_eventually_ne_top_and_differentiableAt_toReal (μ := Measure.addHaar) hf₁
    (fun _ ↦ EReal.coe_ne_bot _)
  have hae₂ := ae_eventually_ne_top_and_differentiableAt_toReal (μ := Measure.addHaar) hf₂
    (fun _ ↦ EReal.coe_ne_bot _)
  have hae : ∀ᵐ u ∂(Measure.addHaar : Measure (EuclideanSpace ℝ (Fin n))),
      DifferentiableAt ℝ g₁ u ∧ DifferentiableAt ℝ g₂ u := by
    filter_upwards [hae₁, hae₂] with u hu₁ hu₂
    refine ⟨?_, ?_⟩
    · have h := (hu₁ (EReal.coe_ne_top _)).2
      simpa [f₁] using h
    · have h := (hu₂ (EReal.coe_ne_top _)).2
      simpa [f₂] using h
  refine Metric.dense_iff.mpr fun u r hr ↦ ?_
  have hpos : (Measure.addHaar : Measure (EuclideanSpace ℝ (Fin n))) (Metric.ball u r) ≠ 0 :=
    (measure_ball_pos Measure.addHaar u hr).ne'
  obtain ⟨v, hv_ball, hv_diff⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae hae)
  exact ⟨v, hv_ball, mem_domGradReal_iff.mpr hv_diff.1, mem_domGradReal_iff.mpr hv_diff.2⟩

/-- For a convex `EReal` function never equal to `⊥`, `domGrad f` is dense in
`interior {x | f x ≠ ⊤}`. -/
theorem interior_subset_closure_domGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) (hbot : ∀ x, f x ≠ ⊥) :
    interior {x | f x ≠ ⊤} ⊆ closure (domGrad f) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  set r : ℝ := min ε δ
  have hr : 0 < r := lt_min hε hδ
  have hsub : Metric.ball x r ⊆ interior {z | f z ≠ ⊤} :=
    (Metric.ball_subset_ball (min_le_right ε δ)).trans
      (interior_maximal hball Metric.isOpen_ball)
  have hae := ae_eventually_ne_top_and_differentiableAt_toReal (μ := Measure.addHaar) hconv hbot
  have hpos : (Measure.addHaar : Measure E) (Metric.ball x r) ≠ 0 :=
    (measure_ball_pos Measure.addHaar x hr).ne'
  obtain ⟨y, hy_ball, hy_diff⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae hae)
  have hy_int : y ∈ interior {z | f z ≠ ⊤} := hsub hy_ball
  have hy_ne : f y ≠ ⊤ := interior_subset hy_int
  refine ⟨y, mem_domGrad_iff.mpr ⟨hy_int, (hy_diff hy_ne).2⟩, ?_⟩
  rw [dist_comm]
  exact (Metric.mem_ball.mp hy_ball).trans_le (min_le_left ε δ)

/-- For a convex `f : E → EReal` never taking `⊥`, `fun x ↦ (f x).toReal` is continuous on
`interior {x | f x ≠ ⊤}`. -/
theorem continuousOn_toReal_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hbot : ∀ x, f x ≠ ⊥) :
    ContinuousOn (fun x ↦ (f x).toReal) (interior {x | f x ≠ ⊤}) :=
  (convexOn_toReal hconv hbot).continuousOn_interior

/-- At an interior point of the effective domain of a finite-dimensional convex `EReal` function,
if `∂f(x) = {y}`, then `(fun z ↦ (f z).toReal)` has gradient `y` at `x`. -/
theorem hasGradientAt_of_subdifferential_eq_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) (hbot : ∀ z, f z ≠ ⊥)
    {x y : E} (hx : x ∈ interior {z | f z ≠ ⊤})
    (hsub : subdifferential (innerₗ E) f x = {y}) :
    HasGradientAt (fun z ↦ (f z).toReal) y x := by
  classical
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
  have hx_ne : f x ≠ ⊤ := interior_subset hx
  have hy_sub : y ∈ subdifferential (innerₗ E) f x := by rw [hsub]; rfl
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hK_sub : Metric.closedBall x (r / 2) ⊆ interior {z | f z ≠ ⊤} :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans
      (interior_maximal hr_ball Metric.isOpen_ball)
  have hK_comp : IsCompact (Metric.closedBall x (r / 2)) := isCompact_closedBall x (r / 2)
  have h_sub_comp :
      IsCompact {p : E × E | p.1 ∈ Metric.closedBall x (r / 2) ∧
        p.2 ∈ subdifferential (innerₗ E) f p.1} :=
    isCompact_setOf_mem_subdifferential hconv hbot hK_comp hK_sub
  have h_tend : Tendsto (fun u : E ↦
      ‖u - x‖⁻¹ * ‖(f u).toReal - (f x).toReal - (InnerProductSpace.toDual ℝ E y) (u - x)‖)
      (𝓝 x) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_contra h_not
    have hseq : ∀ k : ℕ, ∃ u : E,
        dist u x < min (r / 2) (1 / ((k : ℝ) + 1)) ∧
        ε ≤ ‖u - x‖⁻¹ *
          ‖(f u).toReal - (f x).toReal - (InnerProductSpace.toDual ℝ E y) (u - x)‖ := by
      intro k
      have hk : 0 < min (r / 2) (1 / ((k : ℝ) + 1)) := lt_min (half_pos hr_pos) (by positivity)
      have h_all : ¬ ∀ᶠ u in 𝓝 x,
          dist (‖u - x‖⁻¹ *
            ‖(f u).toReal - (f x).toReal - (InnerProductSpace.toDual ℝ E y) (u - x)‖) 0 < ε :=
        fun h ↦ h_not h
      rw [Metric.eventually_nhds_iff] at h_all
      push Not at h_all
      obtain ⟨u, hu_dist, hu_ge⟩ := h_all (min (r / 2) (1 / ((k : ℝ) + 1))) hk
      refine ⟨u, hu_dist, ?_⟩
      simpa [Real.dist_eq, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
        (norm_nonneg _))] using hu_ge
    choose u hu_dist hu_ge using hseq
    have hu_mem : ∀ k, u k ∈ Metric.closedBall x (r / 2) := fun k ↦
      Metric.mem_closedBall.mpr ((hu_dist k).trans_le (min_le_left _ _)).le
    have hu_int : ∀ k, u k ∈ interior {z | f z ≠ ⊤} := fun k ↦ hK_sub (hu_mem k)
    have hzk : ∀ k, ∃ z : E, z ∈ subdifferential (innerₗ E) f (u k) := fun k ↦
      nonempty_subdifferential_of_mem_interior hconv hbot (hu_int k)
    choose z hz_sub using hzk
    have hp_mem : ∀ k, (u k, z k) ∈ {p : E × E | p.1 ∈ Metric.closedBall x (r / 2) ∧
        p.2 ∈ subdifferential (innerₗ E) f p.1} := fun k ↦ ⟨hu_mem k, hz_sub k⟩
    obtain ⟨⟨x₀, z₀⟩, hx₀z₀, φ, hφ_mono, hφ_tend⟩ := h_sub_comp.tendsto_subseq hp_mem
    have hu_lim : Tendsto u atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun k hk ↦ (hu_dist k).trans_le ?_⟩
      exact (min_le_right _ _).trans ((one_div_le_one_div_of_le (by positivity)
        (by gcongr)).trans hN.le)
    have hx₀_eq : x₀ = x :=
      tendsto_nhds_unique ((continuous_fst.tendsto _).comp hφ_tend)
        (hu_lim.comp hφ_mono.tendsto_atTop)
    have hz₀_sub : z₀ ∈ subdifferential (innerₗ E) f x := hx₀_eq ▸ hx₀z₀.2
    have hz₀_eq : z₀ = y := by
      rw [hsub, mem_singleton_iff] at hz₀_sub
      exact hz₀_sub
    have hz_tend : Tendsto (fun k ↦ z (φ k)) atTop (𝓝 y) := by
      rw [← hz₀_eq]
      exact (continuous_snd.tendsto _).comp hφ_tend
    obtain ⟨k, hk_norm⟩ := Metric.tendsto_atTop.mp hz_tend ε hε
    have hk_norm' : dist (z (φ k)) y < ε := hk_norm k le_rfl
    have hle_diff : ‖(f (u (φ k))).toReal - (f x).toReal -
        (InnerProductSpace.toDual ℝ E y) (u (φ k) - x)‖ ≤
        ‖z (φ k) - y‖ * ‖u (φ k) - x‖ := by
      have hlow := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hy_sub
        (interior_subset (hu_int (φ k)))
      have hupp := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) (hz_sub (φ k)) hx_ne
      simp only [innerₗ_apply_apply] at hlow hupp
      have hlow' : ⟪u (φ k) - x, y⟫_ℝ ≤ (f (u (φ k))).toReal - (f x).toReal := by linarith
      have hupp' : (f (u (φ k))).toReal - (f x).toReal ≤ ⟪u (φ k) - x, z (φ k)⟫_ℝ := by
        have hneg : x - u (φ k) = -(u (φ k) - x) := by abel
        rw [hneg, inner_neg_left] at hupp
        linarith
      have hdual : (InnerProductSpace.toDual ℝ E y) (u (φ k) - x) = ⟪u (φ k) - x, y⟫_ℝ := by
        rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      rw [hdual]
      have h0 : 0 ≤ (f (u (φ k))).toReal - (f x).toReal - ⟪u (φ k) - x, y⟫_ℝ := by linarith
      have h1 : (f (u (φ k))).toReal - (f x).toReal - ⟪u (φ k) - x, y⟫_ℝ ≤
          ⟪u (φ k) - x, z (φ k) - y⟫_ℝ := by
        rw [inner_sub_right]
        linarith
      rw [Real.norm_of_nonneg h0]
      refine h1.trans ?_
      rw [real_inner_comm]
      exact real_inner_le_norm (z (φ k) - y) (u (φ k) - x)
    have hge := hu_ge (φ k)
    by_cases hux : u (φ k) = x
    · simp only [hux, sub_self, norm_zero, inv_zero, zero_mul] at hge
      linarith
    · have hpos_norm : 0 < ‖u (φ k) - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hux)
      have hmul : ε * ‖u (φ k) - x‖ ≤
          ‖(f (u (φ k))).toReal - (f x).toReal - (InnerProductSpace.toDual ℝ E y) (u (φ k) - x)‖ :=
        by rw [mul_comm]; exact (le_inv_mul_iff₀ hpos_norm).mp hge
      have hdist_lt : ‖z (φ k) - y‖ < ε := by simpa [dist_eq_norm] using hk_norm'
      have hlt : ‖z (φ k) - y‖ * ‖u (φ k) - x‖ < ε * ‖u (φ k) - x‖ :=
        mul_lt_mul_of_pos_right hdist_lt hpos_norm
      linarith
  simpa using h_tend

/-- Characterization of differentiability at an interior point in terms of singleton
subdifferential. -/
theorem subdifferential_eq_singleton_iff_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) (hbot : ∀ z, f z ≠ ⊥)
    {x : E} (hx : x ∈ interior {z | f z ≠ ⊤}) :
    DifferentiableAt ℝ (fun z ↦ (f z).toReal) x ↔
      ∃ y : E, subdifferential (innerₗ E) f x = {y} := by
  constructor
  · intro hd
    refine ⟨gradient (fun z ↦ (f z).toReal) x, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact gradient_toReal_mem_subdifferential hconv hbot (interior_subset hx) hd
    · intro y hy
      exact (gradient_toReal_eq_of_mem_subdifferential hy
        (mem_interior_iff_mem_nhds.mp hx) hd).symm
  · rintro ⟨y, hy⟩
    exact (hasGradientAt_of_subdifferential_eq_singleton hconv hbot hx hy).differentiableAt

/-- If `interior {z | f z ≠ ⊤}` is nonempty and `∂f(x) = {y}`, then `x` must lie in the interior
of the effective domain. -/
theorem mem_interior_of_subdifferential_eq_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hne : (interior {z | f z ≠ ⊤}).Nonempty) {x y : E}
    (hsub : subdifferential (innerₗ E) f x = {y}) :
    x ∈ interior {z | f z ≠ ⊤} := by
  by_contra hx_not
  have hD_conv : Convex ℝ {z | f z ≠ ⊤} := convex_setOf_ne_top hconv
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_open_point hD_conv.interior isOpen_interior hx_not
  have hcl : closure (interior {z | f z ≠ ⊤}) = closure {z | f z ≠ ⊤} :=
    hD_conv.closure_interior_eq_closure_of_nonempty_interior hne
  have hℓ_le : ∀ z, f z ≠ ⊤ → ℓ z ≤ ℓ x := by
    intro z hz
    have hz_cl : z ∈ closure (interior {w | f w ≠ ⊤}) := hcl ▸ subset_closure hz
    have hne_z : (𝓝[interior {w | f w ≠ ⊤}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    exact le_of_tendsto ((ℓ.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun w hw ↦ (hℓ w hw).le)
  have hy_sub : y ∈ subdifferential (innerₗ E) f x := by rw [hsub]; rfl
  let u : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have hmem : y + u ∈ subdifferential (innerₗ E) f x := by
    rw [mem_subdifferential_iff]
    refine ⟨ne_bot_of_mem_subdifferential (innerₗ E) hy_sub,
      ne_top_of_mem_subdifferential (innerₗ E) hy_sub, fun z ↦ ?_⟩
    by_cases hz : f z = ⊤
    · simp [hz]
    · have hinner : innerₗ E (z - x) u ≤ 0 := by
        rw [innerₗ_apply_apply, real_inner_comm,
          InnerProductSpace.toDual_symm_apply, map_sub]
        linarith [hℓ_le z hz]
      have hsum : innerₗ E (z - x) (y + u) ≤ innerₗ E (z - x) y := by
        rw [map_add]
        linarith
      exact (add_le_add (le_refl (f x)) (EReal.coe_le_coe_iff.mpr hsum)).trans
        (add_le_of_mem_subdifferential (innerₗ E) hy_sub z)
  have hu : y + u = y := by
    have h := hmem
    rw [hsub, mem_singleton_iff] at h
    exact h
  have hu0 : u = 0 := by simpa using sub_eq_zero.mpr hu
  have hℓ0 : ℓ = 0 := by
    have h := congr_arg (InnerProductSpace.toDual ℝ E) hu0
    simpa [u] using h
  obtain ⟨w₀, hw₀⟩ := hne
  have hlt := hℓ w₀ hw₀
  simp [hℓ0] at hlt

end DifferentiabilityHelpers

/-! ### Compact envelope duality (`lem:2`) -/

section EnvelopeHelpers

/-- The compact/closed envelope function has a convex epigraph. -/
theorem envelopeFun_convex_epigraph {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (A : Set E) :
    Convex ℝ {p : E × ℝ | envelopeFun f A p.1 ≤ (p.2 : EReal)} := by
  classical
  simp only [envelopeFun_def]
  exact convex_epigraph_fenchelConjugate (innerₗ E) _

/-- The compact/closed envelope function is lower semicontinuous. -/
theorem envelopeFun_lsc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (A : Set E) :
    LowerSemicontinuous (envelopeFun f A) := by
  classical
  have hfun : envelopeFun f A = fun x ↦ TauCeti.fenchelConjugate (innerₗ E)
      (fun y ↦ @ite EReal (y ∈ A) (Classical.propDecidable _)
        (TauCeti.fenchelConjugate (innerₗ E) f y) ⊤) x := funext (envelopeFun_def f A)
  rw [hfun]
  exact lowerSemicontinuous_fenchelConjugate_innerₗ _

/-- `envelopeFun f A` is always bounded above by `f` when `f` is closed convex. -/
theorem envelopeFun_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → EReal} (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) (A : Set E) (x : E) :
    envelopeFun f A x ≤ f x := by
  rw [envelopeFun_apply]
  refine iSup₂_le fun y _ ↦ ?_
  have hbiconj := fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hbot
  have hle : ((⟪x, y⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f y ≤
      fenchelConjugate (innerₗ E).flip (fenchelConjugate (innerₗ E) f) x := by
    have hsub := sub_le_fenchelConjugate (innerₗ E).flip (fenchelConjugate (innerₗ E) f) y x
    simpa [innerₗ_apply_apply, real_inner_comm] using hsub
  have hflip : (innerₗ E).flip = innerₗ E := by
    ext a b
    simp [innerₗ_apply_apply]
  rw [hflip, hbiconj] at hle
  exact hle

/-- If `C` is compact and intersects `dom f^*` (with `f` proper), then `envelopeFun f C` is
everywhere finite and has linear growth. -/
theorem envelopeFun_compact_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} (hproper : ∃ x, f x ≠ ⊤) {C : Set E} (hC_comp : IsCompact C)
    (hC_ne : (C ∩ {y | fenchelConjugate (innerₗ E) f y ≠ ⊤}).Nonempty) :
    (∀ x, envelopeFun f C x ≠ ⊥ ∧ envelopeFun f C x ≠ ⊤) ∧
      HasLinearGrowth (fun x ↦ (envelopeFun f C x).toReal) := by
  obtain ⟨y₀, hy₀_C, hy₀_top⟩ := hC_ne
  obtain ⟨x_p, hx_p⟩ := hproper
  have hf_bot : ∀ y, fenchelConjugate (innerₗ E) f y ≠ ⊥ := fun y ↦
    fenchelConjugate_ne_bot (innerₗ E) hx_p y
  have hlsc : LowerSemicontinuous (fenchelConjugate (innerₗ E) f) :=
    lowerSemicontinuous_fenchelConjugate_innerₗ f
  obtain ⟨y_min, hy_min_C, hy_min⟩ :=
    LowerSemicontinuousOn.exists_isMinOn ⟨y₀, hy₀_C⟩ hC_comp (hlsc.lowerSemicontinuousOn C)
  have hy_min_bot : fenchelConjugate (innerₗ E) f y_min ≠ ⊥ := hf_bot y_min
  have hy_min_top : fenchelConjugate (innerₗ E) f y_min ≠ ⊤ :=
    ne_top_of_le_ne_top hy₀_top (hy_min hy₀_C)
  set m : ℝ := (fenchelConjugate (innerₗ E) f y_min).toReal
  have hm_coe : (m : EReal) = fenchelConjugate (innerₗ E) f y_min :=
    EReal.coe_toReal hy_min_top hy_min_bot
  obtain ⟨R, hR_pos, hR⟩ := hC_comp.isBounded.exists_pos_norm_le
  have hy₀_bot : fenchelConjugate (innerₗ E) f y₀ ≠ ⊥ := hf_bot y₀
  set m₀ : ℝ := (fenchelConjugate (innerₗ E) f y₀).toReal
  have hm₀_coe : (m₀ : EReal) = fenchelConjugate (innerₗ E) f y₀ :=
    EReal.coe_toReal hy₀_top hy₀_bot
  have hlow : ∀ x : E, ((-‖y₀‖ * ‖x‖ - m₀ : ℝ) : EReal) ≤ envelopeFun f C x := by
    intro x
    rw [envelopeFun_apply]
    refine le_trans ?_ (le_iSup₂ (f := fun y _ ↦
      ((⟪x, y⟫_ℝ : EReal) - fenchelConjugate (innerₗ E) f y)) y₀ hy₀_C)
    rw [← hm₀_coe, ← EReal.coe_sub]
    refine EReal.coe_le_coe_iff.mpr ?_
    have hcs : -(‖y₀‖ * ‖x‖) ≤ ⟪x, y₀⟫_ℝ := by
      have h := abs_real_inner_le_norm x y₀
      linarith [neg_le_of_abs_le h, mul_comm ‖x‖ ‖y₀‖]
    linarith
  have hupp : ∀ x : E, envelopeFun f C x ≤ ((R * ‖x‖ - m : ℝ) : EReal) := by
    intro x
    rw [envelopeFun_apply]
    refine iSup₂_le fun y hy ↦ ?_
    have hmin_y : (m : EReal) ≤ fenchelConjugate (innerₗ E) f y := hm_coe ▸ hy_min hy
    have h1 : ((⟪x, y⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f y ≤
        ((⟪x, y⟫_ℝ : ℝ) : EReal) - (m : EReal) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact add_le_add (le_refl _) (EReal.neg_le_neg_iff.mpr hmin_y)
    refine h1.trans ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hcs : ⟪x, y⟫_ℝ ≤ R * ‖x‖ := by
      have h1 := (le_abs_self ⟪x, y⟫_ℝ).trans (abs_real_inner_le_norm x y)
      have h2 : ‖x‖ * ‖y‖ ≤ ‖x‖ * R := mul_le_mul_of_nonneg_left (hR y hy) (norm_nonneg x)
      linarith [mul_comm ‖x‖ R]
    linarith
  have hfin : ∀ x, envelopeFun f C x ≠ ⊥ ∧ envelopeFun f C x ≠ ⊤ := fun x ↦
    ⟨ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (hlow x)),
      ne_top_of_lt (lt_of_le_of_lt (hupp x) (EReal.coe_lt_top _))⟩
  refine ⟨hfin, ?_⟩
  rw [hasLinearGrowth_iff]
  refine ⟨max R (max ‖y₀‖ (max |m| (max |m₀| 1))), by positivity, fun x ↦ ?_⟩
  set K : ℝ := max R (max ‖y₀‖ (max |m| (max |m₀| 1)))
  have hK_R : R ≤ K := le_max_left _ _
  have hK_y₀ : ‖y₀‖ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK_m : |m| ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK_m₀ : |m₀| ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hlow_r : -‖y₀‖ * ‖x‖ - m₀ ≤ (envelopeFun f C x).toReal :=
    (EReal.coe_le_coe_iff).mp (by rw [EReal.coe_toReal (hfin x).2 (hfin x).1]; exact hlow x)
  have hupp_r : (envelopeFun f C x).toReal ≤ R * ‖x‖ - m :=
    (EReal.coe_le_coe_iff).mp (by rw [EReal.coe_toReal (hfin x).2 (hfin x).1]; exact hupp x)
  rw [abs_le]
  have hn : 0 ≤ ‖x‖ := norm_nonneg x
  constructor
  · nlinarith [le_abs_self m₀, mul_le_mul_of_nonneg_right hK_y₀ hn]
  · nlinarith [neg_abs_le m, mul_le_mul_of_nonneg_right hK_R hn]

private lemma lsc_sub_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → EReal) (hg : LowerSemicontinuous g) (x : E) :
    LowerSemicontinuous (fun y ↦ g y - ((⟪x, y⟫_ℝ : ℝ) : EReal)) := by
  have hcont_r : Continuous (fun y : E ↦ -⟪x, y⟫_ℝ) :=
    (continuous_inner.comp (continuous_const.prodMk continuous_id)).neg
  have hadd : LowerSemicontinuous (fun y ↦ g y + ((-⟪x, y⟫_ℝ : ℝ) : EReal)) := by
    refine hg.add' (EReal.continuous_coe_iff.mpr hcont_r).lowerSemicontinuous fun y ↦ ?_
    exact EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  simpa [sub_eq_add_neg, EReal.coe_neg] using hadd

/-- Under compact `C` meeting `dom f^*`, `Arg_C(x)` is nonempty, compact, and attains
`envelopeFun f C x`. -/
theorem argMaxEnvelope_nonempty_and_isCompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} (hproper : ∃ x, f x ≠ ⊤) {C : Set E}
    (hC_comp : IsCompact C) (hC_ne : (C ∩ {y | fenchelConjugate (innerₗ E) f y ≠ ⊤}).Nonempty)
    (x : E) :
    (argMaxEnvelope f C x).Nonempty ∧ IsCompact (argMaxEnvelope f C x) ∧
      ∀ y ∈ argMaxEnvelope f C x,
        envelopeFun f C x = ((⟪x, y⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f y := by
  obtain ⟨y₀, hy₀_C, hy₀_top⟩ := hC_ne
  obtain ⟨x_p, hx_p⟩ := hproper
  have hf_bot : ∀ y, fenchelConjugate (innerₗ E) f y ≠ ⊥ := fun y ↦
    fenchelConjugate_ne_bot (innerₗ E) hx_p y
  have hlsc :
      LowerSemicontinuous (fun y ↦ fenchelConjugate (innerₗ E) f y - ((⟪x, y⟫_ℝ : ℝ) : EReal)) :=
    lsc_sub_inner (fenchelConjugate (innerₗ E) f) (lowerSemicontinuous_fenchelConjugate_innerₗ f) x
  obtain ⟨y_min, hy_min_C, hy_min⟩ :=
    LowerSemicontinuousOn.exists_isMinOn ⟨y₀, hy₀_C⟩ hC_comp (hlsc.lowerSemicontinuousOn C)
  have hy_min_top : fenchelConjugate (innerₗ E) f y_min ≠ ⊤ := by
    have hle : fenchelConjugate (innerₗ E) f y_min - ((⟪x, y_min⟫_ℝ : ℝ) : EReal) ≤
        fenchelConjugate (innerₗ E) f y₀ - ((⟪x, y₀⟫_ℝ : ℝ) : EReal) := hy_min hy₀_C
    have hrhs_top : fenchelConjugate (innerₗ E) f y₀ - ((⟪x, y₀⟫_ℝ : ℝ) : EReal) ≠ ⊤ := by
      rw [sub_eq_add_neg, ← EReal.coe_neg]
      exact EReal.add_ne_top hy₀_top (EReal.coe_ne_top _)
    intro htop
    have hlhs : fenchelConjugate (innerₗ E) f y_min - ((⟪x, y_min⟫_ℝ : ℝ) : EReal) = ⊤ := by
      simp [htop, sub_eq_add_neg]
    exact hrhs_top (top_le_iff.mp (hlhs ▸ hle))
  have hy_min_mem : y_min ∈ argMaxEnvelope f C x := by
    rw [mem_argMaxEnvelope_iff]
    refine ⟨hy_min_C, hy_min_top, fun z hz ↦ ?_⟩
    have hle : fenchelConjugate (innerₗ E) f y_min - ((⟪x, y_min⟫_ℝ : ℝ) : EReal) ≤
        fenchelConjugate (innerₗ E) f z - ((⟪x, z⟫_ℝ : ℝ) : EReal) := hy_min hz
    by_cases hz_top : fenchelConjugate (innerₗ E) f z = ⊤
    · simp [hz_top]
    · have hz_bot := hf_bot z
      have hy_bot := hf_bot y_min
      rw [← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_toReal hy_min_top hy_bot] at hle ⊢
      simp only [← EReal.coe_sub, EReal.coe_le_coe_iff] at hle ⊢
      linarith
  have hval : ∀ y ∈ argMaxEnvelope f C x,
      envelopeFun f C x = ((⟪x, y⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f y := by
    intro y hy
    rw [mem_argMaxEnvelope_iff] at hy
    rw [envelopeFun_apply]
    exact le_antisymm (iSup₂_le fun z hz ↦ hy.2.2 z hz)
      (le_iSup₂ (f := fun z _ ↦ ((⟪x, z⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f z)
        y hy.1)
  have hfin := (envelopeFun_compact_bounds ⟨x_p, hx_p⟩ hC_comp ⟨y₀, hy₀_C, hy₀_top⟩).1 x
  set val : ℝ := (envelopeFun f C x).toReal
  have hval_coe : (val : EReal) = envelopeFun f C x := EReal.coe_toReal hfin.2 hfin.1
  have hclosed_set : IsClosed {y : E |
      fenchelConjugate (innerₗ E) f y - ((⟪x, y⟫_ℝ : ℝ) : EReal) ≤ (-val : EReal)} :=
    hlsc.isClosed_preimage (-val : EReal)
  have heq : argMaxEnvelope f C x =
      C ∩ {y : E |
        fenchelConjugate (innerₗ E) f y - ((⟪x, y⟫_ℝ : ℝ) : EReal) ≤ (-val : EReal)} := by
    ext y
    simp only [mem_argMaxEnvelope_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hyC, hytop, hmax⟩
      refine ⟨hyC, ?_⟩
      have hvy := hval y (mem_argMaxEnvelope_iff.mpr ⟨hyC, hytop, hmax⟩)
      rw [← hval_coe] at hvy
      rw [← EReal.coe_toReal hytop (hf_bot y)] at hvy ⊢
      rw [← EReal.coe_sub, EReal.coe_eq_coe_iff] at hvy
      rw [← EReal.coe_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff]
      linarith
    · rintro ⟨hyC, hle⟩
      have hy_top : fenchelConjugate (innerₗ E) f y ≠ ⊤ := by
        intro htop
        simp [htop, sub_eq_add_neg] at hle
      refine ⟨hyC, hy_top, fun z hz ↦ ?_⟩
      have hle_env :
          ((⟪x, z⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f z ≤ (val : EReal) := by
        rw [hval_coe, envelopeFun_apply]
        exact le_iSup₂ (f := fun w _ ↦ ((⟪x, w⟫_ℝ : ℝ) : EReal) -
          fenchelConjugate (innerₗ E) f w) z hz
      refine hle_env.trans ?_
      rw [← EReal.coe_toReal hy_top (hf_bot y)] at hle ⊢
      rw [← EReal.coe_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  have hcomp : IsCompact (argMaxEnvelope f C x) := by
    rw [heq]
    exact hC_comp.inter_right hclosed_set
  exact ⟨⟨y_min, hy_min_mem⟩, hcomp, hval⟩

/-- `∂f_C(x) = conv(Arg_C(x))` for compact `C` intersecting `dom f^*`. -/
theorem subdifferential_envelopeFun_eq_convexHull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal} (hproper : ∃ x, f x ≠ ⊤)
    {C : Set E} (hC_comp : IsCompact C)
    (hC_ne : (C ∩ {y | fenchelConjugate (innerₗ E) f y ≠ ⊤}).Nonempty) (x : E) :
    subdifferential (innerₗ E) (envelopeFun f C) x = convexHull ℝ (argMaxEnvelope f C x) := by
  have hfin := (envelopeFun_compact_bounds hproper hC_comp hC_ne).1 x
  have ⟨x_p, hx_p⟩ := hproper
  have hf_bot : ∀ y, fenchelConjugate (innerₗ E) f y ≠ ⊥ := fun y ↦
    fenchelConjugate_ne_bot (innerₗ E) hx_p y
  obtain ⟨_, harg_comp, hval⟩ := argMaxEnvelope_nonempty_and_isCompact hproper hC_comp hC_ne x
  refine subset_antisymm ?_ ?_
  · intro y₀ hy₀
    by_contra hy₀_not
    set K : Set E := convexHull ℝ (argMaxEnvelope f C x)
    have hK_closed : IsClosed K := harg_comp.convexHull.isClosed
    have hK_conv : Convex ℝ K := convex_convexHull ℝ _
    obtain ⟨ℓ, c, hℓ_K, hℓ_y₀⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hy₀_not
    set v : E := (InnerProductSpace.toDual ℝ E).symm ℓ
    have hv_K : ∀ y ∈ argMaxEnvelope f C x, ⟪y, v⟫_ℝ < c := fun y hy ↦ by
      have h := hℓ_K y (subset_convexHull ℝ _ hy)
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      exact h
    have hv_y₀ : c < ⟪y₀, v⟫_ℝ := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      exact hℓ_y₀
    have hseq : ∀ k : ℕ, ∃ y ∈ C, ⟪y₀, v⟫_ℝ ≤ ⟪y, v⟫_ℝ ∧
        ∀ z ∈ C, ((⟪x + (1 / ((k : ℝ) + 1)) • v, z⟫_ℝ : ℝ) : EReal) -
          fenchelConjugate (innerₗ E) f z ≤
          ((⟪x + (1 / ((k : ℝ) + 1)) • v, y⟫_ℝ : ℝ) : EReal) -
          fenchelConjugate (innerₗ E) f y := fun k ↦ by
      set t : ℝ := 1 / ((k : ℝ) + 1)
      have ht_pos : 0 < t := by positivity
      obtain ⟨⟨yk, hyk_mem⟩, _, hval_k⟩ :=
        argMaxEnvelope_nonempty_and_isCompact hproper hC_comp hC_ne (x + t • v)
      have hyk := mem_argMaxEnvelope_iff.mp hyk_mem
      have hfin_k := (envelopeFun_compact_bounds hproper hC_comp hC_ne).1 (x + t • v)
      have hsub_le := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hy₀ hfin_k.2
      have hadd_x : (x + t • v) - x = t • v := by abel
      rw [hadd_x, innerₗ_apply_apply, real_inner_smul_left] at hsub_le
      have hlow_x : ((⟪x, yk⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f yk ≤
          envelopeFun f C x := by
        rw [envelopeFun_apply]
        exact le_iSup₂ (f := fun z _ ↦ ((⟪x, z⟫_ℝ : ℝ) : EReal) -
          fenchelConjugate (innerₗ E) f z) yk hyk.1
      have hyk_bot : fenchelConjugate (innerₗ E) f yk ≠ ⊥ := hf_bot yk
      have hval_k_r : (envelopeFun f C (x + t • v)).toReal =
          ⟪x + t • v, yk⟫_ℝ - (fenchelConjugate (innerₗ E) f yk).toReal := by
        have h := hval_k yk hyk_mem
        rw [← EReal.coe_toReal hfin_k.2 hfin_k.1, ← EReal.coe_toReal hyk.2.1 hyk_bot,
          ← EReal.coe_sub, EReal.coe_eq_coe_iff] at h
        exact h
      have hlow_x_r : ⟪x, yk⟫_ℝ - (fenchelConjugate (innerₗ E) f yk).toReal ≤
          (envelopeFun f C x).toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_sub, EReal.coe_toReal hyk.2.1 hyk_bot,
          EReal.coe_toReal hfin.2 hfin.1]
        exact hlow_x
      rw [inner_add_left, real_inner_smul_left] at hval_k_r
      have ht_mul : t * ⟪y₀, v⟫_ℝ ≤ t * ⟪yk, v⟫_ℝ := by
        have h' : t * ⟪v, y₀⟫_ℝ ≤ t * ⟪v, yk⟫_ℝ := by linarith
        simpa [real_inner_comm] using h'
      exact ⟨yk, hyk.1, le_of_mul_le_mul_left ht_mul ht_pos, hyk.2.2⟩
    choose y hyC hy_inner hy_max using hseq
    obtain ⟨y_bar, hy_bar_C, φ, hφ_mono, hφ_tend⟩ := hC_comp.tendsto_subseq hyC
    have hy_bar_inner : ⟪y₀, v⟫_ℝ ≤ ⟪y_bar, v⟫_ℝ :=
      ge_of_tendsto
        ((continuous_inner.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
          hφ_tend)
        (Eventually.of_forall fun k ↦ hy_inner (φ k))
    have ht_lim : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
        |>.atTop_add tendsto_const_nhds)
    have hxt_lim : Tendsto (fun k : ℕ ↦ x + (1 / ((φ k : ℝ) + 1)) • v) atTop (𝓝 x) := by
      have h0 : (x : E) + (0 : ℝ) • v = x := by simp
      nth_rw 2 [← h0]
      exact tendsto_const_nhds.add (ht_lim.smul tendsto_const_nhds)
    have hy_bar_le : ∀ z ∈ C, fenchelConjugate (innerₗ E) f z ≠ ⊤ →
        fenchelConjugate (innerₗ E) f y_bar ≤
          ((⟪x, y_bar - z⟫_ℝ + (fenchelConjugate (innerₗ E) f z).toReal : ℝ) : EReal) := by
      intro z hzC hz_top
      set r_lim : ℝ := ⟪x, y_bar - z⟫_ℝ + (fenchelConjugate (innerₗ E) f z).toReal
      by_contra! hgt
      have hgt' : (r_lim : EReal) < fenchelConjugate (innerₗ E) f y_bar := hgt
      obtain ⟨a, ha1, ha2⟩ : ∃ a : ℝ, r_lim < a ∧
          (a : EReal) < fenchelConjugate (innerₗ E) f y_bar := by
        by_cases hyb_top : fenchelConjugate (innerₗ E) f y_bar = ⊤
        · exact ⟨r_lim + 1, by linarith, by rw [hyb_top]; exact EReal.coe_lt_top _⟩
        · have hyb_r : r_lim < (fenchelConjugate (innerₗ E) f y_bar).toReal := by
            rw [← EReal.coe_lt_coe_iff,
              EReal.coe_toReal hyb_top (hf_bot y_bar)]
            exact hgt'
          refine ⟨(r_lim + (fenchelConjugate (innerₗ E) f y_bar).toReal) / 2,
            by linarith, ?_⟩
          have heq_ybar :
              ((fenchelConjugate (innerₗ E) f y_bar).toReal : EReal) =
                fenchelConjugate (innerₗ E) f y_bar :=
            EReal.coe_toReal hyb_top (hf_bot y_bar)
          conv_rhs => rw [← heq_ybar]
          rw [EReal.coe_lt_coe_iff]
          linarith
      have hlsc_f := lowerSemicontinuous_fenchelConjugate_innerₗ f
      have hev₁ : ∀ᶠ k in atTop,
          (a : EReal) < fenchelConjugate (innerₗ E) f (y (φ k)) :=
        hφ_tend (hlsc_f y_bar (a : EReal) ha2)
      have hlim_r : Tendsto (fun k : ℕ ↦
          ⟪x + (1 / ((φ k : ℝ) + 1)) • v, y (φ k) - z⟫_ℝ +
            (fenchelConjugate (innerₗ E) f z).toReal) atTop (𝓝 r_lim) :=
        (hxt_lim.inner (hφ_tend.sub tendsto_const_nhds)).add tendsto_const_nhds
      have hev₂ : ∀ᶠ k in atTop,
          ⟪x + (1 / ((φ k : ℝ) + 1)) • v, y (φ k) - z⟫_ℝ +
            (fenchelConjugate (innerₗ E) f z).toReal < a :=
        hlim_r (Iio_mem_nhds ha1)
      have hle_rhs : ∀ k : ℕ, fenchelConjugate (innerₗ E) f (y (φ k)) ≤
          ((⟪x + (1 / ((φ k : ℝ) + 1)) • v, y (φ k) - z⟫_ℝ +
            (fenchelConjugate (innerₗ E) f z).toReal : ℝ) : EReal) := by
        intro k
        have hk := hy_max (φ k) z hzC
        by_cases hyk_top : fenchelConjugate (innerₗ E) f (y (φ k)) = ⊤
        · have h1 : ((⟪x + (1 / ((φ k : ℝ) + 1)) • v, z⟫_ℝ : ℝ) : EReal) -
              fenchelConjugate (innerₗ E) f z ≤ ⊥ := by
            simpa [hyk_top, EReal.sub_top] using hk
          rw [← EReal.coe_toReal hz_top (hf_bot z), ← EReal.coe_sub] at h1
          exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe _))
        · have h_yk :
              ((fenchelConjugate (innerₗ E) f (y (φ k))).toReal : EReal) =
                fenchelConjugate (innerₗ E) f (y (φ k)) :=
            EReal.coe_toReal hyk_top (hf_bot _)
          have h_z :
              ((fenchelConjugate (innerₗ E) f z).toReal : EReal) =
                fenchelConjugate (innerₗ E) f z :=
            EReal.coe_toReal hz_top (hf_bot _)
          rw [← h_yk, ← h_z] at hk
          simp only [← EReal.coe_sub, EReal.coe_le_coe_iff] at hk
          rw [← h_yk, EReal.coe_le_coe_iff, inner_sub_right]
          linarith
      obtain ⟨k, hk1, hk2⟩ := (hev₁.and hev₂).exists
      have hlt_coe : (a : EReal) <
          ((⟪x + (1 / ((φ k : ℝ) + 1)) • v, y (φ k) - z⟫_ℝ +
            (fenchelConjugate (innerₗ E) f z).toReal : ℝ) : EReal) :=
        lt_of_lt_of_le hk1 (hle_rhs k)
      rw [EReal.coe_lt_coe_iff] at hlt_coe
      linarith
    obtain ⟨z₀, hz₀_C, hz₀_top⟩ := hC_ne
    have hy_bar_top : fenchelConjugate (innerₗ E) f y_bar ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (hy_bar_le z₀ hz₀_C hz₀_top)
    have hy_bar_mem : y_bar ∈ argMaxEnvelope f C x := by
      rw [mem_argMaxEnvelope_iff]
      refine ⟨hy_bar_C, hy_bar_top, fun z hzC ↦ ?_⟩
      by_cases hz_top : fenchelConjugate (innerₗ E) f z = ⊤
      · simp [hz_top]
      · have hle := hy_bar_le z hzC hz_top
        have h_yb :
            ((fenchelConjugate (innerₗ E) f y_bar).toReal : EReal) =
              fenchelConjugate (innerₗ E) f y_bar :=
          EReal.coe_toReal hy_bar_top (hf_bot y_bar)
        have h_z :
            ((fenchelConjugate (innerₗ E) f z).toReal : EReal) =
              fenchelConjugate (innerₗ E) f z :=
          EReal.coe_toReal hz_top (hf_bot z)
        conv_lhs at hle => rw [← h_yb]
        conv_lhs => rw [← h_z]
        conv_rhs => rw [← h_yb]
        simp only [← EReal.coe_sub, EReal.coe_le_coe_iff] at hle ⊢
        rw [inner_sub_right] at hle
        linarith
    linarith [hv_K y_bar hy_bar_mem, hv_y₀, hy_bar_inner]
  · refine convexHull_min (fun y hy_mem ↦ ?_)
      (convex_subdifferential (innerₗ E) (envelopeFun f C) x)
    rw [mem_subdifferential_iff]
    refine ⟨hfin.1, hfin.2, fun x' ↦ ?_⟩
    have hy := mem_argMaxEnvelope_iff.mp hy_mem
    have hval_y := hval y hy_mem
    have hy_bot := hf_bot y
    have hle_x' : ((⟪x', y⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f y ≤
        envelopeFun f C x' := by
      rw [envelopeFun_apply]
      exact le_iSup₂ (f := fun z _ ↦ ((⟪x', z⟫_ℝ : ℝ) : EReal) -
        fenchelConjugate (innerₗ E) f z) y hy.1
    refine le_trans ?_ hle_x'
    rw [hval_y, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_toReal hy.2.1 hy_bot,
      ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff, inner_sub_left,
      real_inner_comm x y]
    linarith

/-- Subdifferential intersection identity `∂f_C(x) ∩ C = Arg_C(x)`. -/
theorem subdifferential_envelopeFun_inter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal} (hproper : ∃ x, f x ≠ ⊤)
    {C : Set E} (hC_comp : IsCompact C)
    (hC_ne : (C ∩ {y | fenchelConjugate (innerₗ E) f y ≠ ⊤}).Nonempty) (x : E) :
    subdifferential (innerₗ E) (envelopeFun f C) x ∩ C = argMaxEnvelope f C x := by
  have hfin := (envelopeFun_compact_bounds hproper hC_comp hC_ne).1 x
  have ⟨x_p, hx_p⟩ := hproper
  have hf_bot : ∀ y, fenchelConjugate (innerₗ E) f y ≠ ⊥ := fun y ↦
    fenchelConjugate_ne_bot (innerₗ E) hx_p y
  obtain ⟨_, _, hval⟩ := argMaxEnvelope_nonempty_and_isCompact hproper hC_comp hC_ne x
  ext y
  rw [Set.mem_inter_iff, subdifferential_envelopeFun_eq_convexHull hproper hC_comp hC_ne x]
  constructor
  · rintro ⟨hy_hull, hyC⟩
    let S : Set E := {z : E | fenchelConjugate (innerₗ E) f z -
      ((⟪x, z⟫_ℝ : ℝ) : EReal) ≤ -envelopeFun f C x}
    have hS_conv : Convex ℝ S := by
      have hg_epi : Convex ℝ {p : E × ℝ |
          fenchelConjugate (innerₗ E) f p.1 - ((⟪x, p.1⟫_ℝ : ℝ) : EReal) ≤ (p.2 : EReal)} := by
        have heq : {p : E × ℝ | fenchelConjugate (innerₗ E) f p.1 -
            ((⟪x, p.1⟫_ℝ : ℝ) : EReal) ≤ (p.2 : EReal)} =
            {p : E × ℝ | fenchelConjugate (innerₗ E) f p.1 +
              ((innerₗ E p.1 (-x) + 0 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
          ext p
          simp [sub_eq_add_neg, innerₗ_apply_apply, real_inner_comm]
        rw [heq, convex_epigraph_add_affine_iff (innerₗ E) (-x) 0]
        exact convex_epigraph_fenchelConjugate (innerₗ E) f
      intro a ha b hb u v hu hv huv
      have ha' : (a, -(envelopeFun f C x).toReal) ∈
          {p : E × ℝ | fenchelConjugate (innerₗ E) f p.1 -
            ((⟪x, p.1⟫_ℝ : ℝ) : EReal) ≤ (p.2 : EReal)} := by
        simpa [S, EReal.coe_toReal hfin.2 hfin.1, EReal.coe_neg] using ha
      have hb' : (b, -(envelopeFun f C x).toReal) ∈
          {p : E × ℝ | fenchelConjugate (innerₗ E) f p.1 -
            ((⟪x, p.1⟫_ℝ : ℝ) : EReal) ≤ (p.2 : EReal)} := by
        simpa [S, EReal.coe_toReal hfin.2 hfin.1, EReal.coe_neg] using hb
      have hab := hg_epi ha' hb' hu hv huv
      have hcomb : u * -(envelopeFun f C x).toReal + v * -(envelopeFun f C x).toReal =
          -(envelopeFun f C x).toReal := by
        rw [← add_mul, huv, one_mul]
      dsimp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hab
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hab
      rw [hcomb, EReal.coe_neg, EReal.coe_toReal hfin.2 hfin.1] at hab
      exact hab
    have hsub_S : argMaxEnvelope f C x ⊆ S := by
      intro z hz
      have hzv := hval z hz
      rw [mem_argMaxEnvelope_iff] at hz
      rw [Set.mem_ofPred_eq, hzv, ← EReal.coe_toReal hz.2.1 (hf_bot z), ← EReal.coe_sub,
        ← EReal.coe_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff]
      linarith
    have hy_S : y ∈ S := convexHull_min hsub_S hS_conv hy_hull
    have hy_top : fenchelConjugate (innerₗ E) f y ≠ ⊤ := by
      intro htop
      rw [Set.mem_ofPred_eq, htop, sub_eq_add_neg, ← EReal.coe_neg,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hy_S
      exact hfin.1 (by
        simpa [EReal.coe_toReal hfin.2 hfin.1] using hy_S)
    rw [mem_argMaxEnvelope_iff]
    refine ⟨hyC, hy_top, fun z hzC ↦ ?_⟩
    have hz_le : ((⟪x, z⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f z ≤
        envelopeFun f C x := by
      rw [envelopeFun_apply]
      exact le_iSup₂ (f := fun w _ ↦ ((⟪x, w⟫_ℝ : ℝ) : EReal) -
        fenchelConjugate (innerₗ E) f w) z hzC
    refine hz_le.trans ?_
    rw [Set.mem_ofPred_eq, ← EReal.coe_toReal hy_top (hf_bot y),
      ← EReal.coe_toReal hfin.2 hfin.1] at hy_S
    rw [← EReal.coe_sub, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hy_S
    rw [← EReal.coe_toReal hy_top (hf_bot y), ← EReal.coe_toReal hfin.2 hfin.1,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  · intro hy
    refine ⟨subset_convexHull ℝ _ hy, ?_⟩
    rw [mem_argMaxEnvelope_iff] at hy
    exact hy.1

/-- Contact equivalence `(∂f(x) ∩ C).Nonempty ↔ f(x) = f_C(x)` and intersection equality. -/
theorem mem_subdifferential_inter_iff_envelopeFun_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) (hproper : ∃ x, f x ≠ ⊤)
    {C : Set E} (hC_comp : IsCompact C)
    (hC_ne : (C ∩ {y | fenchelConjugate (innerₗ E) f y ≠ ⊤}).Nonempty) (x : E) :
    ((subdifferential (innerₗ E) f x ∩ C).Nonempty ↔ f x = envelopeFun f C x) ∧
      (f x = envelopeFun f C x → subdifferential (innerₗ E) f x ∩ C =
        subdifferential (innerₗ E) (envelopeFun f C) x ∩ C) := by
  have hle : envelopeFun f C x ≤ f x := envelopeFun_le hconv hlsc hbot C x
  have hbiconj := fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hconv hlsc hbot
  have hflip : (innerₗ E).flip = innerₗ E := by
    ext a b
    simp [innerₗ_apply_apply]
  have h_imp : ∀ y ∈ subdifferential (innerₗ E) f x ∩ C, f x = envelopeFun f C x := by
    rintro y ⟨hy_sub, hyC⟩
    have hy_top : fenchelConjugate (innerₗ E) f y ≠ ⊤ :=
      fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hy_sub
    have hy_bot : fenchelConjugate (innerₗ E) f y ≠ ⊥ := by
      obtain ⟨xp, hxp⟩ := hproper
      exact fenchelConjugate_ne_bot (innerₗ E) hxp y
    have heq_f : f x + fenchelConjugate (innerₗ E) f y = ((⟪x, y⟫_ℝ : ℝ) : EReal) := by
      simpa [innerₗ_apply_apply, real_inner_comm] using
        (mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ E)).mp hy_sub
    have hf_fin : f x = ((⟪x, y⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f y := by
      have hx_top := ne_top_of_mem_subdifferential (innerₗ E) hy_sub
      have hx_bot := ne_bot_of_mem_subdifferential (innerₗ E) hy_sub
      rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hy_top hy_bot,
        ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq_f
      rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hy_top hy_bot,
        ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      linarith
    have hge : f x ≤ envelopeFun f C x := by
      rw [hf_fin, envelopeFun_apply]
      exact le_iSup₂ (f := fun z _ ↦ ((⟪x, z⟫_ℝ : ℝ) : EReal) -
        fenchelConjugate (innerₗ E) f z) y hyC
    exact le_antisymm hge hle
  have h_sub_eq : f x = envelopeFun f C x →
      subdifferential (innerₗ E) f x ∩ C = subdifferential (innerₗ E) (envelopeFun f C) x ∩ C := by
    intro heq
    rw [subdifferential_envelopeFun_inter hproper hC_comp hC_ne x]
    ext y
    simp only [Set.mem_inter_iff, mem_argMaxEnvelope_iff]
    constructor
    · rintro ⟨hy_sub, hyC⟩
      have hy_top := fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hy_sub
      have hy_bot : fenchelConjugate (innerₗ E) f y ≠ ⊥ := by
        obtain ⟨xp, hxp⟩ := hproper
        exact fenchelConjugate_ne_bot (innerₗ E) hxp y
      have heq_f : f x + fenchelConjugate (innerₗ E) f y = ((⟪x, y⟫_ℝ : ℝ) : EReal) := by
        simpa [innerₗ_apply_apply, real_inner_comm] using
          (mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ E)).mp hy_sub
      have hx_top := ne_top_of_mem_subdifferential (innerₗ E) hy_sub
      have hx_bot := ne_bot_of_mem_subdifferential (innerₗ E) hy_sub
      refine ⟨hyC, hy_top, fun z hzC ↦ ?_⟩
      have hze : ((⟪x, z⟫_ℝ : ℝ) : EReal) - fenchelConjugate (innerₗ E) f z ≤ f x := by
        rw [heq, envelopeFun_apply]
        exact le_iSup₂ (f := fun w _ ↦ ((⟪x, w⟫_ℝ : ℝ) : EReal) -
          fenchelConjugate (innerₗ E) f w) z hzC
      refine hze.trans ?_
      rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hy_top hy_bot] at heq_f ⊢
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at heq_f
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    · rintro ⟨hyC, hy_top, hmax⟩
      refine ⟨?_, hyC⟩
      have hval := (argMaxEnvelope_nonempty_and_isCompact hproper hC_comp hC_ne x).2.2 y
        (mem_argMaxEnvelope_iff.mpr ⟨hyC, hy_top, hmax⟩)
      have hfin := (envelopeFun_compact_bounds hproper hC_comp hC_ne).1 x
      have hy_bot : fenchelConjugate (innerₗ E) f y ≠ ⊥ := by
        obtain ⟨xp, hxp⟩ := hproper
        exact fenchelConjugate_ne_bot (innerₗ E) hxp y
      rw [← heq] at hval
      have hx_top : f x ≠ ⊤ := heq ▸ hfin.2
      have hx_bot : f x ≠ ⊥ := hbot x
      rw [mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ E)]
      simp only [innerₗ_apply_apply]
      rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hy_top hy_bot] at hval ⊢
      rw [← EReal.coe_sub, EReal.coe_eq_coe_iff] at hval
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff]
      linarith
  refine ⟨⟨fun ⟨y, hy⟩ ↦ h_imp y hy, fun heq ↦ ?_⟩, h_sub_eq⟩
  obtain ⟨y, hy⟩ := (argMaxEnvelope_nonempty_and_isCompact hproper hC_comp hC_ne x).1
  rw [← subdifferential_envelopeFun_inter hproper hC_comp hC_ne x, ← h_sub_eq heq] at hy
  exact ⟨y, hy⟩

end EnvelopeHelpers

/-! ### Saddle function duality and 1D concave mean-value theorem (`th:1`) -/

section SaddleHelpers

/-- Saddle function `g(t, u) = inf_{s ∈ ℝ} (φ(insertCoord j s u) - s * t)`. -/
noncomputable def saddleFun {n : ℕ} (j : Fin (n + 1))
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (t : ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf (Set.range fun s : ℝ ↦ φ (insertCoord j s u) - s * t)

/-- Definitional unfolding of `saddleFun`. -/
theorem saddleFun_def {n : ℕ} (j : Fin (n + 1))
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (t : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    saddleFun j φ t u = sInf (Set.range fun s : ℝ ↦ φ (insertCoord j s u) - s * t) := by rfl

/-- Characterization of `saddleFun` attaining its infimum under a pair of lower affine bounds
straddling `t ∈ (a, b)`. -/
theorem saddleFun_bddBelow_and_attains {n : ℕ} (j : Fin (n + 1))
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hlin : HasLinearGrowth φ) {a b t : ℝ} (ht : t ∈ Set.Ioo a b)
    {y₁ y₂ : EuclideanSpace ℝ (Fin (n + 1))} {c₁ c₂ : ℝ}
    (hy₁ : y₁ j ≤ a) (hy₂ : b ≤ y₂ j)
    (hc₁ : ∀ x, ⟪x, y₁⟫_ℝ - c₁ ≤ φ x) (hc₂ : ∀ x, ⟪x, y₂⟫_ℝ - c₂ ≤ φ x)
    (u : EuclideanSpace ℝ (Fin n)) :
    BddBelow (Set.range fun s : ℝ ↦ φ (insertCoord j s u) - s * t) ∧
      ∃ s : ℝ, saddleFun j φ t u = φ (insertCoord j s u) - s * t := by
  set L₁ : ℝ := ⟪u, dropCoord j y₁⟫_ℝ - c₁
  set L₂ : ℝ := ⟪u, dropCoord j y₂⟫_ℝ - c₂
  set δ : ℝ := min (t - a) (b - t)
  have hδ : 0 < δ := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  have hlow_s : ∀ s : ℝ, min L₁ L₂ + δ * |s| ≤ φ (insertCoord j s u) - s * t := by
    intro s
    have h1 := hc₁ (insertCoord j s u)
    have h2 := hc₂ (insertCoord j s u)
    nth_rw 1 [← insertCoord_dropCoord j y₁] at h1
    nth_rw 1 [← insertCoord_dropCoord j y₂] at h2
    rw [inner_insertCoord] at h1 h2
    by_cases hs : 0 ≤ s
    · have hmul : δ * |s| ≤ s * (y₂ j - t) := by
        rw [abs_of_nonneg hs, mul_comm s]
        exact mul_le_mul_of_nonneg_right
          ((min_le_right (t - a) (b - t)).trans (sub_le_sub_right hy₂ t)) hs
      have hmin : min L₁ L₂ ≤ L₂ := min_le_right _ _
      linarith
    · have hs_neg : s ≤ 0 := le_of_not_ge hs
      have hmul : δ * |s| ≤ (-s) * (t - y₁ j) := by
        rw [abs_of_nonpos hs_neg, mul_comm (-s)]
        exact mul_le_mul_of_nonneg_right
          ((min_le_left (t - a) (b - t)).trans (sub_le_sub_left hy₁ t))
          (neg_nonneg.mpr hs_neg)
      have hmin : min L₁ L₂ ≤ L₁ := min_le_left _ _
      linarith
  have hbdd : BddBelow (Set.range fun s : ℝ ↦ φ (insertCoord j s u) - s * t) :=
    ⟨min L₁ L₂, by rintro _ ⟨s, rfl⟩; linarith [hlow_s s, mul_nonneg hδ.le (abs_nonneg s)]⟩
  have hcont_φ : Continuous φ := convexOn_continuous_of_hasLinearGrowth hφ hlin
  have hcont_s : Continuous (fun s : ℝ ↦ φ (insertCoord j s u) - s * t) :=
    (hcont_φ.comp ((continuous_insertCoord j).comp (continuous_id.prodMk continuous_const))).sub
      (continuous_id.mul continuous_const)
  set M : ℝ := max 1 ((φ (insertCoord j 0 u) - min L₁ L₂) / δ)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcompact : IsCompact (Set.Icc (-M) M) := isCompact_Icc
  obtain ⟨s₀, _, hs₀_min⟩ := hcompact.exists_isMinOn ⟨0, by simp [hM_pos.le]⟩ hcont_s.continuousOn
  have hs₀_global : ∀ s : ℝ, φ (insertCoord j s₀ u) - s₀ * t ≤ φ (insertCoord j s u) - s * t := by
    intro s
    by_cases hs : s ∈ Set.Icc (-M) M
    · exact hs₀_min hs
    · have hs_abs : M < |s| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hle0 : φ (insertCoord j s₀ u) - s₀ * t ≤ φ (insertCoord j 0 u) - 0 * t :=
        hs₀_min ⟨by linarith, hM_pos.le⟩
      have hgeM : (φ (insertCoord j 0 u) - min L₁ L₂) / δ ≤ M := le_max_right _ _
      have hge_s : φ (insertCoord j 0 u) ≤ φ (insertCoord j s u) - s * t := by
        have h1 : φ (insertCoord j 0 u) - min L₁ L₂ ≤ δ * M := by
          simpa [mul_comm] using (div_le_iff₀ hδ).mp hgeM
        have h2 : δ * M ≤ δ * |s| := mul_le_mul_of_nonneg_left hs_abs.le hδ.le
        linarith [hlow_s s]
      linarith
  refine ⟨hbdd, s₀, ?_⟩
  rw [saddleFun_def]
  exact le_antisymm (csInf_le hbdd ⟨s₀, rfl⟩)
    (le_csInf ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨s, rfl⟩; exact hs₀_global s))

/-- Convexity on `Set.univ` and linear growth of `u ↦ saddleFun j φ t u`. -/
theorem saddleFun_convex_linearGrowth {n : ℕ} (j : Fin (n + 1))
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hlin : HasLinearGrowth φ) {a b t : ℝ} (ht : t ∈ Set.Ioo a b)
    {y₁ y₂ : EuclideanSpace ℝ (Fin (n + 1))} {c₁ c₂ : ℝ}
    (hy₁ : y₁ j ≤ a) (hy₂ : b ≤ y₂ j)
    (hc₁ : ∀ x, ⟪x, y₁⟫_ℝ - c₁ ≤ φ x) (hc₂ : ∀ x, ⟪x, y₂⟫_ℝ - c₂ ≤ φ x) :
    ConvexOn ℝ Set.univ (saddleFun j φ t) ∧ HasLinearGrowth (saddleFun j φ t) := by
  constructor
  · refine ⟨convex_univ, fun u₁ _ u₂ _ α β hα hβ hαβ ↦ ?_⟩
    obtain ⟨hbdd_c, s_c, _⟩ :=
      saddleFun_bddBelow_and_attains j hφ hlin ht hy₁ hy₂ hc₁ hc₂ (α • u₁ + β • u₂)
    obtain ⟨_, s₁, hs₁⟩ := saddleFun_bddBelow_and_attains j hφ hlin ht hy₁ hy₂ hc₁ hc₂ u₁
    obtain ⟨_, s₂, hs₂⟩ := saddleFun_bddBelow_and_attains j hφ hlin ht hy₁ hy₂ hc₁ hc₂ u₂
    have hle_sInf : saddleFun j φ t (α • u₁ + β • u₂) ≤
        φ (insertCoord j (α * s₁ + β * s₂) (α • u₁ + β • u₂)) - (α * s₁ + β * s₂) * t := by
      rw [saddleFun_def]
      exact csInf_le hbdd_c ⟨α * s₁ + β * s₂, rfl⟩
    have hcomb : insertCoord j (α * s₁ + β * s₂) (α • u₁ + β • u₂) =
        α • insertCoord j s₁ u₁ + β • insertCoord j s₂ u₂ := by
      rw [insertCoord_add, insertCoord_smul, insertCoord_smul]
    have hconv := hφ.2 (x := insertCoord j s₁ u₁) (y := insertCoord j s₂ u₂)
      (Set.mem_univ _) (Set.mem_univ _) hα hβ hαβ
    rw [← hcomb] at hconv
    dsimp only [smul_eq_mul] at hconv ⊢
    rw [hs₁, hs₂]
    linarith
  · obtain ⟨K, hK_pos, hK⟩ := hasLinearGrowth_iff.mp hlin
    set M : ℝ := max K (max ‖dropCoord j y₁‖ (max ‖dropCoord j y₂‖ (max |c₁| (max |c₂| 1))))
    rw [hasLinearGrowth_iff]
    refine ⟨M, lt_of_lt_of_le hK_pos (le_max_left _ _), fun u ↦ ?_⟩
    obtain ⟨hbdd_u, s_u, hs_u⟩ :=
      saddleFun_bddBelow_and_attains j hφ hlin ht hy₁ hy₂ hc₁ hc₂ u
    have hupp : saddleFun j φ t u ≤ φ (insertCoord j 0 u) := by
      rw [saddleFun_def]
      simpa using csInf_le hbdd_u ⟨0, rfl⟩
    have hupp_norm : φ (insertCoord j 0 u) ≤ K * (1 + ‖u‖) := by
      have h1 := (le_abs_self (φ (insertCoord j 0 u))).trans (hK (insertCoord j 0 u))
      have hnorm : ‖insertCoord j 0 u‖ = ‖u‖ := by
        have hsq : ‖insertCoord j 0 u‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [norm_sq_insertCoord]; ring
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rwa [hnorm] at h1
    have h1 := hc₁ (insertCoord j s_u u)
    have h2 := hc₂ (insertCoord j s_u u)
    nth_rw 1 [← insertCoord_dropCoord j y₁] at h1
    nth_rw 1 [← insertCoord_dropCoord j y₂] at h2
    rw [inner_insertCoord] at h1 h2
    have hlow : min (⟪u, dropCoord j y₁⟫_ℝ - c₁) (⟪u, dropCoord j y₂⟫_ℝ - c₂) ≤
        saddleFun j φ t u := by
      rw [hs_u]
      by_cases hs : 0 ≤ s_u
      · have : 0 ≤ s_u * (y₂ j - t) := mul_nonneg hs (by linarith [ht.2])
        exact (min_le_right _ _).trans (by linarith)
      · have : 0 ≤ (-s_u) * (t - y₁ j) := mul_nonneg (by linarith) (by linarith [ht.1])
        exact (min_le_left _ _).trans (by linarith)
    have hcs₁ : -(‖dropCoord j y₁‖ * ‖u‖) ≤ ⟪u, dropCoord j y₁⟫_ℝ := by
      have h := abs_real_inner_le_norm u (dropCoord j y₁)
      linarith [neg_le_of_abs_le h, mul_comm ‖u‖ ‖dropCoord j y₁‖]
    have hcs₂ : -(‖dropCoord j y₂‖ * ‖u‖) ≤ ⟪u, dropCoord j y₂⟫_ℝ := by
      have h := abs_real_inner_le_norm u (dropCoord j y₂)
      linarith [neg_le_of_abs_le h, mul_comm ‖u‖ ‖dropCoord j y₂‖]
    have hM1 : K ≤ M := le_max_left _ _
    have hM2 : ‖dropCoord j y₁‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hM3 : ‖dropCoord j y₂‖ ≤ M :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hM4 : |c₁| ≤ M :=
      (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    have hM5 : |c₂| ≤ M :=
      (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    have hn : 0 ≤ ‖u‖ := norm_nonneg u
    rw [abs_le]
    constructor
    · have hmin_b : -(M * (1 + ‖u‖)) ≤
          min (⟪u, dropCoord j y₁⟫_ℝ - c₁) (⟪u, dropCoord j y₂⟫_ℝ - c₂) := by
        refine le_min ?_ ?_
        · nlinarith [le_abs_self c₁]
        · nlinarith [le_abs_self c₂]
      exact hmin_b.trans hlow
    · exact hupp.trans (hupp_norm.trans (by nlinarith))

/-- `t ↦ -saddleFun j φ t u` is convex on `(a, b)` (so `t ↦ saddleFun j φ t u` is concave on
`(a, b)`). -/
theorem saddleFun_concave {n : ℕ} (j : Fin (n + 1))
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hlin : HasLinearGrowth φ) {a b : ℝ} {y₁ y₂ : EuclideanSpace ℝ (Fin (n + 1))} {c₁ c₂ : ℝ}
    (hy₁ : y₁ j ≤ a) (hy₂ : b ≤ y₂ j)
    (hc₁ : ∀ x, ⟪x, y₁⟫_ℝ - c₁ ≤ φ x) (hc₂ : ∀ x, ⟪x, y₂⟫_ℝ - c₂ ≤ φ x)
    (u : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ (Set.Ioo a b) (fun t ↦ -saddleFun j φ t u) := by
  refine ⟨convex_Ioo a b, fun t₁ ht₁ t₂ ht₂ α β hα hβ hαβ ↦ ?_⟩
  obtain ⟨hbdd₁, _, _⟩ := saddleFun_bddBelow_and_attains j hφ hlin ht₁ hy₁ hy₂ hc₁ hc₂ u
  obtain ⟨hbdd₂, _, _⟩ := saddleFun_bddBelow_and_attains j hφ hlin ht₂ hy₁ hy₂ hc₁ hc₂ u
  have hge : α * saddleFun j φ t₁ u + β * saddleFun j φ t₂ u ≤
      saddleFun j φ (α * t₁ + β * t₂) u := by
    rw [saddleFun_def j φ (α * t₁ + β * t₂) u]
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨s, rfl⟩
    have h1 : saddleFun j φ t₁ u ≤ φ (insertCoord j s u) - s * t₁ := by
      rw [saddleFun_def]
      exact csInf_le hbdd₁ ⟨s, rfl⟩
    have h2 : saddleFun j φ t₂ u ≤ φ (insertCoord j s u) - s * t₂ := by
      rw [saddleFun_def]
      exact csInf_le hbdd₂ ⟨s, rfl⟩
    have h1' := mul_le_mul_of_nonneg_left h1 hα
    have h2' := mul_le_mul_of_nonneg_left h2 hβ
    have hcomb : α * (φ (insertCoord j s u) - s * t₁) + β * (φ (insertCoord j s u) - s * t₂) =
        φ (insertCoord j s u) - s * (α * t₁ + β * t₂) := by
      calc α * (φ (insertCoord j s u) - s * t₁) + β * (φ (insertCoord j s u) - s * t₂)
          = (α + β) * φ (insertCoord j s u) - s * (α * t₁ + β * t₂) := by ring
        _ = φ (insertCoord j s u) - s * (α * t₁ + β * t₂) := by rw [hαβ, one_mul]
    linarith
  dsimp only [smul_eq_mul] at hge ⊢
  linarith

/-- Subdifferential characterization of `(t, v) ∈ ∂φ(s, u)` in terms of `saddleFun`, together
with the saddle equality `saddleFun j φ t u = φ(s, u) - s * t`. -/
theorem saddleFun_subdiff_iff {n : ℕ} (j : Fin (n + 1))
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hlin : HasLinearGrowth φ) {a b t : ℝ} (ht : t ∈ Set.Ioo a b)
    {y₁ y₂ : EuclideanSpace ℝ (Fin (n + 1))} {c₁ c₂ : ℝ}
    (hy₁ : y₁ j ≤ a) (hy₂ : b ≤ y₂ j)
    (hc₁ : ∀ x, ⟪x, y₁⟫_ℝ - c₁ ≤ φ x) (hc₂ : ∀ x, ⟪x, y₂⟫_ℝ - c₂ ≤ φ x)
    (s : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    (insertCoord j t v ∈
        subdifferential (innerₗ _) (fun x ↦ (φ x : EReal)) (insertCoord j s u) ↔
      (∀ u' : EuclideanSpace ℝ (Fin n),
        saddleFun j φ t u + ⟪u' - u, v⟫_ℝ ≤ saddleFun j φ t u') ∧
      (∀ t' ∈ Set.Ioo a b,
        -saddleFun j φ t u + s * (t' - t) ≤ -saddleFun j φ t' u)) ∧
      (insertCoord j t v ∈
          subdifferential (innerₗ _) (fun x ↦ (φ x : EReal)) (insertCoord j s u) →
        saddleFun j φ t u = φ (insertCoord j s u) - s * t) := by
  have heq_of_sub : insertCoord j t v ∈
      subdifferential (innerₗ _) (fun x ↦ (φ x : EReal)) (insertCoord j s u) →
      saddleFun j φ t u = φ (insertCoord j s u) - s * t := by
    intro hsub
    rw [mem_subdifferential_coe_iff] at hsub
    obtain ⟨hbdd, _, _⟩ := saddleFun_bddBelow_and_attains j hφ hlin ht hy₁ hy₂ hc₁ hc₂ u
    refine le_antisymm (by rw [saddleFun_def]; exact csInf_le hbdd ⟨s, rfl⟩) ?_
    rw [saddleFun_def]
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨s', rfl⟩
    have h1 := hsub (insertCoord j s' u)
    rw [← insertCoord_sub, innerₗ_apply_apply, real_inner_comm, inner_insertCoord] at h1
    simp only [sub_self, inner_zero_right, add_zero] at h1
    linarith
  refine ⟨⟨fun hsub ↦ ?_, fun ⟨hu, ht_sub⟩ ↦ ?_⟩, heq_of_sub⟩
  · have hval := heq_of_sub hsub
    rw [mem_subdifferential_coe_iff] at hsub
    refine ⟨fun u' ↦ ?_, fun t' ht' ↦ ?_⟩
    · rw [hval, saddleFun_def]
      refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨s', rfl⟩
      have h1 := hsub (insertCoord j s' u')
      rw [← insertCoord_sub, innerₗ_apply_apply, real_inner_comm, inner_insertCoord,
        real_inner_comm (u' - u) v] at h1
      linarith
    · obtain ⟨hbdd', _, _⟩ := saddleFun_bddBelow_and_attains j hφ hlin ht' hy₁ hy₂ hc₁ hc₂ u
      have h1 : saddleFun j φ t' u ≤ φ (insertCoord j s u) - s * t' := by
        rw [saddleFun_def]
        exact csInf_le hbdd' ⟨s, rfl⟩
      linarith
  · have hval_s : saddleFun j φ t u = φ (insertCoord j s u) - s * t := by
      let h1 : ℝ → ℝ := fun r ↦ φ (insertCoord j r u)
      have hh1_conv : ConvexOn ℝ Set.univ h1 := by
        refine ⟨convex_univ, fun r₁ _ r₂ _ α β hα hβ hαβ ↦ ?_⟩
        have hcomb : insertCoord j (α * r₁ + β * r₂) u =
            α • insertCoord j r₁ u + β • insertCoord j r₂ u := by
          have : u = α • u + β • u := by
            rw [← add_smul, hαβ, one_smul]
          nth_rw 1 [this]
          rw [insertCoord_add, insertCoord_smul, insertCoord_smul]
        simpa [h1, hcomb] using hφ.2 (Set.mem_univ _) (Set.mem_univ _) hα hβ hαβ
      have hh1_cont : Continuous h1 :=
        (convexOn_continuous_of_hasLinearGrowth hφ hlin).comp
          ((continuous_insertCoord j).comp (continuous_id.prodMk continuous_const))
      have hh1_epi : Convex ℝ {p : ℝ × ℝ | (h1 p.1 : EReal) ≤ (p.2 : EReal)} :=
        convexOn_iff_convex_epigraph_ite.mp (by simpa using hh1_conv)
      have hbiconj := fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hh1_epi
        (EReal.continuous_coe_iff.mpr hh1_cont).lowerSemicontinuous
        (fun _ ↦ EReal.coe_ne_bot _)
      set ψ : ℝ → EReal := fenchelConjugate (innerₗ ℝ) (fun r ↦ (h1 r : EReal))
      have hψ_val : ∀ t' ∈ Set.Ioo a b, ψ t' = ((-saddleFun j φ t' u : ℝ) : EReal) := by
        intro t' ht'
        obtain ⟨hbdd', s', hs'⟩ :=
          saddleFun_bddBelow_and_attains j hφ hlin ht' hy₁ hy₂ hc₁ hc₂ u
        refine le_antisymm ?_ ?_
        · refine fenchelConjugate_le (innerₗ ℝ) fun r ↦ ?_
          rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
            EReal.coe_le_coe_iff]
          have hle : saddleFun j φ t' u ≤ h1 r - r * t' := by
            rw [saddleFun_def]
            exact csInf_le hbdd' ⟨r, rfl⟩
          linarith
        · have hsub := sub_le_fenchelConjugate (innerₗ ℝ) (fun r ↦ (h1 r : EReal)) s' t'
          rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub] at hsub
          have heq_neg : -saddleFun j φ t' u = t' * s' - h1 s' := by
            rw [hs']
            dsimp [h1]
            ring
          simpa [ψ, heq_neg] using hsub
      have hψ_bot : ∀ w : ℝ, ψ w ≠ ⊥ := fun w ↦
        fenchelConjugate_ne_bot (innerₗ ℝ) (f := fun r ↦ (h1 r : EReal))
          (x := 0) (EReal.coe_ne_top _) w
      have hs_sub : s ∈ subdifferential (innerₗ ℝ) ψ t := by
        rw [mem_subdifferential_iff]
        refine ⟨hψ_bot t, by rw [hψ_val t ht]; exact EReal.coe_ne_top _, fun t' ↦ ?_⟩
        by_cases ht'_top : ψ t' = ⊤
        · simp [ht'_top]
        · have hψ_conv : Convex ℝ {p : ℝ × ℝ | ψ p.1 ≤ (p.2 : EReal)} :=
            convex_epigraph_fenchelConjugate (innerₗ ℝ) _
          by_cases hteq : t' = t
          · simp [hteq]
          · set δ : ℝ := min (t - a) (b - t)
            have hδ : 0 < δ := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
            set lam : ℝ := min (1 : ℝ) (δ / (2 * |t' - t|))
            have hlam_pos : 0 < lam := by
              have hne : 0 < |t' - t| := abs_pos.mpr (sub_ne_zero.mpr hteq)
              exact lt_min zero_lt_one (by positivity)
            have hlam_le : lam ≤ 1 := min_le_left _ _
            set t_mid : ℝ := (1 - lam) * t + lam * t'
            have hmid_mem : t_mid ∈ Set.Ioo a b := by
              have hdist : |t_mid - t| ≤ δ / 2 := by
                have heq : t_mid - t = lam * (t' - t) := by ring
                rw [heq, abs_mul, abs_of_pos hlam_pos]
                have hne : 0 < |t' - t| := abs_pos.mpr (sub_ne_zero.mpr hteq)
                calc lam * |t' - t| ≤ (δ / (2 * |t' - t|)) * |t' - t| :=
                      mul_le_mul_of_nonneg_right (min_le_right _ _) hne.le
                  _ = δ / 2 := by field_simp
              rw [abs_le] at hdist
              exact ⟨by linarith [min_le_left (t - a) (b - t)],
                by linarith [min_le_right (t - a) (b - t)]⟩
            have hmid_sub := ht_sub t_mid hmid_mem
            have hconv_mid := le_coe_of_convex_epigraph hψ_conv
              (by rw [hψ_val t ht]; exact EReal.coe_ne_top _) ht'_top
              (sub_nonneg.mpr hlam_le) hlam_pos.le (by ring)
            dsimp only [smul_eq_mul] at hconv_mid
            rw [show (1 - lam) * t + lam * t' = t_mid from rfl,
              hψ_val t_mid hmid_mem, hψ_val t ht,
              ← EReal.coe_toReal ht'_top (hψ_bot t'), EReal.toReal_coe,
              EReal.coe_le_coe_iff] at hconv_mid
            simp only [EReal.toReal_coe] at hconv_mid
            rw [← EReal.coe_toReal ht'_top (hψ_bot t'), hψ_val t ht,
              innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
              ← EReal.coe_add, EReal.coe_le_coe_iff]
            have heq_m : t_mid - t = lam * (t' - t) := by ring
            rw [heq_m] at hmid_sub
            have hcomb : lam * (-saddleFun j φ t u + s * (t' - t)) ≤
                lam * (ψ t').toReal := by linarith
            exact le_of_mul_le_mul_left hcomb hlam_pos
      have ht_sub_h1 : t ∈ subdifferential (innerₗ ℝ) (fun r ↦ (h1 r : EReal)) s := by
        have hflip : (innerₗ ℝ).flip = innerₗ ℝ :=
          LinearMap.ext fun p ↦ LinearMap.ext fun q ↦ by simp [innerₗ_apply_apply]
        have hbiconj_s : fenchelConjugate (innerₗ ℝ).flip ψ s = (h1 s : EReal) := by
          rw [hflip]
          exact congr_fun hbiconj s
        have hs_sub' : s ∈ subdifferential (innerₗ ℝ).flip
            (fenchelConjugate (innerₗ ℝ) fun r ↦ (h1 r : EReal)) t := by
          rwa [hflip]
        exact (mem_subdifferential_fenchelConjugate_iff (innerₗ ℝ) hbiconj_s).mp hs_sub'
      have heq_fenchel := (mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ ℝ)).mp ht_sub_h1
      change (h1 s : EReal) + ψ t = ((innerₗ ℝ s t : ℝ) : EReal) at heq_fenchel
      rw [hψ_val t ht, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial,
        ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq_fenchel
      linarith
    rw [mem_subdifferential_coe_iff]
    intro x'
    nth_rw 1 [← insertCoord_dropCoord j x']
    rw [← insertCoord_sub, innerₗ_apply_apply, real_inner_comm, inner_insertCoord,
      real_inner_comm (dropCoord j x' - u) v]
    obtain ⟨hbdd', _, _⟩ :=
      saddleFun_bddBelow_and_attains j hφ hlin ht hy₁ hy₂ hc₁ hc₂ (dropCoord j x')
    have hlow₁ : saddleFun j φ t (dropCoord j x') ≤ φ x' - x' j * t := by
      rw [saddleFun_def]
      have h := csInf_le hbdd' ⟨x' j, rfl⟩
      simpa [insertCoord_dropCoord] using h
    have hlow₂ := hu (dropCoord j x')
    linarith

/-- Mean-value subgradient existence for concave functions on `(a, b)`. -/
theorem exists_mem_Icc_concave_mvt {ψ : ℝ → ℝ} {a b r₁ r₂ : ℝ} (hr₁ : a < r₁) (hr : r₁ < r₂)
    (hr₂ : r₂ < b) (hconv : ConvexOn ℝ (Set.Ioo a b) (fun t ↦ -ψ t)) :
    ∃ r ∈ Set.Icc r₁ r₂,
      ∀ t' ∈ Set.Ioo a b, -ψ r + (-(ψ r₂ - ψ r₁) / (r₂ - r₁)) * (t' - r) ≤ -ψ t' := by
  set s : ℝ := -(ψ r₂ - ψ r₁) / (r₂ - r₁)
  let Φ : ℝ → ℝ := fun t ↦ -ψ t - s * t
  have hΦ_conv : ConvexOn ℝ (Set.Ioo a b) Φ := by
    refine ⟨convex_Ioo a b, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
    have h1 := hconv.2 hx hy hα hβ hαβ
    dsimp only [Φ, smul_eq_mul] at h1 ⊢
    linarith
  have hΦ_cont : ContinuousOn Φ (Set.Ioo a b) := hΦ_conv.continuousOn isOpen_Ioo
  have hsub_icc : Set.Icc r₁ r₂ ⊆ Set.Ioo a b := fun t ht ↦
    ⟨lt_of_lt_of_le hr₁ ht.1, lt_of_le_of_lt ht.2 hr₂⟩
  obtain ⟨r, hr_mem, hr_min⟩ := isCompact_Icc.exists_isMinOn ⟨r₁, left_mem_Icc.mpr hr.le⟩
    (hΦ_cont.mono hsub_icc)
  have hΦ_eq : Φ r₁ = Φ r₂ := by
    dsimp only [Φ, s]
    have hne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr.ne'
    field_simp
    ring
  refine ⟨r, hr_mem, fun t' ht' ↦ ?_⟩
  have hmin_t' : Φ r ≤ Φ t' := by
    rcases lt_trichotomy t' r₁ with hlt | heq | hgt
    · have ht'_r₂ : 0 < r₂ - t' := by linarith
      set α : ℝ := (r₂ - r₁) / (r₂ - t')
      set β : ℝ := (r₁ - t') / (r₂ - t')
      have hα : 0 < α := div_pos (by linarith) ht'_r₂
      have hβ : 0 ≤ β := div_nonneg (by linarith) ht'_r₂.le
      have hαβ : α + β = 1 := by
        dsimp only [α, β]
        field_simp [ht'_r₂.ne']
        ring
      have hr₁_comb : α • t' + β • r₂ = r₁ := by
        dsimp only [smul_eq_mul, α, β]
        field_simp [ht'_r₂.ne']
        ring
      have hcv := hΦ_conv.2 ht' (hsub_icc ⟨hr.le, le_rfl⟩) hα.le hβ hαβ
      rw [hr₁_comb] at hcv
      have hr_le₁ : Φ r ≤ Φ r₁ := hr_min ⟨le_rfl, hr.le⟩
      rw [← hΦ_eq] at hcv
      have hmul : α * Φ r₁ ≤ α * Φ t' := by
        dsimp only [smul_eq_mul] at hcv
        have : α * Φ r₁ + β * Φ r₁ = Φ r₁ := by
          rw [← add_mul, hαβ, one_mul]
        linarith
      exact hr_le₁.trans (le_of_mul_le_mul_left hmul hα)
    · subst heq
      exact hr_min ⟨le_rfl, hr.le⟩
    · by_cases hle₂ : t' ≤ r₂
      · exact hr_min ⟨hgt.le, hle₂⟩
      · push Not at hle₂
        have ht'_r₁ : 0 < t' - r₁ := by linarith
        set α : ℝ := (t' - r₂) / (t' - r₁)
        set β : ℝ := (r₂ - r₁) / (t' - r₁)
        have hα : 0 ≤ α := div_nonneg (by linarith) ht'_r₁.le
        have hβ : 0 < β := div_pos (by linarith) ht'_r₁
        have hαβ : α + β = 1 := by
          dsimp only [α, β]
          field_simp [ht'_r₁.ne']
          ring
        have hr₂_comb : α • r₁ + β • t' = r₂ := by
          dsimp only [smul_eq_mul, α, β]
          field_simp [ht'_r₁.ne']
          ring
        have hcv := hΦ_conv.2 (hsub_icc ⟨le_rfl, hr.le⟩) ht' hα hβ.le hαβ
        rw [hr₂_comb] at hcv
        have hr_le₂ : Φ r ≤ Φ r₂ := hr_min ⟨hr.le, le_rfl⟩
        rw [hΦ_eq] at hcv
        have hmul : β * Φ r₂ ≤ β * Φ t' := by
          dsimp only [smul_eq_mul] at hcv
          have : α * Φ r₂ + β * Φ r₂ = Φ r₂ := by
            rw [← add_mul, hαβ, one_mul]
          linarith
        exact hr_le₂.trans (le_of_mul_le_mul_left hmul hβ)
  dsimp only [Φ] at hmin_t'
  linarith

end SaddleHelpers

end

end Papers.arxiv_2212_09954
