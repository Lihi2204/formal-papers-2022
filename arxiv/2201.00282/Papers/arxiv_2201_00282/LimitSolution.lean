module
/-
Source paper attribution (adapted work):
- Source: Carla V. Valencia-Negrete, "Approximate solutions for Dorodnitzyn's gaseous boundary
  layer limit formula", arXiv:2201.00282 (v1), https://arxiv.org/abs/2201.00282v1
- Copyright: Copyright © 2022 Carla V. Valencia-Negrete.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer: The source work is licensed "as-is" without warranties of any kind (see Section 5,
  Disclaimer of Warranties and Limitation of Liability, of CC BY 4.0).
- Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the source
  preprint; nothing in this formalization implies endorsement by the original author or licensor.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2201_00282.Domain
public import Papers.arxiv_2201_00282.Series

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IntervalIntegral.Inverse

/-!
# Limit ODE Equivalence, Separation Potential, and Asymptotic Expansions

Formalizes the equivalence between `f(u) u'' = (f ∘ u)' u'` and `u' = c f(u)`, the enthalpy
separation potential `Φ` and sharp global existence threshold `δ c < Φ(√(2 i₀))`, and the Taylor
expansions of the normalized boundary-layer limit solution in Carla V. Valencia-Negrete,
*Approximate solutions for Dorodnitzyn's gaseous boundary layer limit formula*
(`arXiv:2201.00282v1`).

## Main declarations

* `Papers.arxiv_2201_00282.SatisfiesSecondOrderSliceRelation`,
  `Papers.arxiv_2201_00282.SatisfiesFirstOrderSliceODE`,
  `Papers.arxiv_2201_00282.satisfiesSecondOrderSliceRelation_iff_firstOrderSliceODE`,
  `Papers.arxiv_2201_00282.SatisfiesSecondOrderRelation2D`,
  `Papers.arxiv_2201_00282.SatisfiesFirstOrderODE2D`,
  `Papers.arxiv_2201_00282.satisfiesSecondOrderRelation2D_iff_firstOrderODE2D`:
  equivalences between the second-order relation and first-order ODE on 1D fibers and `s(D)`.
* `Papers.arxiv_2201_00282.enthalpyPotential`, `Papers.arxiv_2201_00282.enthalpyCapacity`,
  `Papers.arxiv_2201_00282.IsNormalizedLimitODESolution`,
  `Papers.arxiv_2201_00282.eqOn_of_isNormalizedLimitODESolution`,
  `Papers.arxiv_2201_00282.exists_isNormalizedLimitODESolution_iff`,
  `Papers.arxiv_2201_00282.not_exists_isNormalizedLimitODESolution_of_le`,
  `Papers.arxiv_2201_00282.normalizedLimitSolution`,
  `Papers.arxiv_2201_00282.contDiffOn_normalizedLimitSolution`,
  `Papers.arxiv_2201_00282.satisfiesSecondOrderSliceRelation_normalizedLimitSolution`:
  separation potential, capacity, uniqueness, sharp threshold, and `C^∞` canonical solution.
* `Papers.arxiv_2201_00282.limitCubicApprox`, `Papers.arxiv_2201_00282.limitQuinticApprox`,
  `Papers.arxiv_2201_00282.isBigO_sub_limitCubicApprox_nhdsWithin`,
  `Papers.arxiv_2201_00282.isLittleO_sub_limitCubicApprox_nhdsWithin`,
  `Papers.arxiv_2201_00282.isBigO_sub_limitQuinticApprox_nhdsWithin`,
  `Papers.arxiv_2201_00282.isLittleO_sub_limitQuinticApprox_nhdsWithin`,
  `Papers.arxiv_2201_00282.isLittleO_normalizedLimitSolution_sub_limitQuinticApprox`,
  `Papers.arxiv_2201_00282.literalTheo1Approx`,
  `Papers.arxiv_2201_00282.not_isLittleO_sub_literalTheo1Approx_pow_five`,
  `Papers.arxiv_2201_00282.exists_convex_parabolic_dorodnitzyn_boundary_layer_witness`:
  cubic/quintic asymptotics, literal quartic counterexample, and joint domain witness.

## Source correspondence

* Section 2, Lemma 1 (`template.tex:175-215`, Eqs. 1–2):
  `Papers.arxiv_2201_00282.satisfiesSecondOrderSliceRelation_iff_firstOrderSliceODE`,
  `Papers.arxiv_2201_00282.satisfiesSecondOrderRelation2D_iff_firstOrderODE2D`.
* Section 3, Theorem 1 (`template.tex:282-317`, Eq. 4):
  `Papers.arxiv_2201_00282.eqOn_of_isNormalizedLimitODESolution`,
  `Papers.arxiv_2201_00282.exists_isNormalizedLimitODESolution_iff`,
  `Papers.arxiv_2201_00282.normalizedLimitSolution`,
  `Papers.arxiv_2201_00282.isLittleO_sub_limitQuinticApprox_nhdsWithin`.

## Formalization notes

* **Global existence threshold** (Theorem 1, `template.tex:282-288`):
  `∫₀^{u(z)} (1 - v²/(2 i₀))^(6/25) dv = δ c z` has a `C¹` sub-enthalpy solution on `[0, 1]` iff
  `δ c < enthalpyCapacity i₀`.
* **Asymptotic polynomial** (Theorem 1, `template.tex:285-286, 313-315`): the Maclaurin
  series around `z = 0` is `δ c z + (2/25)(δ c)³/(2 i₀) z³ + (117/3125)(δ c)⁵/(2 i₀)² z⁵ + O(z⁷)`,
  whereas the printed quartic formula omits the `z³` term and differs at order `z³` with limit
  `(δ c)³ / (25 i₀) ≠ 0` as `z → 0⁺`.
-/

@[expose] public section

open Filter MeasureTheory Set Asymptotics
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2201_00282

/-! ### 1. Second-Order Relation and First-Order Limit ODE -/

section FirstOrderReduction

/-- Second-order vertical-slice differential relation
`f(u(s)) * u''(s) = (f ∘ u)'(s) * u'(s)` with `f = enthalpyFactor i₀`. -/
def SatisfiesSecondOrderSliceRelation (i₀ : ℝ) (u : ℝ → ℝ) (s : ℝ) : Prop :=
  enthalpyFactor i₀ (u s) * iteratedDeriv 2 u s =
    deriv (enthalpyFactor i₀ ∘ u) s * deriv u s

theorem satisfiesSecondOrderSliceRelation_def (i₀ : ℝ) (u : ℝ → ℝ) (s : ℝ) :
    SatisfiesSecondOrderSliceRelation i₀ u s =
      (enthalpyFactor i₀ (u s) * iteratedDeriv 2 u s =
        deriv (enthalpyFactor i₀ ∘ u) s * deriv u s) := rfl

/-- First-order vertical-slice limit ODE `u'(s) = c * enthalpyFactor i₀ (u s)`. -/
def SatisfiesFirstOrderSliceODE (i₀ c : ℝ) (u : ℝ → ℝ) (s : ℝ) : Prop :=
  deriv u s = c * enthalpyFactor i₀ (u s)

theorem satisfiesFirstOrderSliceODE_def (i₀ c : ℝ) (u : ℝ → ℝ) (s : ℝ) :
    SatisfiesFirstOrderSliceODE i₀ c u s = (deriv u s = c * enthalpyFactor i₀ (u s)) := rfl

/-- Second-order planar differential relation
`f(u(q)) * ∂²u/∂s²(q) = ∂(f ∘ u)/∂s(q) * ∂u/∂s(q)` in Dorodnitzyn coordinates. -/
def SatisfiesSecondOrderRelation2D (i₀ : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  enthalpyFactor i₀ (u q) * partialSnd (partialSnd u) q =
    partialSnd (fun r ↦ enthalpyFactor i₀ (u r)) q * partialSnd u q

theorem satisfiesSecondOrderRelation2D_def (i₀ : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    SatisfiesSecondOrderRelation2D i₀ u q =
      (enthalpyFactor i₀ (u q) * partialSnd (partialSnd u) q =
        partialSnd (fun r ↦ enthalpyFactor i₀ (u r)) q * partialSnd u q) := rfl

/-- First-order planar limit ODE `∂u/∂s(q) = c * enthalpyFactor i₀ (u q)` in Dorodnitzyn
coordinates. -/
def SatisfiesFirstOrderODE2D (i₀ c : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  partialSnd u q = c * enthalpyFactor i₀ (u q)

theorem satisfiesFirstOrderODE2D_def (i₀ c : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    SatisfiesFirstOrderODE2D i₀ c u q = (partialSnd u q = c * enthalpyFactor i₀ (u q)) := rfl

/-- Along a vertical slice solving `SatisfiesFirstOrderSliceODE i₀ c u s` with `0 < c`, `0 < i₀`,
and `(u s)^2 < 2 * i₀`, the derivative `deriv u s` is strictly positive. -/
theorem deriv_pos_of_satisfiesFirstOrderSliceODE {i₀ c : ℝ} (hc : 0 < c) (hi₀ : 0 < i₀)
    {u : ℝ → ℝ} {s : ℝ} (hu_sub : (u s) ^ 2 < 2 * i₀)
    (hode : SatisfiesFirstOrderSliceODE i₀ c u s) : 0 < deriv u s := by
  rw [satisfiesFirstOrderSliceODE_def] at hode
  rw [hode]
  exact mul_pos hc (enthalpyFactor_pos hi₀ hu_sub)

/-- On an open interval `(0, δ)` where `u` is `C²`, satisfies `(u s)^2 < 2 * i₀`, `u(s) → 0` as
`s → 0⁺`, and `u'(s) → c` as `s → 0⁺`, `SatisfiesSecondOrderSliceRelation i₀ u` holds on `(0, δ)`
if and only if `SatisfiesFirstOrderSliceODE i₀ c u` holds on `(0, δ)`. -/
theorem satisfiesSecondOrderSliceRelation_iff_firstOrderSliceODE {δ i₀ c : ℝ}
    (hδ : 0 < δ) (hi₀ : 0 < i₀) {u : ℝ → ℝ} (hu_cd : ContDiffOn ℝ 2 u (Set.Ioo 0 δ))
    (hu_sub : ∀ s ∈ Set.Ioo 0 δ, (u s) ^ 2 < 2 * i₀)
    (hu_lim : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hdu_lim : Tendsto (deriv u) (𝓝[>] 0) (𝓝 c)) :
    (∀ s ∈ Set.Ioo 0 δ, SatisfiesSecondOrderSliceRelation i₀ u s) ↔
      (∀ s ∈ Set.Ioo 0 δ, SatisfiesFirstOrderSliceODE i₀ c u s) := by
  have hdu_cd : ContDiffOn ℝ 1 (deriv u) (Set.Ioo 0 δ) :=
    hu_cd.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hf_cd : ContDiffOn ℝ 2 (enthalpyFactor i₀ ∘ u) (Set.Ioo 0 δ) := fun s hs ↦
    (contDiffAt_enthalpyFactor hi₀ (hu_sub s hs)).comp_contDiffWithinAt s (hu_cd s hs)
  have hdu_diff : ∀ s ∈ Set.Ioo 0 δ, DifferentiableAt ℝ (deriv u) s := fun s hs ↦
    (hdu_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt one_ne_zero
  have hf_diff : ∀ s ∈ Set.Ioo 0 δ, DifferentiableAt ℝ (enthalpyFactor i₀ ∘ u) s := fun s hs ↦
    (hf_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
  constructor
  · intro hrel
    let q : ℝ → ℝ := fun s ↦ deriv u s / enthalpyFactor i₀ (u s)
    have hq_deriv : ∀ s ∈ Set.Ioo 0 δ, HasDerivAt q 0 s := fun s hs ↦ by
      have hfpos : enthalpyFactor i₀ (u s) ≠ 0 := (enthalpyFactor_pos hi₀ (hu_sub s hs)).ne'
      have hdiv := (hdu_diff s hs).hasDerivAt.div (hf_diff s hs).hasDerivAt hfpos
      have hnum : deriv (deriv u) s * enthalpyFactor i₀ (u s) -
          deriv u s * deriv (enthalpyFactor i₀ ∘ u) s = 0 := by
        have hrel_s := hrel s hs
        rw [satisfiesSecondOrderSliceRelation_def, iteratedDeriv_succ, iteratedDeriv_one] at hrel_s
        linarith
      have hdiv' : HasDerivAt (fun t ↦ deriv u t / enthalpyFactor i₀ (u t))
          ((deriv (deriv u) s * enthalpyFactor i₀ (u s) -
            deriv u s * deriv (enthalpyFactor i₀ ∘ u) s) / enthalpyFactor i₀ (u s) ^ 2) s := hdiv
      rw [hnum, zero_div] at hdiv'
      exact hdiv'
    have hq_diffOn : DifferentiableOn ℝ q (Set.Ioo 0 δ) := fun s hs ↦
      (hq_deriv s hs).differentiableAt.differentiableWithinAt
    have hq_lim : Tendsto q (𝓝[>] 0) (𝓝 c) := by
      have hf_lim : Tendsto (fun s ↦ enthalpyFactor i₀ (u s)) (𝓝[>] 0) (𝓝 1) := by
        have hcont : ContinuousAt (enthalpyFactor i₀) 0 :=
          (contDiffAt_enthalpyFactor (n := 1) hi₀
            (by simpa using mul_pos zero_lt_two hi₀)).continuousAt
        have ht := hcont.tendsto.comp hu_lim
        simpa [Function.comp_def, enthalpyFactor_zero i₀] using ht
      simpa only [Pi.div_def, q, div_one] using hdu_lim.div hf_lim one_ne_zero
    have hq_const : ∀ s ∈ Set.Ioo 0 δ, q s = c := fun s hs ↦ by
      have hconst : ∀ t ∈ Set.Ioo 0 δ, q t = q s := fun t ht ↦
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hq_diffOn
          (fun r hr ↦ (hq_deriv r hr).deriv) ht hs
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hδ] with t ht; exact (hconst t ht).symm)) hq_lim
    intro s hs
    rw [satisfiesFirstOrderSliceODE_def]
    exact (div_eq_iff (enthalpyFactor_pos hi₀ (hu_sub s hs)).ne').mp (hq_const s hs)
  · intro hode s hs
    rw [satisfiesSecondOrderSliceRelation_def]
    have hderiv_eq : deriv (deriv u) s = deriv (fun t ↦ c * enthalpyFactor i₀ (u t)) s :=
      Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht; exact hode t ht)
    have hmul : deriv (fun t ↦ c * enthalpyFactor i₀ (u t)) s =
        c * deriv (enthalpyFactor i₀ ∘ u) s := deriv_const_mul c (hf_diff s hs)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq, hmul, hode s hs]
    ring

/-- On the Dorodnitzyn image domain `dorodnitzynMap c₁ U i₀ ρ '' planarDomain L h` for a positive
continuous upper profile `h` on `(0, L)` and positive `C²` density `ρ` on `W`, if `u` has `C²`
pullback on `planarDomain L h` and satisfies `(u q)^2 < 2 * i₀`, `u(ℓ, s) → 0`, and
`∂u/∂s(ℓ, s) → c` as `s → 0⁺`, then `SatisfiesSecondOrderRelation2D i₀ u` holds on the image
domain if and only if `SatisfiesFirstOrderODE2D i₀ c u` holds on the image domain. -/
theorem satisfiesSecondOrderRelation2D_iff_firstOrderODE2D {c₁ U i₀ L c : ℝ}
    {ρ : ℝ × ℝ → ℝ} {h : ℝ → ℝ} {W : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hc₁ : 0 < c₁) (hi₀ : 0 < i₀) (hU : U ^ 2 < 2 * i₀)
    (hh_cont : ContinuousOn h (Set.Ioo 0 L)) (hh_pos : ∀ x ∈ Set.Ioo 0 L, 0 < h x)
    (hW : IsOpen W) (hW_seg : ∀ p ∈ W, {p.1} ×ˢ Set.uIcc 0 p.2 ⊆ W)
    (hW_dom : ∀ x ∈ Set.Ioo 0 L, {x} ×ˢ Set.Icc 0 (h x) ⊆ W)
    (hρ : ContDiffOn ℝ 2 ρ W) (hρ_pos : ∀ p ∈ W, 0 < ρ p)
    (hu_pull : ContDiffOn ℝ 2 (u ∘ dorodnitzynMap c₁ U i₀ ρ) (planarDomain L h))
    (hu_sub : ∀ q ∈ dorodnitzynMap c₁ U i₀ ρ '' planarDomain L h, (u q) ^ 2 < 2 * i₀)
    (hu_lim : ∀ ℓ ∈ Set.Ioo 0 (enthalpyScale c₁ U i₀ * L),
      Tendsto (fun s ↦ u (ℓ, s)) (𝓝[>] 0) (𝓝 0))
    (hdu_lim : ∀ ℓ ∈ Set.Ioo 0 (enthalpyScale c₁ U i₀ * L),
      Tendsto (fun s ↦ partialSnd u (ℓ, s)) (𝓝[>] 0) (𝓝 c)) :
    (∀ q ∈ dorodnitzynMap c₁ U i₀ ρ '' planarDomain L h,
        SatisfiesSecondOrderRelation2D i₀ u q) ↔
      (∀ q ∈ dorodnitzynMap c₁ U i₀ ρ '' planarDomain L h,
        SatisfiesFirstOrderODE2D i₀ c u q) := by
  have hκ : 0 < enthalpyScale c₁ U i₀ := enthalpyScale_pos hc₁ hi₀ hU
  have hρ1 : ContDiffOn ℝ 1 ρ W := hρ.of_le (by norm_num)
  let ψ := dorodnitzynDiffeomorph hh_cont hh_pos hc₁ hi₀ hU hW hW_seg hW_dom hρ1 hρ_pos
  have himg := dorodnitzynMap_image_planarDomain hc₁ hi₀ hU hh_pos hW_dom hρ1.continuousOn hρ_pos
  have hψ_symm := contDiffOn_dorodnitzynDiffeomorph_symm
    hh_cont hh_pos hc₁ hi₀ hU hW hW_seg hW_dom hρ1 hρ_pos hρ
  have hu_cd_on : ContDiffOn ℝ 2 u (dorodnitzynImageDomain c₁ U i₀ L ρ h) := by
    refine (hu_pull.comp hψ_symm (fun q hq ↦
      ψ.map_target (dorodnitzynDiffeomorph_target .. ▸ hq))).congr fun q hq ↦ ?_
    have hinv : dorodnitzynMap c₁ U i₀ ρ (ψ.symm q) = q := by
      simpa only [ψ, dorodnitzynDiffeomorph_apply] using
        ψ.right_inv ((dorodnitzynDiffeomorph_target ..).symm ▸ hq)
    exact congrArg u hinv.symm
  rw [himg] at hu_sub ⊢
  have hslice_equiv :
      ∀ ℓ ∈ Set.Ioo 0 (enthalpyScale c₁ U i₀ * L),
        (∀ s ∈ Set.Ioo 0 (dorodnitzynUpperBoundary ρ h (ℓ / enthalpyScale c₁ U i₀)),
          SatisfiesSecondOrderSliceRelation i₀ (fun t ↦ u (ℓ, t)) s) ↔
        (∀ s ∈ Set.Ioo 0 (dorodnitzynUpperBoundary ρ h (ℓ / enthalpyScale c₁ U i₀)),
          SatisfiesFirstOrderSliceODE i₀ c (fun t ↦ u (ℓ, t)) s) := fun ℓ hℓ ↦ by
    set δℓ := dorodnitzynUpperBoundary ρ h (ℓ / enthalpyScale c₁ U i₀)
    have hx_mem : ℓ / enthalpyScale c₁ U i₀ ∈ Set.Ioo 0 L :=
      ⟨div_pos hℓ.1 hκ, (div_lt_iff₀ hκ).mpr (by linarith [hℓ.2])⟩
    have hδ_pos : 0 < δℓ := dorodnitzynUpperBoundary_pos (hh_pos _ hx_mem)
      (hρ1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ hW_dom _ hx_mem ⟨rfl, hy⟩)
      (fun y hy ↦ hρ_pos _ (hW_dom _ hx_mem ⟨rfl, hy⟩))
    have hmaps_slice : Set.MapsTo (fun s : ℝ ↦ (ℓ, s)) (Set.Ioo 0 δℓ)
        (dorodnitzynImageDomain c₁ U i₀ L ρ h) := fun s hs ↦
      (mem_dorodnitzynImageDomain).mpr ⟨hℓ.1, hℓ.2, hs.1, hs.2⟩
    exact satisfiesSecondOrderSliceRelation_iff_firstOrderSliceODE hδ_pos hi₀
      (hu_cd_on.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmaps_slice)
      (fun s hs ↦ hu_sub (ℓ, s) (hmaps_slice hs)) (hu_lim ℓ hℓ)
      (by simpa only [partialSnd_def] using hdu_lim ℓ hℓ)
  have h2nd_eq : ∀ {ℓ s : ℝ}, (ℓ, s) ∈ dorodnitzynImageDomain c₁ U i₀ L ρ h →
      partialSnd (partialSnd u) (ℓ, s) = iteratedDeriv 2 (fun t ↦ u (ℓ, t)) s := fun {ℓ s} hq ↦ by
    have hev : (fun t ↦ partialSnd u (ℓ, t)) =ᶠ[𝓝 s] deriv (fun t ↦ u (ℓ, t)) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (ψ.open_target.mem_nhds hq)] with t _
      rw [partialSnd_def]
    rw [iteratedDeriv_succ, iteratedDeriv_one, partialSnd_def]
    exact hev.deriv_eq
  have hrel_bridge :
      (∀ q ∈ dorodnitzynImageDomain c₁ U i₀ L ρ h, SatisfiesSecondOrderRelation2D i₀ u q) ↔
      (∀ ℓ ∈ Set.Ioo 0 (enthalpyScale c₁ U i₀ * L),
        ∀ s ∈ Set.Ioo 0 (dorodnitzynUpperBoundary ρ h (ℓ / enthalpyScale c₁ U i₀)),
          SatisfiesSecondOrderSliceRelation i₀ (fun t ↦ u (ℓ, t)) s) :=
    ⟨fun h2D ℓ hℓ s hs ↦ by
      have hq : (ℓ, s) ∈ dorodnitzynImageDomain c₁ U i₀ L ρ h :=
        (mem_dorodnitzynImageDomain).mpr ⟨hℓ.1, hℓ.2, hs.1, hs.2⟩
      have hq2 := h2D (ℓ, s) hq
      rwa [satisfiesSecondOrderRelation2D_def, h2nd_eq hq] at hq2,
    fun h1D ⟨ℓ, s⟩ hq ↦ by
      have hqm := (mem_dorodnitzynImageDomain).mp hq
      have hs1 := h1D ℓ ⟨hqm.1, hqm.2.1⟩ s ⟨hqm.2.2.1, hqm.2.2.2⟩
      rwa [satisfiesSecondOrderSliceRelation_def, ← h2nd_eq hq] at hs1⟩
  have hode_bridge :
      (∀ q ∈ dorodnitzynImageDomain c₁ U i₀ L ρ h, SatisfiesFirstOrderODE2D i₀ c u q) ↔
      (∀ ℓ ∈ Set.Ioo 0 (enthalpyScale c₁ U i₀ * L),
        ∀ s ∈ Set.Ioo 0 (dorodnitzynUpperBoundary ρ h (ℓ / enthalpyScale c₁ U i₀)),
          SatisfiesFirstOrderSliceODE i₀ c (fun t ↦ u (ℓ, t)) s) :=
    ⟨fun h2D ℓ hℓ s hs ↦ by
      have hq : (ℓ, s) ∈ dorodnitzynImageDomain c₁ U i₀ L ρ h :=
        (mem_dorodnitzynImageDomain).mpr ⟨hℓ.1, hℓ.2, hs.1, hs.2⟩
      simpa only [satisfiesFirstOrderSliceODE_def, satisfiesFirstOrderODE2D_def, partialSnd_def]
        using h2D (ℓ, s) hq,
    fun h1D ⟨ℓ, s⟩ hq ↦ by
      rw [mem_dorodnitzynImageDomain] at hq
      simpa only [satisfiesFirstOrderSliceODE_def, satisfiesFirstOrderODE2D_def, partialSnd_def]
        using h1D ℓ ⟨hq.1, hq.2.1⟩ s ⟨hq.2.2.1, hq.2.2.2⟩⟩
  exact hrel_bridge.trans ((forall₂_congr hslice_equiv).trans hode_bridge.symm)

end FirstOrderReduction

/-! ### 2. Separation Potential, Capacity, and Global Solution Theory -/

section SeparationPotential

/-- Separation-of-variables enthalpy potential
`Φ(u) = ∫₀^u (1 - v² / (2 i₀))^(6/25) dv`, the antiderivative of `1 / enthalpyFactor i₀`. -/
noncomputable def enthalpyPotential (i₀ u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..u, (1 - v ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25)

theorem enthalpyPotential_def (i₀ u : ℝ) :
    enthalpyPotential i₀ u =
      ∫ v in (0 : ℝ)..u, (1 - v ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25) := rfl

@[simp, grind =]
theorem enthalpyPotential_zero (i₀ : ℝ) : enthalpyPotential i₀ 0 = 0 := by
  simp [enthalpyPotential_def]

/-- Total enthalpy capacity `Φ(√(2 i₀))` achievable before the separation integrand vanishes. -/
noncomputable def enthalpyCapacity (i₀ : ℝ) : ℝ :=
  enthalpyPotential i₀ (Real.sqrt (2 * i₀))

theorem enthalpyCapacity_def (i₀ : ℝ) :
    enthalpyCapacity i₀ = enthalpyPotential i₀ (Real.sqrt (2 * i₀)) := rfl

private lemma sq_lt_of_mem_Ioo_sqrt {i₀ u : ℝ} (hi₀ : 0 < i₀)
    (hu : u ∈ Set.Ioo (-Real.sqrt (2 * i₀)) (Real.sqrt (2 * i₀))) : u ^ 2 < 2 * i₀ := by
  have hsq := pow_lt_pow_left₀ (abs_lt.mpr hu) (abs_nonneg u) two_ne_zero
  rwa [sq_abs, Real.sq_sqrt (by positivity)] at hsq

private lemma mem_Ioo_sqrt_of_sq_lt {i₀ u : ℝ} (hu : u ^ 2 < 2 * i₀) :
    u ∈ Set.Ioo (-Real.sqrt (2 * i₀)) (Real.sqrt (2 * i₀)) := by
  apply abs_lt.mp; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg u) hu

private lemma mem_Icc_sqrt_of_sq_le {i₀ u : ℝ} (hu : u ^ 2 ≤ 2 * i₀) :
    u ∈ Set.Icc (-Real.sqrt (2 * i₀)) (Real.sqrt (2 * i₀)) := by
  apply abs_le.mp; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hu

private lemma one_sub_sq_div_nonneg {i₀ v : ℝ} (hi₀ : 0 < i₀) (hv : v ^ 2 ≤ 2 * i₀) :
    0 ≤ 1 - v ^ 2 / (2 * i₀) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hv)

private lemma one_sub_sq_div_pos {i₀ v : ℝ} (hi₀ : 0 < i₀) (hv : v ^ 2 < 2 * i₀) :
    0 < 1 - v ^ 2 / (2 * i₀) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hv)

private lemma continuous_potentialIntegrand (i₀ : ℝ) :
    Continuous (fun v : ℝ ↦ (1 - v ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25)) :=
  (continuous_const.sub ((continuous_pow 2).div_const (2 * i₀))).rpow_const
    (fun _ ↦ Or.inr (by norm_num))

/-- The separation potential `enthalpyPotential i₀` has derivative `(1 - u²/(2 i₀))^(6/25)` at
every `u : ℝ`. -/
theorem hasDerivAt_enthalpyPotential (i₀ u : ℝ) :
    HasDerivAt (enthalpyPotential i₀) ((1 - u ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25)) u :=
  ((continuous_potentialIntegrand i₀).integral_hasStrictDerivAt 0 u).hasDerivAt

/-- On `u^2 < 2 * i₀` (`0 < i₀`), the derivative of `enthalpyPotential i₀` equals
`1 / enthalpyFactor i₀ u`. -/
theorem hasDerivAt_enthalpyPotential_eq_inv {i₀ u : ℝ} (hi₀ : 0 < i₀) (hu : u ^ 2 < 2 * i₀) :
    HasDerivAt (enthalpyPotential i₀) (1 / enthalpyFactor i₀ u) u := by
  have heq : 1 / enthalpyFactor i₀ u = (1 - u ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25) := by
    rw [enthalpyFactor_eq_one_div_rpow hi₀ hu, one_div_one_div]
  simpa only [heq] using hasDerivAt_enthalpyPotential i₀ u

/-- Continuity of `enthalpyPotential i₀` everywhere on `ℝ`. -/
theorem continuous_enthalpyPotential (i₀ : ℝ) : Continuous (enthalpyPotential i₀) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_enthalpyPotential i₀ u).continuousAt

/-- Smoothness (`ContDiffOn ℝ n`) of `enthalpyPotential i₀` on `(-√(2 i₀), √(2 i₀))` for every
smoothness order `n : ℕ∞`. -/
theorem contDiffOn_enthalpyPotential {n : ℕ∞} {i₀ : ℝ} (hi₀ : 0 < i₀) :
    ContDiffOn ℝ n (enthalpyPotential i₀)
      (Set.Ioo (-Real.sqrt (2 * i₀)) (Real.sqrt (2 * i₀))) := by
  rw [isOpen_Ioo.contDiffOn_iff]
  intro u hu
  have hne : 1 - u ^ 2 / (2 * i₀) ≠ 0 :=
    (one_sub_sq_div_pos hi₀ (sq_lt_of_mem_Ioo_sqrt hi₀ hu)).ne'
  have hnat : ∀ m : ℕ, ContDiffAt ℝ m (enthalpyPotential i₀) u := fun m ↦ by
    induction m with
    | zero => exact (contDiff_zero.mpr (continuous_enthalpyPotential i₀)).contDiffAt
    | succ k _ =>
      rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨fun v ↦ ((1 - v ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25)) • ContinuousLinearMap.id ℝ ℝ,
        ⟨Set.univ, Filter.univ_mem, fun v _ ↦ ?_⟩, ?_⟩
      · convert (hasDerivAt_enthalpyPotential i₀ v).hasFDerivAt using 1; ext; simp
      · have hbase' : ContDiffAt ℝ k (fun v : ℝ ↦ 1 - v ^ 2 / (2 * i₀)) u :=
          contDiffAt_const.sub ((contDiffAt_id.pow 2).div_const (2 * i₀))
        exact (hbase'.rpow_const_of_ne hne).smul contDiffAt_const
  induction n using ENat.nat_induction with
  | zero => exact hnat 0
  | succ m _ => exact hnat (m + 1)
  | top _ => rw [contDiffAt_infty]; exact hnat

/-- `enthalpyPotential i₀` is strictly increasing on `[-√(2 i₀), √(2 i₀)]`. -/
theorem strictMonoOn_enthalpyPotential {i₀ : ℝ} (hi₀ : 0 < i₀) :
    StrictMonoOn (enthalpyPotential i₀)
      (Set.Icc (-Real.sqrt (2 * i₀)) (Real.sqrt (2 * i₀))) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (continuous_enthalpyPotential i₀).continuousOn
    (fun u _ ↦ (hasDerivAt_enthalpyPotential i₀ u).hasDerivWithinAt) ?_
  rw [interior_Icc]
  exact fun u hu ↦ Real.rpow_pos_of_pos (one_sub_sq_div_pos hi₀ (sq_lt_of_mem_Ioo_sqrt hi₀ hu)) _

/-- Lower bound `enthalpyPotential i₀ u ≥ u - u³ / (6 i₀)` for `0 ≤ u ≤ √(2 i₀)`. -/
theorem sub_cube_div_le_enthalpyPotential {i₀ u : ℝ} (hi₀ : 0 < i₀) (hu0 : 0 ≤ u)
    (hu_le : u ≤ Real.sqrt (2 * i₀)) : u - u ^ 3 / (6 * i₀) ≤ enthalpyPotential i₀ u := by
  rw [enthalpyPotential_def]
  have hmono : (∫ v in (0 : ℝ)..u, (1 - v ^ 2 / (2 * i₀))) ≤
      ∫ v in (0 : ℝ)..u, (1 - v ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25) := by
    refine intervalIntegral.integral_mono_on hu0
      ((continuous_const.sub ((continuous_pow 2).div_const (2 * i₀))).intervalIntegrable 0 u)
      ((continuous_potentialIntegrand i₀).intervalIntegrable 0 u) fun v hv ↦ ?_
    have hv_sq : v ^ 2 ≤ 2 * i₀ := by
      have habs : |v| ≤ Real.sqrt (2 * i₀) := by rw [abs_of_nonneg hv.1]; exact hv.2.trans hu_le
      have hsq := pow_le_pow_left₀ (abs_nonneg v) habs 2
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at hsq
    have hdiv : 0 ≤ v ^ 2 / (2 * i₀) := by positivity
    exact Real.self_le_rpow_of_le_one (one_sub_sq_div_nonneg hi₀ hv_sq) (by linarith) (by norm_num)
  have heval : (∫ v in (0 : ℝ)..u, (1 - v ^ 2 / (2 * i₀))) = u - u ^ 3 / (6 * i₀) := by
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt (fun t : ℝ ↦ t - t ^ 3 / (6 * i₀)) (1 - v ^ 2 / (2 * i₀)) v := fun v _ ↦ by
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / (6 * i₀)) ((3 * v ^ 2) / (6 * i₀)) v := by
        simpa using (hasDerivAt_pow 3 v).div_const (6 * i₀)
      have hsub := (hasDerivAt_id v).fun_sub h2
      rw [show 1 - 3 * v ^ 2 / (6 * i₀) = 1 - v ^ 2 / (2 * i₀) by
        field_simp [hi₀.ne']; ring] at hsub
      exact hsub
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub ((continuous_pow 2).div_const (2 * i₀))).intervalIntegrable 0 u)
  exact heval ▸ hmono

/-- Strict positivity of `enthalpyCapacity i₀` for `0 < i₀`. -/
theorem enthalpyCapacity_pos {i₀ : ℝ} (hi₀ : 0 < i₀) : 0 < enthalpyCapacity i₀ := by
  rw [enthalpyCapacity_def, ← enthalpyPotential_zero i₀]
  have hsqrt : 0 < Real.sqrt (2 * i₀) := Real.sqrt_pos.mpr (by positivity)
  exact strictMonoOn_enthalpyPotential hi₀
    ⟨neg_nonpos.mpr hsqrt.le, hsqrt.le⟩ ⟨(neg_lt_self hsqrt).le, le_rfl⟩ hsqrt

/-- Explicit algebraic lower bound `(2 / 3) * √(2 i₀) ≤ enthalpyCapacity i₀` for `0 < i₀`. -/
theorem two_thirds_sqrt_le_enthalpyCapacity {i₀ : ℝ} (hi₀ : 0 < i₀) :
    (2 / 3 : ℝ) * Real.sqrt (2 * i₀) ≤ enthalpyCapacity i₀ := by
  rw [enthalpyCapacity_def]
  set r : ℝ := Real.sqrt (2 * i₀)
  have hle := sub_cube_div_le_enthalpyPotential hi₀ (Real.sqrt_nonneg _) le_rfl
  have hid : r - r ^ 3 / (6 * i₀) = (2 / 3 : ℝ) * r := by
    rw [show r ^ 3 = r * r ^ 2 by ring, Real.sq_sqrt (by positivity)]
    field_simp [hi₀.ne']; ring
  rwa [hid] at hle

/-- Normalized boundary-layer limit ODE solution predicate on `[0, 1]`. -/
def IsNormalizedLimitODESolution (i₀ δ c : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Icc 0 1) ∧ u 0 = 0 ∧
    (∀ z ∈ Set.Icc 0 1, (u z) ^ 2 < 2 * i₀) ∧
    (∀ z ∈ Set.Icc 0 1, HasDerivWithinAt u (δ * c * enthalpyFactor i₀ (u z)) (Set.Icc 0 1) z)

theorem isNormalizedLimitODESolution_def (i₀ δ c : ℝ) (u : ℝ → ℝ) :
    IsNormalizedLimitODESolution i₀ δ c u =
      (ContinuousOn u (Set.Icc 0 1) ∧ u 0 = 0 ∧
        (∀ z ∈ Set.Icc 0 1, (u z) ^ 2 < 2 * i₀) ∧
        (∀ z ∈ Set.Icc 0 1, HasDerivWithinAt u (δ * c * enthalpyFactor i₀ (u z))
          (Set.Icc 0 1) z)) := rfl

@[simp, grind =]
theorem isNormalizedLimitODESolution_iff {i₀ δ c : ℝ} {u : ℝ → ℝ} :
    IsNormalizedLimitODESolution i₀ δ c u ↔
      ContinuousOn u (Set.Icc 0 1) ∧ u 0 = 0 ∧
        (∀ z ∈ Set.Icc 0 1, (u z) ^ 2 < 2 * i₀) ∧
        (∀ z ∈ Set.Icc 0 1, HasDerivWithinAt u (δ * c * enthalpyFactor i₀ (u z))
          (Set.Icc 0 1) z) := Iff.rfl

/-- Separation-of-variables identity: every solution `u` of `IsNormalizedLimitODESolution i₀ δ c u`
(`0 < i₀`) satisfies `enthalpyPotential i₀ (u z) = δ * c * z` for all `z ∈ [0, 1]`. -/
theorem enthalpyPotential_eq_of_isNormalizedLimitODESolution {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    {u : ℝ → ℝ} (hu : IsNormalizedLimitODESolution i₀ δ c u) :
    ∀ z ∈ Set.Icc (0 : ℝ) 1, enthalpyPotential i₀ (u z) = δ * c * z := by
  let G : ℝ → ℝ := fun z ↦ enthalpyPotential i₀ (u z) - δ * c * z
  have hG_cont : ContinuousOn G (Set.Icc 0 1) :=
    ((continuous_enthalpyPotential i₀).comp_continuousOn hu.1).sub
      (continuousOn_const.mul continuousOn_id)
  have hG_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G 0 z := fun z hz ↦ by
    have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hz
    have hpot := (hasDerivAt_enthalpyPotential_eq_inv hi₀ (hu.2.2.1 z hzIcc)).comp z
      ((hu.2.2.2 z hzIcc).hasDerivAt (Icc_mem_nhds hz.1 hz.2))
    have hlin : HasDerivAt (fun t : ℝ ↦ δ * c * t) (δ * c) z := by
      simpa using (hasDerivAt_id z).const_mul (δ * c)
    have hf_ne := (enthalpyFactor_pos hi₀ (hu.2.2.1 z hzIcc)).ne'
    have hval : 1 / enthalpyFactor i₀ (u z) * (δ * c * enthalpyFactor i₀ (u z)) - δ * c = 0 := by
      field_simp [hf_ne]; ring
    change HasDerivAt (fun t ↦ enthalpyPotential i₀ (u t) - δ * c * t) 0 z
    rw [← hval]
    exact hpot.sub hlin
  have hG_diffOn : DifferentiableOn ℝ G (Set.Ioo 0 1) := fun z hz ↦
    (hG_deriv z hz).differentiableAt.differentiableWithinAt
  intro z hz
  have hG_eq : G z = G 0 := by
    rcases eq_or_lt_of_le hz.1 with rfl | hz0
    · rfl
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope G hz0
        (hG_cont.mono (Set.Icc_subset_Icc_right hz.2))
        (hG_diffOn.mono (Set.Ioo_subset_Ioo_right hz.2))
      have hd0 : deriv G ξ = 0 := (hG_deriv ξ ⟨hξ.1, hξ.2.trans_le hz.2⟩).deriv
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp (hd0 ▸ hξ_eq.symm)).resolve_right
        (sub_ne_zero.mpr hz0.ne'))
  exact sub_eq_zero.mp ((by simp [G, hu.2.1] : G 0 = 0) ▸ hG_eq)

/-- Uniqueness of solutions: for `0 < i₀`, any two solutions `u₁, u₂` of
`IsNormalizedLimitODESolution i₀ δ c` coincide on `[0, 1]`. -/
theorem eqOn_of_isNormalizedLimitODESolution {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    {u₁ u₂ : ℝ → ℝ} (h₁ : IsNormalizedLimitODESolution i₀ δ c u₁)
    (h₂ : IsNormalizedLimitODESolution i₀ δ c u₂) :
    Set.EqOn u₁ u₂ (Set.Icc 0 1) := fun z hz ↦
  (strictMonoOn_enthalpyPotential hi₀).injOn
    (mem_Icc_sqrt_of_sq_le (h₁.2.2.1 z hz).le)
    (mem_Icc_sqrt_of_sq_le (h₂.2.2.1 z hz).le)
    ((enthalpyPotential_eq_of_isNormalizedLimitODESolution hi₀ h₁ z hz).trans
      (enthalpyPotential_eq_of_isNormalizedLimitODESolution hi₀ h₂ z hz).symm)

/-- Blow-up nonexistence when `enthalpyCapacity i₀ ≤ δ * c` (`0 < i₀`). -/
theorem not_exists_isNormalizedLimitODESolution_of_le {i₀ δ c : ℝ}
    (hi₀ : 0 < i₀) (hle : enthalpyCapacity i₀ ≤ δ * c) :
    ¬ ∃ u : ℝ → ℝ, IsNormalizedLimitODESolution i₀ δ c u := by
  rintro ⟨u, hu⟩
  have h1 := enthalpyPotential_eq_of_isNormalizedLimitODESolution hi₀ hu 1 ⟨zero_le_one, le_rfl⟩
  rw [mul_one] at h1
  have hsub := hu.2.2.1 1 ⟨zero_le_one, le_rfl⟩
  have hpot_lt : enthalpyPotential i₀ (u 1) < enthalpyCapacity i₀ := by
    rw [enthalpyCapacity_def]
    exact strictMonoOn_enthalpyPotential hi₀ (mem_Icc_sqrt_of_sq_le hsub.le)
      ⟨(neg_nonpos.mpr (Real.sqrt_nonneg _)).trans (Real.sqrt_nonneg _), le_rfl⟩
      (mem_Ioo_sqrt_of_sq_lt hsub).2
  linarith

private noncomputable def enthalpyPotentialCut (i₀ u_max : ℝ) : ℝ → ℝ :=
  fun u ↦ (1 - (max (-u_max) (min u_max u)) ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25)

private lemma exists_global_inverse_potential (i₀ u_max : ℝ) (hi₀ : 0 < i₀)
    (h0 : 0 ≤ u_max) (hmax : u_max ^ 2 < 2 * i₀) :
    ∃ ψ : ℝ ≃o ℝ, ContDiff ℝ 1 ψ ∧
      (∀ u ∈ Set.Icc (-u_max) u_max, ψ (enthalpyPotential i₀ u) = u) ∧
      (∀ w ∈ Set.Icc (enthalpyPotential i₀ (-u_max)) (enthalpyPotential i₀ u_max),
        ψ w ∈ Set.Icc (-u_max) u_max ∧ enthalpyPotential i₀ (ψ w) = w) := by
  let clamp : ℝ → ℝ := fun t ↦ max (-u_max) (min u_max t)
  have hcmem : ∀ t, clamp t ∈ Set.Icc (-u_max) u_max := fun t ↦
    ⟨le_max_left _ _, max_le (neg_le_self h0) (min_le_left _ _)⟩
  let w : ℝ → ℝ := enthalpyPotentialCut i₀ u_max
  have hw_cont : Continuous w := by
    dsimp [w, enthalpyPotentialCut]
    exact (continuous_const.sub
      (((continuous_const.max (continuous_const.min continuous_id)).pow 2).div_const
        (2 * i₀))).rpow_const (fun _ ↦ Or.inr (by norm_num))
  have hw_lb : ∀ t, (1 - u_max ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25) ≤ w t := fun t ↦ by
    have hc_sq : (clamp t) ^ 2 ≤ u_max ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hcmem t)) 2
    exact Real.rpow_le_rpow (one_sub_sq_div_nonneg hi₀ hmax.le)
      (by linarith [div_le_div_of_nonneg_right hc_sq (by positivity : 0 ≤ 2 * i₀)]) (by norm_num)
  obtain ⟨ψ, hψ_cd, hψ_left, hψ_right, -⟩ :=
    TauCeti.exists_orderIso_contDiff_inverse_intervalIntegral hw_cont
      (Real.rpow_pos_of_pos (one_sub_sq_div_pos hi₀ hmax) _) hw_lb 0
  have hint_eq : ∀ u ∈ Set.Icc (-u_max) u_max,
      (∫ r in (0 : ℝ)..u, w r) = enthalpyPotential i₀ u := fun u hu ↦ by
    rw [enthalpyPotential_def]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hr_mem : r ∈ Set.Icc (-u_max) u_max := (convex_Icc (-u_max) u_max).ordConnected.uIcc_subset
      ⟨neg_nonpos.mpr h0, h0⟩ hu hr
    have hmax_r : max (-u_max) (min u_max r) = r := by simp [hr_mem.1, hr_mem.2]
    dsimp [w, enthalpyPotentialCut]
    rw [hmax_r]
  refine ⟨ψ, hψ_cd, fun u hu ↦ by rw [← hint_eq u hu]; exact hψ_left u, fun y hy ↦ ?_⟩
  have hlow : ψ (enthalpyPotential i₀ (-u_max)) = -u_max := by
    rw [← hint_eq (-u_max) ⟨le_rfl, neg_le_self h0⟩]; exact hψ_left (-u_max)
  have hhigh : ψ (enthalpyPotential i₀ u_max) = u_max := by
    rw [← hint_eq u_max ⟨neg_le_self h0, le_rfl⟩]; exact hψ_left u_max
  have hy_mem : ψ y ∈ Set.Icc (-u_max) u_max := ⟨hlow ▸ ψ.monotone hy.1, hhigh ▸ ψ.monotone hy.2⟩
  refine ⟨hy_mem, ?_⟩
  rw [← hint_eq (ψ y) hy_mem]
  exact hψ_right y

private lemma exists_u_max_above {i₀ B : ℝ} (hi₀ : 0 < i₀) (hB : B < enthalpyCapacity i₀) :
    ∃ u_max : ℝ, 0 < u_max ∧ u_max ^ 2 < 2 * i₀ ∧ B < enthalpyPotential i₀ u_max := by
  have hlt : B < enthalpyPotential i₀ (Real.sqrt (2 * i₀)) := by
    simpa only [enthalpyCapacity_def] using hB
  obtain ⟨δ, _, hδ⟩ := Metric.continuousAt_iff.mp (continuous_enthalpyPotential i₀).continuousAt
    ((enthalpyPotential i₀ (Real.sqrt (2 * i₀)) - B) / 2) (by linarith)
  set u_max : ℝ := max (Real.sqrt (2 * i₀) / 2) (Real.sqrt (2 * i₀) - δ / 2)
  have hsqrt_pos : 0 < Real.sqrt (2 * i₀) := Real.sqrt_pos.mpr (by positivity)
  have hu_pos : 0 < u_max := lt_max_of_lt_left (by positivity)
  have hu_lt_sqrt : u_max < Real.sqrt (2 * i₀) := max_lt (by linarith) (by linarith)
  have hu_sq : u_max ^ 2 < 2 * i₀ := by
    have hsq := pow_lt_pow_left₀ hu_lt_sqrt hu_pos.le two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hclose := hδ (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt_sqrt), neg_sub]
    linarith [le_max_right (Real.sqrt (2 * i₀) / 2) (Real.sqrt (2 * i₀) - δ / 2)])
  rw [Real.dist_eq, abs_lt] at hclose
  exact ⟨u_max, hu_pos, hu_sq, by linarith⟩

/-- For `0 < i₀` and `δ * c < enthalpyCapacity i₀`, there exists `0 < u_max < √(2 i₀)` with
`δ * c < enthalpyPotential i₀ u_max` and a global `C¹` order isomorphism inverting
`enthalpyPotential i₀` on `[-u_max, u_max]`. -/
theorem inversePotentialBundle_exists (i₀ δ c : ℝ) (hi₀ : 0 < i₀)
    (hlt : δ * c < enthalpyCapacity i₀) :
    ∃ p : ℝ × (ℝ ≃o ℝ),
      0 < p.1 ∧ p.1 ^ 2 < 2 * i₀ ∧ δ * c < enthalpyPotential i₀ p.1 ∧
      ContDiff ℝ 1 p.2 ∧
      (∀ u ∈ Set.Icc (-p.1) p.1, p.2 (enthalpyPotential i₀ u) = u) ∧
      (∀ w ∈ Set.Icc (enthalpyPotential i₀ (-p.1)) (enthalpyPotential i₀ p.1),
        p.2 w ∈ Set.Icc (-p.1) p.1 ∧ enthalpyPotential i₀ (p.2 w) = w) := by
  obtain ⟨u_max, hu1, hu2, hu3⟩ := exists_u_max_above hi₀ hlt
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := exists_global_inverse_potential i₀ u_max hi₀ hu1.le hu2
  exact ⟨(u_max, ψ), hu1, hu2, hu3, hψ1, hψ2, hψ3⟩

/-- Canonical inverse-potential solution `z ↦ Φ⁻¹(δ * c * z)` on `[0, 1]` when
`0 < i₀`, `0 ≤ δ * c`, and `δ * c < enthalpyCapacity i₀`. -/
noncomputable def normalizedLimitSolution (i₀ δ c : ℝ) (z : ℝ) : ℝ :=
  if h : 0 < i₀ ∧ 0 ≤ δ * c ∧ δ * c < enthalpyCapacity i₀ then
    (Classical.choose (inversePotentialBundle_exists i₀ δ c h.1 h.2.2)).2 (δ * c * z)
  else 0

private lemma normalizedLimitSolution_eq_choose {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    (h0 : 0 ≤ δ * c) (hlt : δ * c < enthalpyCapacity i₀) :
    normalizedLimitSolution i₀ δ c =
      fun z ↦ (Classical.choose (inversePotentialBundle_exists i₀ δ c hi₀ hlt)).2 (δ * c * z) := by
  ext z
  have hcond : 0 < i₀ ∧ 0 ≤ δ * c ∧ δ * c < enthalpyCapacity i₀ := ⟨hi₀, h0, hlt⟩
  dsimp [normalizedLimitSolution]
  split_ifs
  rfl

private lemma potential_neg_u_max_lt {i₀ u_max : ℝ} (hi₀ : 0 < i₀)
    (hu_pos : 0 < u_max) (hu_sq : u_max ^ 2 < 2 * i₀) :
    enthalpyPotential i₀ (-u_max) < 0 := by
  rw [← enthalpyPotential_zero i₀]
  have hsqrt : u_max < Real.sqrt (2 * i₀) := by
    rw [← Real.sqrt_sq hu_pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hu_sq
  exact strictMonoOn_enthalpyPotential hi₀
    ⟨neg_le_neg hsqrt.le, (neg_le_self hu_pos.le).trans hsqrt.le⟩
    ⟨neg_nonpos.mpr (Real.sqrt_nonneg _), Real.sqrt_nonneg _⟩ (neg_lt_zero.mpr hu_pos)

/-- Separation identity and sub-enthalpy bound for `normalizedLimitSolution i₀ δ c` on `[0, 1]`. -/
theorem enthalpyPotential_normalizedLimitSolution {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    (h0 : 0 ≤ δ * c) (hlt : δ * c < enthalpyCapacity i₀) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (normalizedLimitSolution i₀ δ c z) ^ 2 < 2 * i₀ ∧
      enthalpyPotential i₀ (normalizedLimitSolution i₀ δ c z) = δ * c * z := by
  set p := Classical.choose (inversePotentialBundle_exists i₀ δ c hi₀ hlt)
  rcases Classical.choose_spec (inversePotentialBundle_exists i₀ δ c hi₀ hlt) with
    ⟨hu_pos, hu_sq, hu_pot, -, -, hψ_right⟩
  have hlow := (potential_neg_u_max_lt hi₀ hu_pos hu_sq).le
  obtain ⟨hmem_u, hpot_eq⟩ := hψ_right (δ * c * z)
    ⟨hlow.trans (mul_nonneg h0 hz.1), (mul_le_of_le_one_right h0 hz.2).trans hu_pot.le⟩
  have hsq_lt : (p.2 (δ * c * z)) ^ 2 < 2 * i₀ := by
    have hle := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hmem_u) 2
    rw [sq_abs] at hle
    exact hle.trans_lt hu_sq
  rw [normalizedLimitSolution_eq_choose hi₀ h0 hlt]
  exact ⟨hsq_lt, hpot_eq⟩

private lemma hasDerivAt_inverse_on_Ioo {i₀ δ c : ℝ} (hi₀ : 0 < i₀) (h0 : 0 ≤ δ * c)
    (hlt : δ * c < enthalpyCapacity i₀) :
    let p := Classical.choose (inversePotentialBundle_exists i₀ δ c hi₀ hlt)
    let J := Set.Ioo (enthalpyPotential i₀ (-p.1)) (enthalpyPotential i₀ p.1)
    (0 : ℝ) ∈ J ∧ (∀ z ∈ Set.Icc (0 : ℝ) 1, δ * c * z ∈ J) ∧
      (∀ y ∈ J, (p.2 y) ^ 2 < 2 * i₀ ∧
        HasDerivAt (p.2 : ℝ → ℝ) (enthalpyFactor i₀ (p.2 y)) y) := by
  intro p J
  rcases Classical.choose_spec (inversePotentialBundle_exists i₀ δ c hi₀ hlt) with
    ⟨hu_pos, hu_sq, hu_pot, -, -, hψ_right⟩
  have hlow := potential_neg_u_max_lt hi₀ hu_pos hu_sq
  refine ⟨⟨hlow, h0.trans_lt hu_pot⟩, fun z hz ↦
    ⟨hlow.trans_le (mul_nonneg h0 hz.1), (mul_le_of_le_one_right h0 hz.2).trans_lt hu_pot⟩,
    fun y hy ↦ ?_⟩
  obtain ⟨hy_mem, _⟩ := hψ_right y (Set.Ioo_subset_Icc_self hy)
  have hsq_lt : (p.2 y) ^ 2 < 2 * i₀ := by
    have hle := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hy_mem) 2
    rw [sq_abs] at hle; exact hle.trans_lt hu_sq
  refine ⟨hsq_lt, ?_⟩
  have hd := (hasDerivAt_enthalpyPotential_eq_inv hi₀ hsq_lt).of_local_left_inverse
    p.2.continuous.continuousAt (one_div_ne_zero (enthalpyFactor_pos hi₀ hsq_lt).ne')
    (by filter_upwards [isOpen_Ioo.mem_nhds hy] with w hw
        exact (hψ_right w (Set.Ioo_subset_Icc_self hw)).2)
  rwa [one_div, inv_inv] at hd

private lemma hasDerivAt_normalizedLimitSolution_of_mem {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    (h0 : 0 ≤ δ * c) (hlt : δ * c < enthalpyCapacity i₀) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (normalizedLimitSolution i₀ δ c)
      (δ * c * enthalpyFactor i₀ (normalizedLimitSolution i₀ δ c z)) z := by
  set p := Classical.choose (inversePotentialBundle_exists i₀ δ c hi₀ hlt)
  obtain ⟨-, hz_mem, hJ_deriv⟩ := hasDerivAt_inverse_on_Ioo hi₀ h0 hlt
  have hcomp : HasDerivAt (fun t : ℝ ↦ p.2 (δ * c * t))
      (enthalpyFactor i₀ (p.2 (δ * c * z)) * (δ * c)) z :=
    (hJ_deriv (δ * c * z) (hz_mem z hz)).2.comp z
      (by simpa using (hasDerivAt_id z).const_mul (δ * c))
  rw [normalizedLimitSolution_eq_choose hi₀ h0 hlt]
  have hcomp' : HasDerivAt (fun t : ℝ ↦ p.2 (δ * c * t))
      (δ * c * enthalpyFactor i₀ (p.2 (δ * c * z))) z := by
    convert hcomp using 1
    ring
  exact hcomp'

/-- `normalizedLimitSolution i₀ δ c` solves `IsNormalizedLimitODESolution i₀ δ c` whenever
`0 < i₀`, `0 ≤ δ * c`, and `δ * c < enthalpyCapacity i₀`. -/
theorem isNormalizedLimitODESolution_normalizedLimitSolution {i₀ δ c : ℝ}
    (hi₀ : 0 < i₀) (h0 : 0 ≤ δ * c) (hlt : δ * c < enthalpyCapacity i₀) :
    IsNormalizedLimitODESolution i₀ δ c (normalizedLimitSolution i₀ δ c) := by
  refine ⟨fun z hz ↦
    (hasDerivAt_normalizedLimitSolution_of_mem hi₀ h0 hlt hz).continuousAt.continuousWithinAt,
    ?_, fun z hz ↦ (enthalpyPotential_normalizedLimitSolution hi₀ h0 hlt hz).1,
    fun z hz ↦ (hasDerivAt_normalizedLimitSolution_of_mem hi₀ h0 hlt hz).hasDerivWithinAt⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hpot := (enthalpyPotential_normalizedLimitSolution hi₀ h0 hlt h0_mem).2
  rw [mul_zero] at hpot
  have hpot' :
      enthalpyPotential i₀ (normalizedLimitSolution i₀ δ c 0) = enthalpyPotential i₀ 0 := by
    simpa [enthalpyPotential_zero] using hpot
  exact (strictMonoOn_enthalpyPotential hi₀).injOn
    (mem_Icc_sqrt_of_sq_le (enthalpyPotential_normalizedLimitSolution hi₀ h0 hlt h0_mem).1.le)
    ⟨neg_nonpos.mpr (Real.sqrt_nonneg _), Real.sqrt_nonneg _⟩ hpot'

/-- For `0 < i₀`, `0 < δ`, and `0 < c`, the normalized limit ODE admits a solution satisfying
`IsNormalizedLimitODESolution i₀ δ c` on `[0, 1]` if and only if `δ * c < enthalpyCapacity i₀`. -/
theorem exists_isNormalizedLimitODESolution_iff {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    (hδ : 0 < δ) (hc : 0 < c) :
    (∃ u : ℝ → ℝ, IsNormalizedLimitODESolution i₀ δ c u) ↔ δ * c < enthalpyCapacity i₀ :=
  ⟨fun hex ↦ by by_contra! hle; exact not_exists_isNormalizedLimitODESolution_of_le hi₀ hle hex,
    fun hlt ↦ ⟨normalizedLimitSolution i₀ δ c,
      isNormalizedLimitODESolution_normalizedLimitSolution hi₀ (mul_pos hδ hc).le hlt⟩⟩

private lemma contDiffOn_inverse_on_Ioo {n : ℕ∞} {i₀ δ c : ℝ} (hi₀ : 0 < i₀) (h0 : 0 ≤ δ * c)
    (hlt : δ * c < enthalpyCapacity i₀) :
    let p := Classical.choose (inversePotentialBundle_exists i₀ δ c hi₀ hlt)
    let J := Set.Ioo (enthalpyPotential i₀ (-p.1)) (enthalpyPotential i₀ p.1)
    ContDiffOn ℝ n (p.2 : ℝ → ℝ) J := by
  intro p J
  obtain ⟨-, -, hJ_deriv⟩ := hasDerivAt_inverse_on_Ioo hi₀ h0 hlt
  have hJ_cd_nat : ∀ m : ℕ, ContDiffOn ℝ m (p.2 : ℝ → ℝ) J := fun m ↦ by
    induction m with
    | zero => exact contDiffOn_zero.mpr p.2.continuous.continuousOn
    | succ k IH =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun y hy ↦ (hJ_deriv y hy).2.differentiableAt.differentiableWithinAt,
        fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
      refine ContDiffOn.congr (fun y hy ↦
        (contDiffAt_enthalpyFactor hi₀ (hJ_deriv y hy).1).comp_contDiffWithinAt y (IH y hy))
        (fun y hy ↦ (hJ_deriv y hy).2.deriv)
  induction n using ENat.nat_induction with
  | zero => exact hJ_cd_nat 0
  | succ m _ => exact hJ_cd_nat (m + 1)
  | top _ => rw [contDiffOn_infty]; exact hJ_cd_nat

/-- Smoothness (`ContDiffOn ℝ n`) of `normalizedLimitSolution i₀ δ c` on `[0, 1]` for every
smoothness order `n : ℕ∞`. -/
theorem contDiffOn_normalizedLimitSolution {n : ℕ∞} {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    (h0 : 0 ≤ δ * c) (hlt : δ * c < enthalpyCapacity i₀) :
    ContDiffOn ℝ n (normalizedLimitSolution i₀ δ c) (Set.Icc 0 1) := by
  obtain ⟨-, hz_mem, -⟩ := hasDerivAt_inverse_on_Ioo hi₀ h0 hlt
  rw [normalizedLimitSolution_eq_choose hi₀ h0 hlt]
  exact (contDiffOn_inverse_on_Ioo (n := n) hi₀ h0 hlt).comp
    (contDiff_const.mul contDiff_id).contDiffOn fun z hz ↦ hz_mem z hz

/-- Smoothness (`ContDiffAt ℝ n`) of `normalizedLimitSolution i₀ δ c` at `z = 0` for every order
`n : ℕ∞`. -/
theorem contDiffAt_normalizedLimitSolution_zero {n : ℕ∞} {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    (h0 : 0 ≤ δ * c) (hlt : δ * c < enthalpyCapacity i₀) :
    ContDiffAt ℝ n (normalizedLimitSolution i₀ δ c) 0 := by
  set p := Classical.choose (inversePotentialBundle_exists i₀ δ c hi₀ hlt)
  obtain ⟨h0_mem, -, -⟩ := hasDerivAt_inverse_on_Ioo hi₀ h0 hlt
  have hψ_at : ContDiffAt ℝ n (p.2 : ℝ → ℝ) (δ * c * 0) := by
    rw [mul_zero]
    exact (contDiffOn_inverse_on_Ioo (n := n) hi₀ h0 hlt).contDiffAt (isOpen_Ioo.mem_nhds h0_mem)
  rw [normalizedLimitSolution_eq_choose hi₀ h0 hlt]
  exact hψ_at.comp 0 (contDiffAt_const.mul contDiffAt_id)

/-- Smoothness (`ContDiffOn ℝ n`) of `normalizedLimitSolution i₀ δ c` on an open neighborhood of
`[0, 1]` for every order `n : ℕ∞`. -/
theorem contDiffOn_normalizedLimitSolution_open {n : ℕ∞} {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    (h0 : 0 ≤ δ * c) (hlt : δ * c < enthalpyCapacity i₀) :
    ∃ U : Set ℝ, IsOpen U ∧ Set.Icc (0 : ℝ) 1 ⊆ U ∧
      ContDiffOn ℝ n (normalizedLimitSolution i₀ δ c) U := by
  set p := Classical.choose (inversePotentialBundle_exists i₀ δ c hi₀ hlt)
  obtain ⟨-, hz_mem, -⟩ := hasDerivAt_inverse_on_Ioo hi₀ h0 hlt
  let J := Set.Ioo (enthalpyPotential i₀ (-p.1)) (enthalpyPotential i₀ p.1)
  refine ⟨(fun t : ℝ ↦ δ * c * t) ⁻¹' J, isOpen_Ioo.preimage (continuous_const.mul continuous_id),
    fun z hz ↦ hz_mem z hz, ?_⟩
  rw [normalizedLimitSolution_eq_choose hi₀ h0 hlt]
  exact (contDiffOn_inverse_on_Ioo (n := n) hi₀ h0 hlt).comp
    (contDiff_const.mul contDiff_id).contDiffOn fun _ hz ↦ hz

/-- Strict monotonicity of `normalizedLimitSolution i₀ δ c` on `[0, 1]` when `0 < δ * c`. -/
theorem strictMonoOn_normalizedLimitSolution {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    (hpos : 0 < δ * c) (hlt : δ * c < enthalpyCapacity i₀) :
    StrictMonoOn (normalizedLimitSolution i₀ δ c) (Set.Icc 0 1) := by
  have hsol := isNormalizedLimitODESolution_normalizedLimitSolution hi₀ hpos.le hlt
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) hsol.1
    (f' := fun z ↦ δ * c * enthalpyFactor i₀ (normalizedLimitSolution i₀ δ c z))
    (fun z hz ↦ by
      rw [interior_Icc] at hz
      exact (hasDerivAt_normalizedLimitSolution_of_mem hi₀ hpos.le hlt
        (Set.Ioo_subset_Icc_self hz)).hasDerivWithinAt)
    (fun z hz ↦ by
      rw [interior_Icc] at hz
      exact mul_pos hpos (enthalpyFactor_pos hi₀ (hsol.2.2.1 z (Set.Ioo_subset_Icc_self hz))))

/-- Strict positivity of `normalizedLimitSolution i₀ δ c` on `(0, 1]` when `0 < δ * c`. -/
theorem normalizedLimitSolution_pos {i₀ δ c : ℝ} (hi₀ : 0 < i₀) (hpos : 0 < δ * c)
    (hlt : δ * c < enthalpyCapacity i₀) {z : ℝ} (hz : z ∈ Set.Ioc (0 : ℝ) 1) :
    0 < normalizedLimitSolution i₀ δ c z := by
  have hsol := isNormalizedLimitODESolution_normalizedLimitSolution hi₀ hpos.le hlt
  rw [← hsol.2.1]
  exact strictMonoOn_normalizedLimitSolution hi₀ hpos hlt
    ⟨le_rfl, zero_le_one⟩ ⟨hz.1.le, hz.2⟩ hz.1

/-- For `0 < i₀`, `0 ≤ δ * c`, and `δ * c < enthalpyCapacity i₀`, `normalizedLimitSolution i₀ δ c`
satisfies `SatisfiesSecondOrderSliceRelation i₀ (normalizedLimitSolution i₀ δ c) z` for all
`z ∈ (0, 1)`. -/
theorem satisfiesSecondOrderSliceRelation_normalizedLimitSolution {i₀ δ c : ℝ}
    (hi₀ : 0 < i₀) (h0 : 0 ≤ δ * c) (hlt : δ * c < enthalpyCapacity i₀) :
    ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      SatisfiesSecondOrderSliceRelation i₀ (normalizedLimitSolution i₀ δ c) z := by
  have hsol := isNormalizedLimitODESolution_normalizedLimitSolution hi₀ h0 hlt
  have hcd : ContDiffOn ℝ 2 (normalizedLimitSolution i₀ δ c) (Set.Ioo 0 1) :=
    (contDiffOn_normalizedLimitSolution (n := 2) hi₀ h0 hlt).mono Set.Ioo_subset_Icc_self
  have hu_lim : Tendsto (normalizedLimitSolution i₀ δ c) (𝓝[>] 0) (𝓝 0) := by
    have ht := (contDiffAt_normalizedLimitSolution_zero (n := 2) hi₀ h0 hlt).continuousAt.tendsto
      |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [hsol.2.1] at ht
  have hd0 : HasDerivAt (normalizedLimitSolution i₀ δ c) (δ * c) 0 := by
    simpa [hsol.2.1, enthalpyFactor_zero] using
      hasDerivAt_normalizedLimitSolution_of_mem hi₀ h0 hlt ⟨le_rfl, zero_le_one⟩
  have hdu_lim : Tendsto (deriv (normalizedLimitSolution i₀ δ c)) (𝓝[>] 0) (𝓝 (δ * c)) := by
    have hcd_deriv : ContinuousAt (deriv (normalizedLimitSolution i₀ δ c)) 0 :=
      ((contDiffAt_normalizedLimitSolution_zero (n := 2) hi₀ h0 hlt).derivWithin
        (m := 1) (by norm_num)).continuousAt
    rw [← hd0.deriv]
    exact hcd_deriv.tendsto.mono_left nhdsWithin_le_nhds
  refine (satisfiesSecondOrderSliceRelation_iff_firstOrderSliceODE zero_lt_one hi₀ hcd
    (fun z hz ↦ hsol.2.2.1 z (Set.Ioo_subset_Icc_self hz)) hu_lim hdu_lim).mpr fun z hz ↦ ?_
  rw [satisfiesFirstOrderSliceODE_def]
  exact (hasDerivAt_normalizedLimitSolution_of_mem hi₀ h0 hlt (Set.Ioo_subset_Icc_self hz)).deriv

end SeparationPotential

/-! ### 3. Cubic and Quintic Asymptotic Expansions -/

section AsymptoticExpansions

/-- Third-degree Maclaurin approximation to the normalized limit ODE solution:
`δ c (z + (6/25) * (1 / (2 i₀)) * ((δ c)² / 3) * z³)`. -/
noncomputable def limitCubicApprox (i₀ δ c z : ℝ) : ℝ :=
  δ * c * (z + (6 / 25) * (1 / (2 * i₀)) * ((δ * c) ^ 2 / 3) * z ^ 3)

theorem limitCubicApprox_def (i₀ δ c z : ℝ) :
    limitCubicApprox i₀ δ c z =
      δ * c * (z + (6 / 25) * (1 / (2 * i₀)) * ((δ * c) ^ 2 / 3) * z ^ 3) := rfl

@[simp, grind =]
theorem limitCubicApprox_zero (i₀ δ c : ℝ) : limitCubicApprox i₀ δ c 0 = 0 := by
  simp [limitCubicApprox_def]

/-- Fifth-degree Maclaurin approximation to the normalized limit ODE solution:
`δ c (z + (6/25) * (1 / (2 i₀)) * ((δ c)² / 3) * z³ + (117/3125) * ((δ c)⁴ / (2 i₀)²) * z⁵)`. -/
noncomputable def limitQuinticApprox (i₀ δ c z : ℝ) : ℝ :=
  δ * c * (z + (6 / 25) * (1 / (2 * i₀)) * ((δ * c) ^ 2 / 3) * z ^ 3 +
    (117 / 3125) * ((δ * c) ^ 4 / (2 * i₀) ^ 2) * z ^ 5)

theorem limitQuinticApprox_def (i₀ δ c z : ℝ) :
    limitQuinticApprox i₀ δ c z =
      δ * c * (z + (6 / 25) * (1 / (2 * i₀)) * ((δ * c) ^ 2 / 3) * z ^ 3 +
        (117 / 3125) * ((δ * c) ^ 4 / (2 * i₀) ^ 2) * z ^ 5) := rfl

@[simp, grind =]
theorem limitQuinticApprox_zero (i₀ δ c : ℝ) : limitQuinticApprox i₀ δ c 0 = 0 := by
  simp [limitQuinticApprox_def]

private lemma ring_choose_six_twentyfive_two :
    Ring.choose ((6 : ℝ) / 25) 2 = -(57 / 625) := by
  have h := Ring.choose_smul_choose ((6 : ℝ) / 25) (n := 2) (k := 1) (by decide)
  rw [show Nat.choose 2 1 = 2 by decide, nsmul_eq_mul, Ring.choose_one_right,
    Ring.choose_one_right] at h
  push_cast at h; linarith

private lemma isBigO_potentialIntegrand_sub_quartic (i₀ : ℝ) :
    (fun v : ℝ ↦ (1 - v ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25) -
      (1 - (6 / 25) * (v ^ 2 / (2 * i₀)) - (57 / 625) * (v ^ 4 / (2 * i₀) ^ 2)))
      =O[𝓝 0] (fun v : ℝ ↦ v ^ 6) := by
  have hbase : (fun x : ℝ ↦ (1 + x) ^ ((6 : ℝ) / 25) -
      (binomialSeries ℝ ((6 : ℝ) / 25)).partialSum 3 x) =O[𝓝 0] (fun x : ℝ ↦ ‖x‖ ^ 3) := by
    simpa using
      (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := (6 : ℝ) / 25)).isBigO_sub_partialSum_pow 3
  have hcomp := hbase.comp_tendsto (k := fun v : ℝ ↦ -(v ^ 2 / (2 * i₀)))
    (by have hc : Continuous (fun v : ℝ ↦ -(v ^ 2 / (2 * i₀))) :=
          ((continuous_pow 2).div_const (2 * i₀)).neg
        simpa using hc.tendsto 0)
  have hrhs : (fun v : ℝ ↦ ‖-(v ^ 2 / (2 * i₀))‖ ^ 3) =O[𝓝 0] (fun v : ℝ ↦ v ^ 6) := by
    rw [isBigO_iff]
    refine ⟨|2 * i₀|⁻¹ ^ 3, Eventually.of_forall fun v ↦ ?_⟩
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3), Real.norm_eq_abs, Real.norm_eq_abs,
      abs_neg, abs_div, abs_pow, abs_pow, div_eq_mul_inv, mul_pow, ← pow_mul, mul_comm]
  refine (hcomp.congr' (Eventually.of_forall fun v ↦ ?_) EventuallyEq.rfl).trans hrhs
  simp only [Function.comp_apply, FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, binomialSeries_apply, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Ring.choose_zero_right,
    Ring.choose_one_right, ring_choose_six_twentyfive_two, smul_eq_mul]
  rw [← sub_eq_add_neg (1 : ℝ)]; ring_nf

private lemma isBigO_enthalpyPotential_sub_quintic (i₀ : ℝ) :
    (fun u : ℝ ↦ enthalpyPotential i₀ u -
      (u - (2 / 25) / (2 * i₀) * u ^ 3 - (57 / 3125) / (2 * i₀) ^ 2 * u ^ 5))
      =O[𝓝 0] (fun u : ℝ ↦ u ^ 7) := by
  obtain ⟨C, hC⟩ := (isBigO_potentialIntegrand_sub_quartic i₀).bound
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hC
  have hC0 : 0 ≤ C := by
    set w : ℝ := r / 2
    have hw_pos : 0 < w := half_pos hr_pos
    have hCw : ‖(1 - w ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25) -
        (1 - (6 / 25) * (w ^ 2 / (2 * i₀)) - (57 / 625) * (w ^ 4 / (2 * i₀) ^ 2))‖ ≤
        C * ‖w ^ 6‖ := hr (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hw_pos]; exact half_lt_self hr_pos)
    by_contra! hneg
    linarith [mul_neg_of_neg_of_pos hneg (norm_pos_iff.mpr (pow_ne_zero 6 hw_pos.ne')),
      norm_nonneg ((1 - w ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25) -
        (1 - (6 / 25) * (w ^ 2 / (2 * i₀)) - (57 / 625) * (w ^ 4 / (2 * i₀) ^ 2)))]
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with u hu
  have hu_abs : |u| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hu
  have hpoly_cont : Continuous (fun v : ℝ ↦
      1 - (6 / 25) * (v ^ 2 / (2 * i₀)) - (57 / 625) * (v ^ 4 / (2 * i₀) ^ 2)) :=
    (continuous_const.sub (continuous_const.mul ((continuous_pow 2).div_const _))).sub
      (continuous_const.mul ((continuous_pow 4).div_const _))
  have hpoly_int : (∫ v in (0 : ℝ)..u,
      (1 - (6 / 25) * (v ^ 2 / (2 * i₀)) - (57 / 625) * (v ^ 4 / (2 * i₀) ^ 2))) =
      u - (2 / 25) / (2 * i₀) * u ^ 3 - (57 / 3125) / (2 * i₀) ^ 2 * u ^ 5 := by
    let F : ℝ → ℝ := fun t ↦ t - (2 / 25) / (2 * i₀) * t ^ 3 - (57 / 3125) / (2 * i₀) ^ 2 * t ^ 5
    have hd : ∀ v ∈ Set.uIcc (0 : ℝ) u, HasDerivAt F
        (1 - (6 / 25) * (v ^ 2 / (2 * i₀)) - (57 / 625) * (v ^ 4 / (2 * i₀) ^ 2)) v := fun v _ ↦ by
      have h3 : HasDerivAt (fun t : ℝ ↦ (2 / 25) / (2 * i₀) * t ^ 3)
          ((2 / 25) / (2 * i₀) * (3 * v ^ 2)) v := by
        simpa using (hasDerivAt_pow 3 v).const_mul ((2 / 25) / (2 * i₀))
      have h5 : HasDerivAt (fun t : ℝ ↦ (57 / 3125) / (2 * i₀) ^ 2 * t ^ 5)
          ((57 / 3125) / (2 * i₀) ^ 2 * (5 * v ^ 4)) v := by
        simpa using (hasDerivAt_pow 5 v).const_mul ((57 / 3125) / (2 * i₀) ^ 2)
      have hsub := ((hasDerivAt_id v).fun_sub h3).fun_sub h5
      rw [show 1 - (2 / 25) / (2 * i₀) * (3 * v ^ 2) -
          (57 / 3125) / (2 * i₀) ^ 2 * (5 * v ^ 4) =
          1 - (6 / 25) * (v ^ 2 / (2 * i₀)) - (57 / 625) * (v ^ 4 / (2 * i₀) ^ 2) by ring] at hsub
      exact hsub
    simpa [F] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hpoly_cont.intervalIntegrable 0 u)
  rw [enthalpyPotential_def, ← hpoly_int,
    ← intervalIntegral.integral_sub ((continuous_potentialIntegrand i₀).intervalIntegrable 0 u)
      (hpoly_cont.intervalIntegrable 0 u)]
  have hbound_v : ∀ v ∈ Set.uIoc (0 : ℝ) u,
      ‖(1 - v ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25) -
        (1 - (6 / 25) * (v ^ 2 / (2 * i₀)) - (57 / 625) * (v ^ 4 / (2 * i₀) ^ 2))‖ ≤
      C * |u| ^ 6 := fun v hv ↦ by
    have hv_abs : |v| ≤ |u| := by
      rcases Set.mem_uIoc.mp hv with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [abs_of_pos h0, abs_of_pos (h0.trans_le h1)]; exact h1
      · rw [abs_of_nonpos h1, abs_of_neg (h0.trans_le h1)]; linarith
    have hCv : ‖(1 - v ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25) -
        (1 - (6 / 25) * (v ^ 2 / (2 * i₀)) - (57 / 625) * (v ^ 4 / (2 * i₀) ^ 2))‖ ≤
        C * ‖v ^ 6‖ := hr (by simpa [Metric.mem_ball, Real.dist_eq] using hv_abs.trans_lt hu_abs)
    have hpow6 : ‖v ^ 6‖ ≤ |u| ^ 6 := by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg v) hv_abs 6
    exact hCv.trans (mul_le_mul_of_nonneg_left hpow6 hC0)
  calc
    ‖∫ v in (0 : ℝ)..u, ((1 - v ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25) -
        (1 - (6 / 25) * (v ^ 2 / (2 * i₀)) - (57 / 625) * (v ^ 4 / (2 * i₀) ^ 2)))‖
      ≤ C * |u| ^ 6 * |u - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound_v
    _ = C * ‖u ^ 7‖ := by rw [sub_zero, Real.norm_eq_abs, abs_pow]; ring

private lemma isBigO_enthalpyPotential_comp_quintic_poly (i₀ : ℝ) :
    let P : ℝ → ℝ := fun w ↦
      w + (2 / 25) / (2 * i₀) * w ^ 3 + (117 / 3125) / (2 * i₀) ^ 2 * w ^ 5
    (fun w : ℝ ↦ enthalpyPotential i₀ (P w) - w) =O[𝓝 0] (fun w : ℝ ↦ w ^ 7) := by
  intro P
  set a₃ : ℝ := (2 / 25) / (2 * i₀)
  set a₅ : ℝ := (57 / 3125) / (2 * i₀) ^ 2
  have hb5 : (117 / 3125 : ℝ) / (2 * i₀) ^ 2 = 3 * a₃ ^ 2 + a₅ := by dsimp [a₃, a₅]; ring
  have hpot := (isBigO_enthalpyPotential_sub_quintic i₀).comp_tendsto
    (by have hc : Continuous P := by dsimp [P]; fun_prop
        simpa [P] using hc.tendsto 0)
  have hP_bigO : P =O[𝓝 0] id := by
    rw [isBigO_iff]
    refine ⟨1 + |a₃| + |3 * a₃ ^ 2 + a₅|, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with w hw
    have hw_abs : |w| ≤ 1 := by simpa [Real.dist_eq] using hw
    have hP_eq : P w = w * (1 + a₃ * w ^ 2 + (3 * a₃ ^ 2 + a₅) * w ^ 4) := by
      dsimp [P]; rw [hb5]; ring
    rw [hP_eq, id, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have h1 : |1 + a₃ * w ^ 2| ≤ 1 + |a₃| * |w| ^ 2 := by
      have htri := abs_add_le (1 : ℝ) (a₃ * w ^ 2)
      rwa [abs_one, abs_mul, abs_pow] at htri
    have h2 : |(3 * a₃ ^ 2 + a₅) * w ^ 4| = |3 * a₃ ^ 2 + a₅| * |w| ^ 4 := by
      rw [abs_mul, abs_pow]
    have hfac : |1 + a₃ * w ^ 2 + (3 * a₃ ^ 2 + a₅) * w ^ 4| ≤ 1 + |a₃| + |3 * a₃ ^ 2 + a₅| :=
      calc |1 + a₃ * w ^ 2 + (3 * a₃ ^ 2 + a₅) * w ^ 4|
          ≤ |1 + a₃ * w ^ 2| + |(3 * a₃ ^ 2 + a₅) * w ^ 4| := abs_add_le _ _
        _ ≤ (1 + |a₃| * |w| ^ 2) + |3 * a₃ ^ 2 + a₅| * |w| ^ 4 := add_le_add h1 h2.le
        _ ≤ (1 + |a₃| * 1 ^ 2) + |3 * a₃ ^ 2 + a₅| * 1 ^ 4 := by gcongr
        _ = 1 + |a₃| + |3 * a₃ ^ 2 + a₅| := by ring
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hfac (abs_nonneg w)
  have halg : (fun w ↦ P w - a₃ * (P w) ^ 3 - a₅ * (P w) ^ 5 - w) =O[𝓝 0] (fun w ↦ w ^ 7) := by
    let b5 : ℝ := 3 * a₃ ^ 2 + a₅
    let R : ℝ → ℝ := fun w ↦
      -a₃ * (3 * b5 + 3 * (a₃ + b5 * w ^ 2) ^ 2 + w ^ 2 * (a₃ + b5 * w ^ 2) ^ 3) -
        a₅ * (5 * (a₃ + b5 * w ^ 2) + 10 * w ^ 2 * (a₃ + b5 * w ^ 2) ^ 2 +
          10 * w ^ 4 * (a₃ + b5 * w ^ 2) ^ 3 + 5 * w ^ 6 * (a₃ + b5 * w ^ 2) ^ 4 +
          w ^ 8 * (a₃ + b5 * w ^ 2) ^ 5)
    have hR_cont : Continuous R := by dsimp [R]; fun_prop
    have hmul : (fun w ↦ w ^ 7 * R w) =O[𝓝 0] (fun w ↦ w ^ 7 * 1) :=
      (isBigO_refl (fun w : ℝ ↦ w ^ 7) (𝓝 0)).mul hR_cont.continuousAt.isBigO
    refine hmul.congr' (Eventually.of_forall fun w ↦ ?_) (Eventually.of_forall fun w ↦ by ring)
    have hP_val : P w = w + a₃ * w ^ 3 + b5 * w ^ 5 := by dsimp [P, b5]; rw [hb5]
    change w ^ 7 * R w = P w - a₃ * P w ^ 3 - a₅ * P w ^ 5 - w
    rw [hP_val]; dsimp [R]; ring
  refine ((hpot.trans (hP_bigO.pow 7)).add halg).congr'
    (Eventually.of_forall fun w ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp [Pi.add_apply]; ring

private lemma limitQuinticApprox_eq_poly (i₀ δ c z : ℝ) :
    limitQuinticApprox i₀ δ c z =
      (δ * c * z) + (2 / 25) / (2 * i₀) * (δ * c * z) ^ 3 +
        (117 / 3125) / (2 * i₀) ^ 2 * (δ * c * z) ^ 5 := by
  rw [limitQuinticApprox_def]; ring

private lemma limitCubicApprox_sub_limitQuinticApprox (i₀ δ c z : ℝ) :
    limitQuinticApprox i₀ δ c z - limitCubicApprox i₀ δ c z =
      (117 / 3125) * ((δ * c) ^ 5 / (2 * i₀) ^ 2) * z ^ 5 := by
  rw [limitQuinticApprox_def, limitCubicApprox_def]; ring

private lemma mvt_lower_bound_enthalpyPotential (i₀ : ℝ) :
    ∃ r > 0, ∀ u v : ℝ, |u| ≤ r → |v| ≤ r →
      |u - v| ≤ 2 * |enthalpyPotential i₀ u - enthalpyPotential i₀ v| := by
  have hval0 : (1 - (0 : ℝ) ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25) = 1 := by simp
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp
    ((continuous_potentialIntegrand i₀).continuousAt (x := 0)) (1 / 2) (by norm_num)
  refine ⟨r / 2, half_pos hr_pos, fun u v hu hv ↦ ?_⟩
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm u v, abs_sub_comm (enthalpyPotential i₀ u) (enthalpyPotential i₀ v)]
    exact this v u hv hu (le_of_not_ge huv)
  have hderiv_ge : ∀ t ∈ interior (Set.Icc (-(r / 2)) (r / 2)),
      (1 / 2 : ℝ) ≤ deriv (enthalpyPotential i₀) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hdist : dist t (0 : ℝ) < r := by
      rw [Real.dist_eq, sub_zero]
      exact (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans (half_lt_self hr_pos)
    have hclose := hr hdist
    rw [Real.dist_eq, hval0, abs_lt] at hclose
    rw [(hasDerivAt_enthalpyPotential i₀ t).deriv]; linarith [hclose.1]
  have hmvt := (convex_Icc (-(r / 2)) (r / 2)).mul_sub_le_image_sub_of_le_deriv
    (continuous_enthalpyPotential i₀).continuousOn
    (fun t _ ↦ (hasDerivAt_enthalpyPotential i₀ t).differentiableAt.differentiableWithinAt)
    hderiv_ge u (abs_le.mp hu) v (abs_le.mp hv) huv
  have hdiff_nonneg : 0 ≤ v - u := sub_nonneg.mpr huv
  rw [abs_sub_comm u v, abs_sub_comm (enthalpyPotential i₀ u) (enthalpyPotential i₀ v),
    abs_of_nonneg hdiff_nonneg,
    abs_of_nonneg ((mul_nonneg (by norm_num) hdiff_nonneg).trans hmvt)]
  linarith

/-- For `0 < i₀` and any solution `u` of `IsNormalizedLimitODESolution i₀ δ c u`, subtracting
`limitQuinticApprox i₀ δ c z` leaves a `O(z^7)` remainder as `z → 0` within `[0, 1]`. -/
theorem isBigO_sub_limitQuinticApprox_nhdsWithin {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    {u : ℝ → ℝ} (hu : IsNormalizedLimitODESolution i₀ δ c u) :
    (fun z ↦ u z - limitQuinticApprox i₀ δ c z) =O[𝓝[Set.Icc 0 1] 0] (fun z ↦ z ^ 7) := by
  have hlin_tend : Tendsto (fun z : ℝ ↦ δ * c * z) (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ ↦ δ * c * z) := continuous_const.mul continuous_id
    have ht : Tendsto (fun z : ℝ ↦ δ * c * z) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto 0
    exact ht.mono_left nhdsWithin_le_nhds
  have hpot_diff : (fun z : ℝ ↦
      enthalpyPotential i₀ (u z) - enthalpyPotential i₀ (limitQuinticApprox i₀ δ c z))
      =O[𝓝[Set.Icc 0 1] 0] (fun z ↦ z ^ 7) := by
    have hrhs_z : (fun z : ℝ ↦ (δ * c * z) ^ 7) =O[𝓝[Set.Icc 0 1] 0] (fun z ↦ z ^ 7) := by
      rw [isBigO_iff]; refine ⟨|(δ * c) ^ 7|, Eventually.of_forall fun z ↦ ?_⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, abs_mul]
    refine (((isBigO_enthalpyPotential_comp_quintic_poly i₀).comp_tendsto hlin_tend).trans
      hrhs_z).neg_left.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [self_mem_nhdsWithin] with z hz
    dsimp [Function.comp_apply]
    rw [enthalpyPotential_eq_of_isNormalizedLimitODESolution hi₀ hu z hz,
      (limitQuinticApprox_eq_poly i₀ δ c z).symm]
    ring
  obtain ⟨r, hr_pos, hr_mvt⟩ := mvt_lower_bound_enthalpyPotential i₀
  have hu_tend : Tendsto u (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
    simpa [hu.2.1] using (hu.1 0 ⟨le_rfl, zero_le_one⟩).tendsto
  have hQ_tend : Tendsto (limitQuinticApprox i₀ δ c) (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
    have hc : Continuous (limitQuinticApprox i₀ δ c) := by
      simp_rw [funext (limitQuinticApprox_def i₀ δ c)]; fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ := hpot_diff.bound
  rw [isBigO_iff]; refine ⟨2 * C, ?_⟩
  filter_upwards [hC, hu_tend (Metric.closedBall_mem_nhds 0 hr_pos),
    hQ_tend (Metric.closedBall_mem_nhds 0 hr_pos)] with z hzC hzu hzQ
  have hm := hr_mvt (u z) (limitQuinticApprox i₀ δ c z)
    (by simpa [Real.dist_eq] using hzu) (by simpa [Real.dist_eq] using hzQ)
  rw [Real.norm_eq_abs] at hzC ⊢; linarith

/-- Little-`o(z^6)` corollary of `isBigO_sub_limitQuinticApprox_nhdsWithin` on `[0, 1]`. -/
theorem isLittleO_sub_limitQuinticApprox_pow_six_nhdsWithin {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    {u : ℝ → ℝ} (hu : IsNormalizedLimitODESolution i₀ δ c u) :
    (fun z ↦ u z - limitQuinticApprox i₀ δ c z) =o[𝓝[Set.Icc 0 1] 0] (fun z ↦ z ^ 6) :=
  (isBigO_sub_limitQuinticApprox_nhdsWithin hi₀ hu).trans_isLittleO
    ((isLittleO_pow_pow (by decide)).mono nhdsWithin_le_nhds)

/-- Little-`o(z^5)` corollary of `isBigO_sub_limitQuinticApprox_nhdsWithin` on `[0, 1]`. -/
theorem isLittleO_sub_limitQuinticApprox_nhdsWithin {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    {u : ℝ → ℝ} (hu : IsNormalizedLimitODESolution i₀ δ c u) :
    (fun z ↦ u z - limitQuinticApprox i₀ δ c z) =o[𝓝[Set.Icc 0 1] 0] (fun z ↦ z ^ 5) :=
  (isBigO_sub_limitQuinticApprox_nhdsWithin hi₀ hu).trans_isLittleO
    ((isLittleO_pow_pow (by decide)).mono nhdsWithin_le_nhds)

/-- For `0 < i₀` and any solution `u` of `IsNormalizedLimitODESolution i₀ δ c u`, subtracting
`limitCubicApprox i₀ δ c z` leaves a `O(z^5)` remainder as `z → 0` within `[0, 1]`. -/
theorem isBigO_sub_limitCubicApprox_nhdsWithin {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    {u : ℝ → ℝ} (hu : IsNormalizedLimitODESolution i₀ δ c u) :
    (fun z ↦ u z - limitCubicApprox i₀ δ c z) =O[𝓝[Set.Icc 0 1] 0] (fun z ↦ z ^ 5) := by
  have h5 : (fun z : ℝ ↦ u z - limitQuinticApprox i₀ δ c z) =O[𝓝[Set.Icc 0 1] 0]
      (fun z ↦ z ^ 5) :=
    (isBigO_sub_limitQuinticApprox_nhdsWithin hi₀ hu).trans
      ((isLittleO_pow_pow (m := 5) (n := 7) (by decide)).isBigO.mono nhdsWithin_le_nhds)
  have hdiff : (fun z : ℝ ↦ limitQuinticApprox i₀ δ c z - limitCubicApprox i₀ δ c z)
      =O[𝓝[Set.Icc 0 1] 0] (fun z ↦ z ^ 5) := by
    rw [isBigO_iff]
    refine ⟨|(117 / 3125 : ℝ) * ((δ * c) ^ 5 / (2 * i₀) ^ 2)|, Eventually.of_forall fun z ↦ ?_⟩
    rw [limitCubicApprox_sub_limitQuinticApprox, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  refine (h5.add hdiff).congr' (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp [Pi.add_apply]; ring

/-- Little-`o(z^4)` corollary of `isBigO_sub_limitCubicApprox_nhdsWithin` on `[0, 1]`. -/
theorem isLittleO_sub_limitCubicApprox_nhdsWithin {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    {u : ℝ → ℝ} (hu : IsNormalizedLimitODESolution i₀ δ c u) :
    (fun z ↦ u z - limitCubicApprox i₀ δ c z) =o[𝓝[Set.Icc 0 1] 0] (fun z ↦ z ^ 4) :=
  (isBigO_sub_limitCubicApprox_nhdsWithin hi₀ hu).trans_isLittleO
    ((isLittleO_pow_pow (by decide)).mono nhdsWithin_le_nhds)

/-- Full two-sided `𝓝 0` quintic asymptotic expansion `O(z^7)` for the canonical solution
`normalizedLimitSolution i₀ δ c`. -/
theorem isBigO_normalizedLimitSolution_sub_limitQuinticApprox {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    (h0 : 0 ≤ δ * c) (hlt : δ * c < enthalpyCapacity i₀) :
    (fun z ↦ normalizedLimitSolution i₀ δ c z - limitQuinticApprox i₀ δ c z)
      =O[𝓝 0] (fun z ↦ z ^ 7) := by
  have hp := Classical.choose_spec (inversePotentialBundle_exists i₀ δ c hi₀ hlt)
  obtain ⟨h0_mem, -, -⟩ := hasDerivAt_inverse_on_Ioo hi₀ h0 hlt
  have hlin_tend : Tendsto (fun z : ℝ ↦ δ * c * z) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ ↦ δ * c * z) := continuous_const.mul continuous_id
    simpa using hc.tendsto 0
  have hpot_diff : (fun z : ℝ ↦
      enthalpyPotential i₀ (normalizedLimitSolution i₀ δ c z) -
        enthalpyPotential i₀ (limitQuinticApprox i₀ δ c z))
      =O[𝓝 0] (fun z ↦ z ^ 7) := by
    have hrhs_z : (fun z : ℝ ↦ (δ * c * z) ^ 7) =O[𝓝 0] (fun z ↦ z ^ 7) := by
      rw [isBigO_iff]; refine ⟨|(δ * c) ^ 7|, Eventually.of_forall fun z ↦ ?_⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, abs_mul]
    refine (((isBigO_enthalpyPotential_comp_quintic_poly i₀).comp_tendsto hlin_tend).trans
      hrhs_z).neg_left.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hlin_tend (isOpen_Ioo.mem_nhds h0_mem)] with z hzJ
    have hpot_u : enthalpyPotential i₀ (normalizedLimitSolution i₀ δ c z) = δ * c * z := by
      rw [normalizedLimitSolution_eq_choose hi₀ h0 hlt]
      exact (hp.2.2.2.2.2 (δ * c * z) (Set.Ioo_subset_Icc_self hzJ)).2
    dsimp [Function.comp_apply]
    rw [hpot_u, (limitQuinticApprox_eq_poly i₀ δ c z).symm]; ring
  obtain ⟨r, hr_pos, hr_mvt⟩ := mvt_lower_bound_enthalpyPotential i₀
  have hu_tend : Tendsto (normalizedLimitSolution i₀ δ c) (𝓝 0) (𝓝 0) := by
    have hsol0 := (isNormalizedLimitODESolution_normalizedLimitSolution hi₀ h0 hlt).2.1
    simpa [hsol0] using
      (contDiffAt_normalizedLimitSolution_zero (n := 1) hi₀ h0 hlt).continuousAt.tendsto
  have hQ_tend : Tendsto (limitQuinticApprox i₀ δ c) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (limitQuinticApprox i₀ δ c) := by
      simp_rw [funext (limitQuinticApprox_def i₀ δ c)]; fun_prop
    simpa using hc.tendsto 0
  obtain ⟨C, hC⟩ := hpot_diff.bound
  rw [isBigO_iff]; refine ⟨2 * C, ?_⟩
  filter_upwards [hC, hu_tend (Metric.closedBall_mem_nhds 0 hr_pos),
    hQ_tend (Metric.closedBall_mem_nhds 0 hr_pos)] with z hzC hzu hzQ
  have hm := hr_mvt (normalizedLimitSolution i₀ δ c z) (limitQuinticApprox i₀ δ c z)
    (by simpa [Real.dist_eq] using hzu) (by simpa [Real.dist_eq] using hzQ)
  rw [Real.norm_eq_abs] at hzC ⊢; linarith

/-- Full two-sided `𝓝 0` little-`o(z^5)` corollary for the canonical solution
`normalizedLimitSolution i₀ δ c`. -/
theorem isLittleO_normalizedLimitSolution_sub_limitQuinticApprox {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    (h0 : 0 ≤ δ * c) (hlt : δ * c < enthalpyCapacity i₀) :
    (fun z ↦ normalizedLimitSolution i₀ δ c z - limitQuinticApprox i₀ δ c z)
      =o[𝓝 0] (fun z ↦ z ^ 5) :=
  (isBigO_normalizedLimitSolution_sub_limitQuinticApprox hi₀ h0 hlt).trans_isLittleO
    (isLittleO_pow_pow (by decide))

end AsymptoticExpansions

/-! ### 4. Quartic Formula Disproof and Joint Parabolic Boundary-Layer Witness -/

section CounterexampleAndWitness

/-- Quartic polynomial `δ * c * (z + (6/25) * (1 / (2 i₀)) * (4 U² / 3) * z⁴)` with free-stream
velocity `U` and fourth-power height term `z⁴`. -/
noncomputable def literalTheo1Approx (i₀ δ c U z : ℝ) : ℝ :=
  δ * c * (z + (6 / 25) * (1 / (2 * i₀)) * (4 * U ^ 2 / 3) * z ^ 4)

theorem literalTheo1Approx_def (i₀ δ c U z : ℝ) :
    literalTheo1Approx i₀ δ c U z =
      δ * c * (z + (6 / 25) * (1 / (2 * i₀)) * (4 * U ^ 2 / 3) * z ^ 4) := rfl

@[simp, grind =]
theorem literalTheo1Approx_zero (i₀ δ c U : ℝ) : literalTheo1Approx i₀ δ c U 0 = 0 := by
  simp [literalTheo1Approx_def]

/-- Exact leading-order discrepancy of `literalTheo1Approx`: for every `0 < i₀` and any solution
`u` of `IsNormalizedLimitODESolution i₀ δ c u`, `(u z - literalTheo1Approx i₀ δ c U z) / z^3`
converges as `z → 0⁺` to `(δ * c) ^ 3 / (25 * i₀)`. -/
theorem tendsto_sub_literalTheo1Approx_div_pow_three {i₀ δ c : ℝ} (hi₀ : 0 < i₀) (U : ℝ)
    {u : ℝ → ℝ} (hu : IsNormalizedLimitODESolution i₀ δ c u) :
    Tendsto (fun z ↦ (u z - literalTheo1Approx i₀ δ c U z) / z ^ 3)
      (𝓝[>] 0) (𝓝 ((δ * c) ^ 3 / (25 * i₀))) := by
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 1] 0 := by
    rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one]; exact nhdsWithin_mono 0 Set.Ioi_subset_Ici_self
  have hcubic : (fun z ↦ u z - limitCubicApprox i₀ δ c z) =o[𝓝[>] 0] (fun z ↦ z ^ 3) :=
    ((isLittleO_sub_limitCubicApprox_nhdsWithin hi₀ hu).trans
      ((isLittleO_pow_pow (by decide)).mono nhdsWithin_le_nhds)).mono hle
  have hU_tend : Tendsto (fun z : ℝ ↦ (δ * c) ^ 3 / (25 * i₀) -
      (δ * c) * (6 / 25) * (1 / (2 * i₀)) * (4 * U ^ 2 / 3) * z)
      (𝓝[>] 0) (𝓝 ((δ * c) ^ 3 / (25 * i₀))) := by
    have hc : Continuous (fun z : ℝ ↦ (δ * c) ^ 3 / (25 * i₀) -
        (δ * c) * (6 / 25) * (1 / (2 * i₀)) * (4 * U ^ 2 / 3) * z) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsum := hcubic.tendsto_div_nhds_zero.add hU_tend
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  have hsplit : limitCubicApprox i₀ δ c z - literalTheo1Approx i₀ δ c U z =
      ((δ * c) ^ 3 / (25 * i₀) -
        (δ * c) * (6 / 25) * (1 / (2 * i₀)) * (4 * U ^ 2 / 3) * z) * z ^ 3 := by
    rw [limitCubicApprox_def, literalTheo1Approx_def]; field_simp [hi₀.ne']; ring
  have hd := add_div (u z - limitCubicApprox i₀ δ c z)
    (limitCubicApprox i₀ δ c z - literalTheo1Approx i₀ δ c U z) (z ^ 3)
  have heq : (u z - limitCubicApprox i₀ δ c z) +
      (limitCubicApprox i₀ δ c z - literalTheo1Approx i₀ δ c U z) =
      u z - literalTheo1Approx i₀ δ c U z := by ring
  change (u z - limitCubicApprox i₀ δ c z) / z ^ 3 + ((δ * c) ^ 3 / (25 * i₀) -
    (δ * c) * (6 / 25) * (1 / (2 * i₀)) * (4 * U ^ 2 / 3) * z) =
    (u z - literalTheo1Approx i₀ δ c U z) / z ^ 3
  rw [← mul_div_cancel_right₀ ((δ * c) ^ 3 / (25 * i₀) -
    (δ * c) * (6 / 25) * (1 / (2 * i₀)) * (4 * U ^ 2 / 3) * z) (pow_ne_zero 3 hz.ne'),
    ← hsplit, ← hd, heq]

/-- For every `0 < i₀`, `0 < δ`, `0 < c`, and `U : ℝ`, `u z - literalTheo1Approx i₀ δ c U z` is
not `o(z^3)` on `[0, 1]`. -/
theorem not_isLittleO_sub_literalTheo1Approx_pow_three {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    (hδ : 0 < δ) (hc : 0 < c) (U : ℝ) {u : ℝ → ℝ} (hu : IsNormalizedLimitODESolution i₀ δ c u) :
    ¬ ((fun z ↦ u z - literalTheo1Approx i₀ δ c U z) =o[𝓝[Set.Icc 0 1] 0] (fun z ↦ z ^ 3)) := by
  intro ho
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 1] 0 := by
    rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one]; exact nhdsWithin_mono 0 Set.Ioi_subset_Ici_self
  have heq : (δ * c) ^ 3 / (25 * i₀) = 0 := tendsto_nhds_unique
    (tendsto_sub_literalTheo1Approx_div_pow_three hi₀ U hu) (ho.mono hle).tendsto_div_nhds_zero
  exact (by positivity : 0 < (δ * c) ^ 3 / (25 * i₀)).ne' heq

/-- For every `0 < i₀`, `0 < δ`, `0 < c`, and `U : ℝ`, `u z - literalTheo1Approx i₀ δ c U z` is
not `o(z^5)` on `[0, 1]`. -/
theorem not_isLittleO_sub_literalTheo1Approx_pow_five {i₀ δ c : ℝ} (hi₀ : 0 < i₀)
    (hδ : 0 < δ) (hc : 0 < c) (U : ℝ) {u : ℝ → ℝ} (hu : IsNormalizedLimitODESolution i₀ δ c u) :
    ¬ ((fun z ↦ u z - literalTheo1Approx i₀ δ c U z) =o[𝓝[Set.Icc 0 1] 0] (fun z ↦ z ^ 5)) :=
  fun ho ↦ not_isLittleO_sub_literalTheo1Approx_pow_three hi₀ hδ hc U hu
    (ho.trans ((isLittleO_pow_pow (by decide)).mono nhdsWithin_le_nhds))

private lemma one_lt_enthalpyCapacity_one : (1 : ℝ) < enthalpyCapacity 1 := by
  rw [enthalpyCapacity_def]
  have hsqrt_ge : (5 / 4 : ℝ) ≤ Real.sqrt (2 * 1) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hpot_mono := (strictMonoOn_enthalpyPotential zero_lt_one).monotoneOn
    ⟨by linarith [hsqrt_ge], hsqrt_ge⟩
    ⟨(neg_nonpos.mpr (Real.sqrt_nonneg _)).trans (Real.sqrt_nonneg _), le_rfl⟩ hsqrt_ge
  have hint_01 : (21 / 25 : ℝ) ≤ ∫ v in (0 : ℝ)..1, (1 - v ^ 2 / (2 * 1)) ^ ((6 : ℝ) / 25) := by
    rw [show (21 / 25 : ℝ) = ∫ _ in (0 : ℝ)..1, (21 / 25 : ℝ) from by simp]
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      ((continuous_potentialIntegrand 1).intervalIntegrable 0 1) fun v hv ↦ ?_
    have hv_sq : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
    have hrpow : ((21 / 25 : ℝ) ^ 4) ^ ((6 : ℝ) / 25) ≤ (1 - v ^ 2 / (2 * 1)) ^ ((6 : ℝ) / 25) :=
      Real.rpow_le_rpow (by positivity)
        (by linarith [show (21 / 25 : ℝ) ^ 4 < 1 / 2 by norm_num]) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hrpow
    exact (Real.self_le_rpow_of_le_one (x := (21 / 25 : ℝ)) (y := (4 : ℕ) * ((6 : ℝ) / 25))
      (by norm_num) (by norm_num) (by norm_num)).trans hrpow
  have hint_12 :
      (1 / 6 : ℝ) ≤ ∫ v in (1 : ℝ)..(5 / 4), (1 - v ^ 2 / (2 * 1)) ^ ((6 : ℝ) / 25) := by
    rw [show (1 / 6 : ℝ) = ∫ _ in (1 : ℝ)..(5 / 4 : ℝ), (2 / 3 : ℝ) from by
      simp [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      ((continuous_potentialIntegrand 1).intervalIntegrable 1 (5 / 4)) fun v hv ↦ ?_
    have hv_sq : v ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by nlinarith [hv.1, hv.2]
    have hrpow : ((2 / 3 : ℝ) ^ 4) ^ ((6 : ℝ) / 25) ≤ (1 - v ^ 2 / (2 * 1)) ^ ((6 : ℝ) / 25) :=
      Real.rpow_le_rpow (by positivity)
        (by linarith [show (2 / 3 : ℝ) ^ 4 ≤ 1 - (5 / 4 : ℝ) ^ 2 / (2 * 1) by norm_num])
        (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hrpow
    exact (Real.self_le_rpow_of_le_one (x := (2 / 3 : ℝ)) (y := (4 : ℕ) * ((6 : ℝ) / 25))
      (by norm_num) (by norm_num) (by norm_num)).trans hrpow
  have hsplit : enthalpyPotential 1 (5 / 4) =
      (∫ v in (0 : ℝ)..1, (1 - v ^ 2 / (2 * 1)) ^ ((6 : ℝ) / 25)) +
        ∫ v in (1 : ℝ)..(5 / 4), (1 - v ^ 2 / (2 * 1)) ^ ((6 : ℝ) / 25) := by
    rw [enthalpyPotential_def]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_potentialIntegrand 1).intervalIntegrable 0 1)
      ((continuous_potentialIntegrand 1).intervalIntegrable 1 (5 / 4))).symm
  exact (by linarith : (1 : ℝ) < enthalpyPotential 1 (5 / 4)).trans_le hpot_mono

/-- On the bounded open convex parabolic domain `D = planarDomain L h` with
`h = parabolicUpperProfile L δ₀ H` (`L = 10`, `δ₀ = 1/20`, `H = 1/10`) and smooth stratified
density `ρ(x, y) = ρ₀ (1 + β y)` (`ρ₀ = 1`, `β = 1`), setting `i₀ = 1`, `c₁ = 1`, `c = 1`, and
`U = normalizedLimitSolution 1 (δ_Dor (L / 2)) 1 1 > 0` yields a `C^∞` Dorodnitzyn diffeomorphism
onto `dorodnitzynImageDomain c₁ U i₀ L ρ h` and a `C²` velocity field
`u(ℓ, s) = normalizedLimitSolution i₀ 1 c s` satisfying both `SatisfiesSecondOrderRelation2D` and
`SatisfiesFirstOrderODE2D`, whose vertical fibers solve `IsNormalizedLimitODESolution`, satisfy the
`o(z^5)` quintic expansion, and refute `literalTheo1Approx`. -/
theorem exists_convex_parabolic_dorodnitzyn_boundary_layer_witness :
    let L : ℝ := 10
    let δ₀ : ℝ := 1 / 20
    let H : ℝ := 1 / 10
    let ρ₀ : ℝ := 1
    let β : ℝ := 1
    let c₁ : ℝ := 1
    let i₀ : ℝ := 1
    let c : ℝ := 1
    let h := parabolicUpperProfile L δ₀ H
    let ρ := stratifiedDensity ρ₀ β
    let δ_Dor : ℝ → ℝ := dorodnitzynUpperBoundary ρ h
    let U : ℝ := normalizedLimitSolution i₀ (δ_Dor (L / 2)) c 1
    let u : ℝ × ℝ → ℝ := fun q ↦ normalizedLimitSolution i₀ 1 c q.2
    0 < U ∧ U ^ 2 < 2 * i₀ ∧
    IsUpperBoundaryProfile L δ₀ H (L / 2) h ∧
    Convex ℝ (planarDomain L h) ∧
    (∃ D3 : Set (EuclideanSpace ℝ (Fin 3)),
      IsOpen D3 ∧ Bornology.IsBounded D3 ∧ planeSliceEmbed ⁻¹' D3 = planarDomain L h) ∧
    (∃ ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      ψ.source = planarDomain L h ∧
      ψ.target = dorodnitzynImageDomain c₁ U i₀ L ρ h ∧
      (∀ p, ψ p = dorodnitzynMap c₁ U i₀ ρ p) ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧
      ContDiffOn ℝ ∞ ψ.symm ψ.target) ∧
    (ContDiffOn ℝ 2 (u ∘ dorodnitzynMap c₁ U i₀ ρ) (planarDomain L h)) ∧
    (∀ q ∈ dorodnitzynMap c₁ U i₀ ρ '' planarDomain L h,
      0 < partialSnd u q ∧ (u q) ^ 2 < 2 * i₀ ∧
      SatisfiesSecondOrderRelation2D i₀ u q ∧ SatisfiesFirstOrderODE2D i₀ c u q) ∧
    (∀ ℓ ∈ Set.Ioo 0 (enthalpyScale c₁ U i₀ * L),
      Tendsto (fun s ↦ u (ℓ, s)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun s ↦ partialSnd u (ℓ, s)) (𝓝[>] 0) (𝓝 c)) ∧
    (∀ x ∈ Set.Ioo 0 L,
      IsNormalizedLimitODESolution i₀ (δ_Dor x) c
        (fun z ↦ u (dorodnitzynFirst c₁ U i₀ (x, 0), δ_Dor x * z)) ∧
      ((fun z ↦ u (dorodnitzynFirst c₁ U i₀ (x, 0), δ_Dor x * z) -
          limitQuinticApprox i₀ (δ_Dor x) c z) =o[𝓝[Set.Icc 0 1] 0] (fun z ↦ z ^ 5)) ∧
      ¬ ((fun z ↦ u (dorodnitzynFirst c₁ U i₀ (x, 0), δ_Dor x * z) -
          literalTheo1Approx i₀ (δ_Dor x) c U z) =o[𝓝[Set.Icc 0 1] 0]
            (fun z ↦ z ^ 5))) := by
  intro L δ₀ H ρ₀ β c₁ i₀ c h ρ δ_Dor U u
  have hL : (0 : ℝ) < L := by norm_num [L]
  have hδ₀ : (0 : ℝ) < δ₀ := by norm_num [δ₀]
  have hδH : δ₀ < H := by norm_num [δ₀, H]
  have hρ₀ : (0 : ℝ) < ρ₀ := by norm_num [ρ₀]
  have hβ : (0 : ℝ) < β := by norm_num [β]
  have hc₁ : (0 : ℝ) < c₁ := by norm_num [c₁]
  have hi₀ : (0 : ℝ) < i₀ := by norm_num [i₀]
  have hc : (0 : ℝ) < c := by norm_num [c]
  have hprof := isUpperBoundaryProfile_parabolicUpperProfile hL hδ₀ hδH
  have h1_lt_cap : (1 : ℝ) * c < enthalpyCapacity i₀ := by
    simpa [i₀, c] using one_lt_enthalpyCapacity_one
  have hδ_Dor_eval : ∀ x : ℝ, δ_Dor x = ρ₀ * (h x + β * (h x) ^ 2 / 2) := fun x ↦ by
    dsimp [δ_Dor]
    rw [dorodnitzynUpperBoundary_eq_dorodnitzynSecond, dorodnitzynSecond_stratifiedDensity]
  have hδ_Dor_pos : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 < δ_Dor x := fun x hx ↦ by
    rw [hδ_Dor_eval x]; have := hprof.pos_on_Icc hx; positivity
  have hδ_Dor_lt_one : ∀ x ∈ Set.Icc (0 : ℝ) L, δ_Dor x < 1 := fun x hx ↦ by
    rw [hδ_Dor_eval x]
    have hsq_le := pow_le_pow_left₀ (hprof.pos_on_Icc hx).le (hprof.le_max hx) 2
    have hbound : ρ₀ * (h x + β * (h x) ^ 2 / 2) ≤ ρ₀ * (H + β * H ^ 2 / 2) := by
      gcongr; exact hprof.le_max hx
    have hval : ρ₀ * (H + β * H ^ 2 / 2) = 105 / 1000 := by norm_num [ρ₀, β, H]
    linarith
  have hδ_Dor_lt_cap : ∀ x ∈ Set.Icc (0 : ℝ) L, δ_Dor x * c < enthalpyCapacity i₀ := fun x hx ↦
    (mul_lt_mul_of_pos_right (hδ_Dor_lt_one x hx) hc).trans h1_lt_cap
  have hmid_mem : L / 2 ∈ Set.Icc (0 : ℝ) L := ⟨by linarith, by linarith⟩
  have hU_pos : 0 < U :=
    normalizedLimitSolution_pos hi₀ (mul_pos (hδ_Dor_pos _ hmid_mem) hc)
      (hδ_Dor_lt_cap _ hmid_mem) ⟨zero_lt_one, le_rfl⟩
  have hU_sub : U ^ 2 < 2 * i₀ :=
    (enthalpyPotential_normalizedLimitSolution hi₀ (mul_pos (hδ_Dor_pos _ hmid_mem) hc).le
      (hδ_Dor_lt_cap _ hmid_mem) ⟨zero_le_one, le_rfl⟩).1
  let ψ := parabolicStratifiedDiffeomorph hL hδ₀ hδH hc₁ hi₀ hU_sub hρ₀ hβ
  have hψ_props := contDiffOn_parabolicStratifiedDiffeomorph_symm hL hδ₀ hδH hc₁ hi₀ hU_sub hρ₀ hβ
  have hsol_1 := isNormalizedLimitODESolution_normalizedLimitSolution hi₀ (by positivity) h1_lt_cap
  have himg_eq : dorodnitzynMap c₁ U i₀ ρ '' planarDomain L h =
      dorodnitzynImageDomain c₁ U i₀ L ρ h :=
    dorodnitzynMap_image_planarDomain hc₁ hi₀ hU_sub
      (fun _ hx ↦ hprof.pos_on_Icc (Set.Ioo_subset_Icc_self hx))
      (fun _ hx ↦ parabolic_vertical_subset_stratifiedSlab hL hδ₀ hδH hβ hx)
      ((contDiffOn_stratifiedDensity ρ₀ β (stratifiedSlab β H)).continuousOn)
      fun _ hp ↦ stratifiedDensity_pos hρ₀ hβ hp
  have hκ : 0 < enthalpyScale c₁ U i₀ := enthalpyScale_pos hc₁ hi₀ hU_sub
  have hq_snd_mem : ∀ q ∈ dorodnitzynImageDomain c₁ U i₀ L ρ h, q.2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro ⟨ℓ, s⟩ hq
    rw [mem_dorodnitzynImageDomain] at hq
    have hx_mem : ℓ / enthalpyScale c₁ U i₀ ∈ Set.Icc (0 : ℝ) L :=
      ⟨(div_pos hq.1 hκ).le, ((div_lt_iff₀ hκ).mpr (by linarith [hq.2.1])).le⟩
    exact ⟨hq.2.2.1.le, (hq.2.2.2.trans (hδ_Dor_lt_one _ hx_mem)).le⟩
  obtain ⟨V, hV_open, hV_sub, hV_cd⟩ :=
    contDiffOn_normalizedLimitSolution_open (n := 2) hi₀ (by positivity) h1_lt_cap
  have hu_pull : ContDiffOn ℝ 2 (u ∘ dorodnitzynMap c₁ U i₀ ρ) (planarDomain L h) := by
    have hdor_cd : ContDiffOn ℝ 2 (dorodnitzynMap c₁ U i₀ ρ) (planarDomain L h) :=
      (contDiffOn_dorodnitzynMap c₁ U i₀ (isOpen_stratifiedSlab β H)
        (fun _ hp ↦ stratifiedSlab_uIcc_subset hβ hprof.max_pos.le hp)
        ((contDiffOn_stratifiedDensity ρ₀ β (stratifiedSlab β H)).of_le le_top)).mono
        (planarDomain_subset_ambient
          fun _ hx ↦ parabolic_vertical_subset_stratifiedSlab hL hδ₀ hδH hβ hx)
    have hV_prod : ContDiffOn ℝ 2 u (Set.univ ×ˢ V) :=
      hV_cd.comp contDiffOn_snd fun _ hmem ↦ hmem.2
    have hmaps_V : Set.MapsTo (dorodnitzynMap c₁ U i₀ ρ) (planarDomain L h) (Set.univ ×ˢ V) :=
      fun p hp ↦ ⟨trivial, hV_sub (hq_snd_mem _ (by rw [← himg_eq]; exact ⟨p, hp, rfl⟩))⟩
    exact hV_prod.comp hdor_cd hmaps_V
  have hu_sub : ∀ q ∈ dorodnitzynMap c₁ U i₀ ρ '' planarDomain L h, (u q) ^ 2 < 2 * i₀ :=
    fun q hq ↦ hsol_1.2.2.1 q.2 (hq_snd_mem q (himg_eq ▸ hq))
  have hu_lim : ∀ ℓ ∈ Set.Ioo 0 (enthalpyScale c₁ U i₀ * L),
      Tendsto (fun s ↦ u (ℓ, s)) (𝓝[>] 0) (𝓝 0) := fun ℓ _ ↦ by
    have ht := (contDiffAt_normalizedLimitSolution_zero (n := 2) hi₀ (by positivity)
      h1_lt_cap).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [hsol_1.2.1] at ht
  have hdu_lim : ∀ ℓ ∈ Set.Ioo 0 (enthalpyScale c₁ U i₀ * L),
      Tendsto (fun s ↦ partialSnd u (ℓ, s)) (𝓝[>] 0) (𝓝 c) := fun ℓ _ ↦ by
    have hd0 : deriv (normalizedLimitSolution i₀ 1 c) 0 = c := by
      simpa [hsol_1.2.1, enthalpyFactor_zero] using
        (hasDerivAt_normalizedLimitSolution_of_mem hi₀ (by positivity) h1_lt_cap
          ⟨le_rfl, zero_le_one⟩).deriv
    have hfn : (fun s ↦ partialSnd u (ℓ, s)) = deriv (normalizedLimitSolution i₀ 1 c) := by
      ext s; rw [partialSnd_def]
    have ht : Tendsto (deriv (normalizedLimitSolution i₀ 1 c)) (𝓝[>] 0)
        (𝓝 (deriv (normalizedLimitSolution i₀ 1 c) 0)) :=
      ((contDiffAt_normalizedLimitSolution_zero (n := 2) hi₀ (by positivity)
        h1_lt_cap).derivWithin (m := 1) (by norm_num)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    rw [hfn]
    rwa [hd0] at ht
  have hequiv := satisfiesSecondOrderRelation2D_iff_firstOrderODE2D hc₁ hi₀ hU_sub
    (hprof.continuousOn_Icc.mono Set.Ioo_subset_Icc_self)
    (fun _ hx ↦ hprof.pos_on_Icc (Set.Ioo_subset_Icc_self hx))
    (isOpen_stratifiedSlab β H)
    (fun _ hp ↦ stratifiedSlab_uIcc_subset hβ hprof.max_pos.le hp)
    (fun _ hx ↦ parabolic_vertical_subset_stratifiedSlab hL hδ₀ hδH hβ hx)
    ((contDiffOn_stratifiedDensity ρ₀ β (stratifiedSlab β H)).of_le le_top)
    (fun _ hp ↦ stratifiedDensity_pos hρ₀ hβ hp) hu_pull hu_sub hu_lim hdu_lim
  have hode_all : ∀ q ∈ dorodnitzynMap c₁ U i₀ ρ '' planarDomain L h,
      SatisfiesFirstOrderODE2D i₀ c u q := fun q hq ↦ by
    rw [satisfiesFirstOrderODE2D_def, partialSnd_def]
    simpa [one_mul] using (hasDerivAt_normalizedLimitSolution_of_mem hi₀ (by positivity)
      h1_lt_cap (hq_snd_mem q (himg_eq ▸ hq))).deriv
  have hrel_all := hequiv.mpr hode_all
  refine ⟨hU_pos, hU_sub, hprof, convex_planarDomain_parabolicUpperProfile hδH.le,
    exists_isOpen_isBounded_preimage_eq_planarDomain
      (hprof.continuousOn_Icc.mono Set.Ioo_subset_Icc_self)
      (fun _ hx ↦ hprof.le_max (Set.Ioo_subset_Icc_self hx)),
    ⟨ψ, rfl, rfl, fun _ ↦ rfl, hψ_props.2.2.2.1, hψ_props.2.2.2.2⟩,
    hu_pull, fun q hq ↦ ⟨?_, hu_sub q hq, hrel_all q hq, hode_all q hq⟩,
    fun ℓ hℓ ↦ ⟨hu_lim ℓ hℓ, hdu_lim ℓ hℓ⟩, fun x hx ↦ ?_⟩
  · have hode_q := hode_all q hq
    rw [satisfiesFirstOrderODE2D_def] at hode_q
    rw [hode_q]
    exact mul_pos hc (enthalpyFactor_pos hi₀ (hu_sub q hq))
  · have hx_Icc : x ∈ Set.Icc (0 : ℝ) L := Set.Ioo_subset_Icc_self hx
    have hδx_pos : 0 < δ_Dor x := hδ_Dor_pos x hx_Icc
    have hδx_lt1 : δ_Dor x < 1 := hδ_Dor_lt_one x hx_Icc
    have hmaps : Set.MapsTo (fun z : ℝ ↦ δ_Dor x * z) (Set.Icc 0 1) (Set.Icc 0 1) :=
      fun z hz ↦ ⟨mul_nonneg hδx_pos.le hz.1,
        (mul_le_of_le_one_right hδx_pos.le hz.2).trans hδx_lt1.le⟩
    have hslice_sol : IsNormalizedLimitODESolution i₀ (δ_Dor x) c
        (fun z ↦ u (dorodnitzynFirst c₁ U i₀ (x, 0), δ_Dor x * z)) := by
      refine ⟨hsol_1.1.comp (continuous_const.mul continuous_id).continuousOn hmaps,
        by simp [u, hsol_1.2.1], fun z hz ↦ hsol_1.2.2.1 (δ_Dor x * z) (hmaps hz), fun z hz ↦ ?_⟩
      have hcomp : HasDerivAt (fun t : ℝ ↦ normalizedLimitSolution i₀ 1 c (δ_Dor x * t))
          (1 * c * enthalpyFactor i₀ (normalizedLimitSolution i₀ 1 c (δ_Dor x * z)) * δ_Dor x) z :=
        (hasDerivAt_normalizedLimitSolution_of_mem hi₀ (by positivity) h1_lt_cap
          (hmaps hz)).comp z (by simpa using (hasDerivAt_id z).const_mul (δ_Dor x))
      have hcomp_w := hcomp.hasDerivWithinAt (s := Set.Icc 0 1)
      have hmul_eq : 1 * c * enthalpyFactor i₀ (normalizedLimitSolution i₀ 1 c (δ_Dor x * z)) *
          δ_Dor x = δ_Dor x * c * enthalpyFactor i₀
          (normalizedLimitSolution i₀ 1 c (δ_Dor x * z)) := by ring
      rwa [hmul_eq] at hcomp_w
    exact ⟨hslice_sol, isLittleO_sub_limitQuinticApprox_nhdsWithin hi₀ hslice_sol,
      not_isLittleO_sub_literalTheo1Approx_pow_five hi₀ hδx_pos hc U hslice_sol⟩

end CounterexampleAndWitness

end Papers.arxiv_2201_00282
