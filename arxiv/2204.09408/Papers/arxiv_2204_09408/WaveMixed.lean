module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "Curvilinear
   parallelogram identity and mean-value property for a semilinear hyperbolic equation of
   second-order", arXiv:2204.09408, https://arxiv.org/abs/2204.09408, DOI:
   https://doi.org/10.32523/2077-9879-2024-15-2-61-74. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09408.WaveGoursat
public import Papers.arxiv_2204_09408.QuadrantExtension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First Mixed Problem for the 1D Wave Equation (Section 5.1.3)

This module formalizes Section 5.1.3 (Eqs. (5.3)–(5.5), Fig. 3, and the boundary matching
conditions at line 411) of `char_pal_gen.tex`.

## Main declarations

* `firstQuad`, `openFirstQuad`, `waveMixedUpper`, `waveMixedLower`: first-quadrant domains and
  upper/lower characteristic sectors divided by `x₂ = a x₁`.
* `waveMixedUpperSol`, `waveMixedLowerSol`, `waveMixedSol`: explicit solution formulas (5.4) and
  (5.5) in the upper (`x₂ ≥ a x₁`) and lower (`x₂ < a x₁`) regions.
* `IsWaveMixedMatching`: exact `C²([0, ∞)²)` boundary matching conditions `μ(0) = φ(0)`,
  `μ'(0) = ψ(0)`, and `μ''(0) = a² φ''(0) + f(0, 0)`.
* `waveTriangleIntegral_eq`: 1D calculus identity converting the characteristic-triangle integral
  in `(τ, ξ)` into the characteristic-coordinate double integral in `(z₁, z₂)`.
* `waveMixed_representation_upper`, `waveMixed_representation_lower`, `waveMixed_representation`,
  `waveMixed_unique`: derivation of Eqs. (5.4)–(5.5) and uniqueness for `C²` solutions.
* `waveMixed_matching_necessary`, `waveMixed_classical_solution`, `waveMixed_matching_iff`:
  necessary and sufficient matching conditions for classical `C²([0, ∞)²)` solvability of
  Eq. (5.3).

## Formalization Notes

* In `char_pal_gen.tex` lines 382–383, Eq. (5.3) literally prints
  `u(0, x₂) = φ(x₁)` for `x₁ > 0` and `u(x₁, 0) = μ(x₁)` for `x₂ > 0`; this module formalizes
  the mathematically intended conditions `u(0, x₂) = φ(x₂)` (`x₂ > 0`),
  `∂_{x₁} u(0, x₂) = ψ(x₂)` (`x₂ > 0`), and `u(x₁, 0) = μ(x₁)` (`x₁ > 0`), consistent with
  Fig. 3 and Eqs. (5.4)–(5.5).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09408

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Domains and explicit solution formulas (Eqs. (5.3)–(5.5)) -/

section DomainsAndFormulas

/-- Closed first quadrant `[0, ∞) × [0, ∞)` for the first mixed problem (5.3). -/
def firstQuad : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0

/-- Open first quadrant `(0, ∞) × (0, ∞)` where Eq. (5.3) holds. -/
def openFirstQuad : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

/-- Upper characteristic sector `{x | 0 < x.1 ∧ a * x.1 < x.2}` (`x₂ - a x₁ > 0`). -/
def waveMixedUpper (a : ℝ) : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ a * x.1 < x.2}

/-- Lower characteristic sector `{x | 0 < x.2 ∧ x.2 < a * x.1}` (`x₂ - a x₁ < 0`). -/
def waveMixedLower (a : ℝ) : Set (ℝ × ℝ) := {x | 0 < x.2 ∧ x.2 < a * x.1}

@[simp]
theorem mem_firstQuad_iff (x : ℝ × ℝ) : x ∈ firstQuad ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 := by
  rfl

@[simp]
theorem mem_openFirstQuad_iff (x : ℝ × ℝ) : x ∈ openFirstQuad ↔ 0 < x.1 ∧ 0 < x.2 := by
  rfl

@[simp]
theorem mem_waveMixedUpper_iff (a : ℝ) (x : ℝ × ℝ) :
    x ∈ waveMixedUpper a ↔ 0 < x.1 ∧ a * x.1 < x.2 := by
  rfl

@[simp]
theorem mem_waveMixedLower_iff (a : ℝ) (x : ℝ × ℝ) :
    x ∈ waveMixedLower a ↔ 0 < x.2 ∧ x.2 < a * x.1 := by
  rfl

/-- `openFirstQuad` is open. -/
theorem isOpen_openFirstQuad : IsOpen openFirstQuad :=
  isOpen_Ioi.prod isOpen_Ioi

/-- `openFirstQuad ⊆ firstQuad`. -/
theorem openFirstQuad_subset_firstQuad : openFirstQuad ⊆ firstQuad :=
  Set.prod_mono Ioi_subset_Ici_self Ioi_subset_Ici_self

/-- `firstQuad` has unique derivatives everywhere. -/
theorem uniqueDiffOn_firstQuad : UniqueDiffOn ℝ firstQuad :=
  (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)

/-- `firstQuad` lies in the closure of `openFirstQuad`. -/
theorem firstQuad_subset_closure_openFirstQuad : firstQuad ⊆ closure openFirstQuad := by
  rw [firstQuad, openFirstQuad, closure_prod_eq, closure_Ioi]

/-- Explicit d'Alembert formula (5.4) in the upper sector `x₂ ≥ a x₁`. -/
def waveMixedUpperSol (a : ℝ) (f : ℝ × ℝ → ℝ) (φ ψ : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  (φ (x.2 - a * x.1) + φ (x.2 + a * x.1)) / 2 +
    (2 * a)⁻¹ * (∫ ξ in (x.2 - a * x.1)..(x.2 + a * x.1), ψ ξ) +
    (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..x.1,
      ∫ ξ in (x.2 - a * (x.1 - τ))..(x.2 + a * (x.1 - τ)), f (τ, ξ)

theorem waveMixedUpperSol_def (a : ℝ) (f : ℝ × ℝ → ℝ) (φ ψ : ℝ → ℝ) :
    waveMixedUpperSol a f φ ψ = fun x ↦
      (φ (x.2 - a * x.1) + φ (x.2 + a * x.1)) / 2 +
        (2 * a)⁻¹ * (∫ ξ in (x.2 - a * x.1)..(x.2 + a * x.1), ψ ξ) +
        (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..x.1,
          ∫ ξ in (x.2 - a * (x.1 - τ))..(x.2 + a * (x.1 - τ)), f (τ, ξ) := by
  rfl

@[simp]
theorem waveMixedUpperSol_apply (a : ℝ) (f : ℝ × ℝ → ℝ) (φ ψ : ℝ → ℝ) (x : ℝ × ℝ) :
    waveMixedUpperSol a f φ ψ x =
      (φ (x.2 - a * x.1) + φ (x.2 + a * x.1)) / 2 +
        (2 * a)⁻¹ * (∫ ξ in (x.2 - a * x.1)..(x.2 + a * x.1), ψ ξ) +
        (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..x.1,
          ∫ ξ in (x.2 - a * (x.1 - τ))..(x.2 + a * (x.1 - τ)), f (τ, ξ) := by
  rfl

/-- Explicit mixed-problem solution formula (5.5) in the lower sector `x₂ < a x₁`. -/
def waveMixedLowerSol (a : ℝ) (f : ℝ × ℝ → ℝ) (φ ψ μ : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  μ (x.1 - x.2 / a) + (φ (a * x.1 + x.2) - φ (a * x.1 - x.2)) / 2 +
    (2 * a)⁻¹ * (∫ ξ in (a * x.1 - x.2)..(a * x.1 + x.2), ψ ξ) +
    (2 * a)⁻¹ * (∫ τ in (0 : ℝ)..(x.2 / a),
      ∫ ξ in (a * x.1 - x.2 + a * τ)..(a * x.1 + x.2 - a * τ), f (τ, ξ)) -
    (4 * a ^ 2)⁻¹ * ∫ y₁ in (a * x.1 - x.2)..(x.2 - a * x.1),
      ∫ y₂ in (a * x.1 - x.2)..(a * x.1 + x.2), f (waveGammaInv a (y₁, y₂))

theorem waveMixedLowerSol_def (a : ℝ) (f : ℝ × ℝ → ℝ) (φ ψ μ : ℝ → ℝ) :
    waveMixedLowerSol a f φ ψ μ = fun x ↦
      μ (x.1 - x.2 / a) + (φ (a * x.1 + x.2) - φ (a * x.1 - x.2)) / 2 +
        (2 * a)⁻¹ * (∫ ξ in (a * x.1 - x.2)..(a * x.1 + x.2), ψ ξ) +
        (2 * a)⁻¹ * (∫ τ in (0 : ℝ)..(x.2 / a),
          ∫ ξ in (a * x.1 - x.2 + a * τ)..(a * x.1 + x.2 - a * τ), f (τ, ξ)) -
        (4 * a ^ 2)⁻¹ * ∫ y₁ in (a * x.1 - x.2)..(x.2 - a * x.1),
          ∫ y₂ in (a * x.1 - x.2)..(a * x.1 + x.2), f (waveGammaInv a (y₁, y₂)) := by
  rfl

@[simp]
theorem waveMixedLowerSol_apply (a : ℝ) (f : ℝ × ℝ → ℝ) (φ ψ μ : ℝ → ℝ) (x : ℝ × ℝ) :
    waveMixedLowerSol a f φ ψ μ x =
      μ (x.1 - x.2 / a) + (φ (a * x.1 + x.2) - φ (a * x.1 - x.2)) / 2 +
        (2 * a)⁻¹ * (∫ ξ in (a * x.1 - x.2)..(a * x.1 + x.2), ψ ξ) +
        (2 * a)⁻¹ * (∫ τ in (0 : ℝ)..(x.2 / a),
          ∫ ξ in (a * x.1 - x.2 + a * τ)..(a * x.1 + x.2 - a * τ), f (τ, ξ)) -
        (4 * a ^ 2)⁻¹ * ∫ y₁ in (a * x.1 - x.2)..(x.2 - a * x.1),
          ∫ y₂ in (a * x.1 - x.2)..(a * x.1 + x.2), f (waveGammaInv a (y₁, y₂)) := by
  rfl

/-- Combined explicit solution of the first mixed problem (5.3) on the first quadrant. -/
def waveMixedSol (a : ℝ) (f : ℝ × ℝ → ℝ) (φ ψ μ : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  if 0 ≤ x.2 - a * x.1 then waveMixedUpperSol a f φ ψ x else waveMixedLowerSol a f φ ψ μ x

theorem waveMixedSol_def (a : ℝ) (f : ℝ × ℝ → ℝ) (φ ψ μ : ℝ → ℝ) :
    waveMixedSol a f φ ψ μ = fun x ↦
      if 0 ≤ x.2 - a * x.1 then waveMixedUpperSol a f φ ψ x
      else waveMixedLowerSol a f φ ψ μ x := by
  rfl

@[simp]
theorem waveMixedSol_apply (a : ℝ) (f : ℝ × ℝ → ℝ) (φ ψ μ : ℝ → ℝ) (x : ℝ × ℝ) :
    waveMixedSol a f φ ψ μ x =
      if 0 ≤ x.2 - a * x.1 then waveMixedUpperSol a f φ ψ x
      else waveMixedLowerSol a f φ ψ μ x := by
  rfl

/-- Necessary and sufficient matching conditions (line 411) for `u ∈ C²([0, ∞)²)` solving
Eq. (5.3): `μ(0) = φ(0)`, `μ'(0) = ψ(0)`, and `μ''(0) = a² φ''(0) + f(0, 0)`. -/
def IsWaveMixedMatching (a : ℝ) (f : ℝ × ℝ → ℝ) (φ ψ μ : ℝ → ℝ) : Prop :=
  μ 0 = φ 0 ∧ derivWithin μ (Ici 0) 0 = ψ 0 ∧
    derivWithin (derivWithin μ (Ici 0)) (Ici 0) 0 =
      a ^ 2 * derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0 + f (0, 0)

theorem isWaveMixedMatching_iff (a : ℝ) (f : ℝ × ℝ → ℝ) (φ ψ μ : ℝ → ℝ) :
    IsWaveMixedMatching a f φ ψ μ ↔
      μ 0 = φ 0 ∧ derivWithin μ (Ici 0) 0 = ψ 0 ∧
        derivWithin (derivWithin μ (Ici 0)) (Ici 0) 0 =
          a ^ 2 * derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0 + f (0, 0) := by
  rfl

end DomainsAndFormulas

/-! ### 1D calculus bridge for characteristic-triangle integrals -/

section TriangleIntegralBridge

/-- Parametric triangle-integral change of variables for globally continuous `f`. -/
theorem waveTriangleIntegral_eq_of_continuous {a : ℝ} {f : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hf : Continuous f) (c b : ℝ) :
    (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..((b - c) / (2 * a)),
        ∫ ξ in (c + a * τ)..(b - a * τ), f (τ, ξ) =
      (4 * a ^ 2)⁻¹ * ∫ z₁ in c..b, ∫ z₂ in z₁..b, f (waveGammaInv a (z₁, z₂)) := by
  let L : ℝ → ℝ := fun β ↦ (2 * a)⁻¹ *
    ∫ τ in (0 : ℝ)..((β - c) / (2 * a)), ∫ ξ in (c + a * τ)..(β - a * τ), f (τ, ξ)
  let G : ℝ × ℝ → ℝ := fun z ↦ f (waveGammaInv a z)
  have hG_cont : Continuous G := hf.comp (contDiff_waveGammaInv a).continuous
  let R : ℝ → ℝ := fun β ↦ (4 * a ^ 2)⁻¹ * ∫ z₁ in c..β, ∫ z₂ in z₁..β, G (z₁, z₂)
  have hL_deriv : ∀ β : ℝ, HasDerivAt L
      ((2 * a)⁻¹ * ∫ τ in (0 : ℝ)..((β - c) / (2 * a)), f (τ, β - a * τ)) β := by
    intro β
    let F : ℝ × ℝ → ℝ := fun p ↦ ∫ ξ in (c + a * p.2)..(p.1 - a * p.2), f (p.2, ξ)
    let Ft : ℝ × ℝ → ℝ := fun p ↦ f (p.2, p.1 - a * p.2)
    have hF_c0 : ContDiffOn ℝ (0 : ℕ∞) F (univ : Set (ℝ × ℝ)) := by
      have hr : ContDiffOn ℝ (0 : ℕ∞) (fun p : ℝ × ℝ ↦ c + a * p.2) univ := by
        rw [WithTop.coe_zero, contDiffOn_zero]
        exact (continuous_const.add (continuous_const.mul continuous_snd)).continuousOn
      have hs : ContDiffOn ℝ (0 : ℕ∞) (fun p : ℝ × ℝ ↦ p.1 - a * p.2) univ := by
        rw [WithTop.coe_zero, contDiffOn_zero]
        exact (continuous_fst.sub (continuous_const.mul continuous_snd)).continuousOn
      have hf_ext : ContDiffOn ℝ (0 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ f (q.1.2, q.2))
          ((univ : Set (ℝ × ℝ)) ×ˢ univ) := by
        rw [WithTop.coe_zero, contDiffOn_zero]
        exact (hf.comp (continuous_fst.snd.prodMk continuous_snd)).continuousOn
      exact contDiffOn_moving_integral convex_univ uniqueDiffOn_univ convex_univ hr hs
        (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hf_ext
    have hF_cont : ContinuousOn F (univ ×ˢ univ) :=
      hF_c0.continuousOn.mono fun _ _ ↦ mem_univ _
    have hFt_cont : ContinuousOn Ft (univ ×ˢ univ) :=
      (hf.comp (continuous_snd.prodMk
        (continuous_fst.sub (continuous_const.mul continuous_snd)))).continuousOn
    have hderiv : ∀ τ ∈ (univ : Set ℝ), ∀ β' ∈ (univ : Set ℝ),
        HasDerivWithinAt (fun t ↦ F (t, τ)) (Ft (β', τ)) univ β' := by
      intro τ _ β' _
      have hsub : HasDerivAt (fun t ↦ t - a * τ) 1 β' := by
        simpa using (hasDerivAt_id' β').sub_const (a * τ)
      have hint : HasDerivAt (fun u ↦ ∫ ξ in (c + a * τ)..u, f (τ, ξ)) (f (τ, β' - a * τ))
          (β' - a * τ) :=
        intervalIntegral.integral_hasDerivAt_right
          ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
          ((hf.comp (continuous_const.prodMk continuous_id)).stronglyMeasurableAtFilter _ _)
          ((hf.comp (continuous_const.prodMk continuous_id)).continuousAt)
      exact ((hint.comp β' hsub).congr_deriv (mul_one _)).hasDerivWithinAt
    have hs_deriv : HasDerivAt (fun β' ↦ (β' - c) / (2 * a)) (2 * a)⁻¹ β := by
      have h1 := ((hasDerivAt_id' β).sub_const c).div_const (2 * a)
      simpa using h1
    have hmv := hasDerivAt_moving_rectIntegral convex_univ convex_univ ⟨0, by simp⟩
      (by simp : β ∈ interior (univ : Set ℝ)) (mem_univ _) (mem_univ _) hF_cont hFt_cont hderiv
      (.of_forall fun _ ↦ mem_univ _) (.of_forall fun _ ↦ mem_univ _)
      (hasDerivAt_const β (0 : ℝ)) hs_deriv
    have hbd : F (β, (β - c) / (2 * a)) = 0 := by
      dsimp only [F]
      have heq : c + a * ((β - c) / (2 * a)) = β - a * ((β - c) / (2 * a)) := by
        field_simp [ha.ne']
        ring
      rw [heq, intervalIntegral.integral_same]
    rw [hbd, zero_mul, mul_zero, sub_zero, zero_add] at hmv
    exact hmv.const_mul (2 * a)⁻¹
  have hR_deriv : ∀ β : ℝ, HasDerivAt R
      ((4 * a ^ 2)⁻¹ * ∫ z₁ in c..β, G (z₁, β)) β := by
    intro β
    let F₀ : ℝ × ℝ → ℝ := fun p ↦ ∫ z₂ in p.2..p.1, G (p.2, z₂)
    let Ft₀ : ℝ × ℝ → ℝ := fun p ↦ G (p.2, p.1)
    have hF₀_c0 : ContDiffOn ℝ (0 : ℕ∞) F₀ (univ : Set (ℝ × ℝ)) := by
      have hf_ext : ContDiffOn ℝ (0 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ G (q.1.2, q.2))
          ((univ : Set (ℝ × ℝ)) ×ˢ univ) := by
        rw [WithTop.coe_zero, contDiffOn_zero]
        exact (hG_cont.comp (continuous_fst.snd.prodMk continuous_snd)).continuousOn
      exact contDiffOn_moving_integral convex_univ uniqueDiffOn_univ convex_univ
        contDiffOn_snd contDiffOn_fst (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hf_ext
    have hF₀_cont : ContinuousOn F₀ (univ ×ˢ univ) :=
      hF₀_c0.continuousOn.mono fun _ _ ↦ mem_univ _
    have hFt₀_cont : ContinuousOn Ft₀ (univ ×ˢ univ) :=
      (hG_cont.comp (continuous_snd.prodMk continuous_fst)).continuousOn
    have hderiv : ∀ z₁ ∈ (univ : Set ℝ), ∀ β' ∈ (univ : Set ℝ),
        HasDerivWithinAt (fun t ↦ F₀ (t, z₁)) (Ft₀ (β', z₁)) univ β' := by
      intro z₁ _ β' _
      have hint : HasDerivAt (fun u ↦ ∫ z₂ in z₁..u, G (z₁, z₂)) (G (z₁, β')) β' :=
        intervalIntegral.integral_hasDerivAt_right
          ((hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
          ((hG_cont.comp (continuous_const.prodMk continuous_id)).stronglyMeasurableAtFilter _ _)
          ((hG_cont.comp (continuous_const.prodMk continuous_id)).continuousAt)
      exact hint.hasDerivWithinAt
    have hmv := hasDerivAt_moving_rectIntegral convex_univ convex_univ ⟨0, by simp⟩
      (by simp : β ∈ interior (univ : Set ℝ)) (mem_univ _) (mem_univ _) hF₀_cont hFt₀_cont hderiv
      (.of_forall fun _ ↦ mem_univ _) (.of_forall fun _ ↦ mem_univ _)
      (hasDerivAt_const β c) (hasDerivAt_id' β)
    have hbd : F₀ (β, β) = 0 := by
      dsimp only [F₀]
      exact intervalIntegral.integral_same
    rw [hbd, mul_one, mul_zero, sub_zero, zero_add] at hmv
    exact hmv.const_mul (4 * a ^ 2)⁻¹
  have hderiv_eq : ∀ β : ℝ,
      (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..((β - c) / (2 * a)), f (τ, β - a * τ) =
        (4 * a ^ 2)⁻¹ * ∫ z₁ in c..β, G (z₁, β) := by
    intro β
    have hpt : ∀ τ : ℝ, f (τ, β - a * τ) = G (β - 2 * a * τ, β) := fun τ ↦ by
      dsimp only [G]
      congr 1
      rw [waveGammaInv_apply]
      ext <;> dsimp only <;> field_simp [ha.ne'] <;> ring
    have hmul : (2 * a) * ∫ τ in (0 : ℝ)..((β - c) / (2 * a)), G (β - 2 * a * τ, β) =
        ∫ z₁ in c..β, G (z₁, β) := by
      have ha2 : (2 * a : ℝ) ≠ 0 := by positivity
      have hm := intervalIntegral.integral_comp_mul_left (fun u ↦ G (β - u, β)) ha2
        (a := (0 : ℝ)) (b := (β - c) / (2 * a))
      simp only [mul_zero, smul_eq_mul] at hm
      have hmul_end : 2 * a * ((β - c) / (2 * a)) = β - c := by field_simp [ha.ne']
      rw [hmul_end] at hm
      have hs := intervalIntegral.integral_comp_sub_left (fun z₁ ↦ G (z₁, β)) β
        (a := (0 : ℝ)) (b := β - c)
      rw [sub_zero, show β - (β - c) = c by ring] at hs
      have hm' : ∫ τ in (0 : ℝ)..((β - c) / (2 * a)), G (β - 2 * a * τ, β) =
          (2 * a)⁻¹ * ∫ u in (0 : ℝ)..(β - c), G (β - u, β) := by
        simpa [mul_assoc] using hm
      rw [hm', hs]
      field_simp [ha.ne']
    simp_rw [hpt]
    rw [← hmul]
    field_simp [ha.ne']
    ring
  have hdiff0 : ∀ β : ℝ, HasDerivAt (fun t ↦ L t - R t) 0 β := fun β ↦ by
    have hs := (hL_deriv β).sub (hR_deriv β)
    rw [hderiv_eq β, sub_self] at hs
    exact hs
  have hconst := is_const_of_deriv_eq_zero (fun β ↦ (hdiff0 β).differentiableAt)
    (fun β ↦ (hdiff0 β).deriv) b c
  have hLc : L c = 0 := by
    dsimp only [L]
    rw [sub_self, zero_div, intervalIntegral.integral_same, mul_zero]
  have hRc : R c = 0 := by
    dsimp only [R]
    rw [intervalIntegral.integral_same, mul_zero]
  linarith [hconst, hLc, hRc]

/-- Key 1D calculus bridge converting the characteristic-triangle integral in `(τ, ξ)` into the
characteristic-coordinate double integral in `(z₁, z₂)`. -/
theorem waveTriangleIntegral_eq {a c b : ℝ} {f : ℝ × ℝ → ℝ} (ha : 0 < a) (hcb : c ≤ b)
    (hf : ContinuousOn f (Icc (0 : ℝ) ((b - c) / (2 * a)) ×ˢ Icc c b)) :
    (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..((b - c) / (2 * a)),
        ∫ ξ in (c + a * τ)..(b - a * τ), f (τ, ξ) =
      (4 * a ^ 2)⁻¹ * ∫ z₁ in c..b, ∫ z₂ in z₁..b, f (waveGammaInv a (z₁, z₂)) := by
  let T : ℝ := (b - c) / (2 * a)
  have hT : 0 ≤ T := div_nonneg (sub_nonneg.mpr hcb) (by linarith)
  let clamp : ℝ × ℝ → ℝ × ℝ := fun p ↦ (max 0 (min p.1 T), max c (min p.2 b))
  let f_cl : ℝ × ℝ → ℝ := fun p ↦ f (clamp p)
  have hclamp_cont : Continuous clamp :=
    (continuous_const.max (continuous_fst.min continuous_const)).prodMk
      (continuous_const.max (continuous_snd.min continuous_const))
  have hclamp_mem : ∀ p : ℝ × ℝ, clamp p ∈ Icc (0 : ℝ) T ×ˢ Icc c b := fun p ↦ by
    refine ⟨⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩,
      ⟨le_max_left _ _, max_le hcb (min_le_right _ _)⟩⟩
  have hf_cl_cont : Continuous f_cl := hf.comp_continuous hclamp_cont hclamp_mem
  have hclamp_eq : ∀ p ∈ Icc (0 : ℝ) T ×ˢ Icc c b, f_cl p = f p := by
    intro p hp
    dsimp only [f_cl, clamp]
    rw [min_eq_left hp.1.2, max_eq_right hp.1.1, min_eq_left hp.2.2, max_eq_right hp.2.1]
  have hbr := waveTriangleIntegral_eq_of_continuous ha hf_cl_cont c b
  have hlhs : (∫ τ in (0 : ℝ)..T, ∫ ξ in (c + a * τ)..(b - a * τ), f_cl (τ, ξ)) =
      ∫ τ in (0 : ℝ)..T, ∫ ξ in (c + a * τ)..(b - a * τ), f (τ, ξ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hT] at hτ
    have hle : c + a * τ ≤ b - a * τ := by
      have h2 : 2 * a * τ ≤ b - c := by
        have hm := mul_le_mul_of_nonneg_left hτ.2 (show (0 : ℝ) ≤ 2 * a by linarith)
        have hd : 2 * a * T = b - c := by dsimp only [T]; field_simp [ha.ne']
        linarith
      linarith
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hle] at hξ
    have hc1 : c ≤ c + a * τ := by nlinarith [hτ.1]
    have hb1 : b - a * τ ≤ b := by nlinarith [hτ.1]
    exact hclamp_eq (τ, ξ) ⟨hτ, ⟨hc1.trans hξ.1, hξ.2.trans hb1⟩⟩
  have hrhs : (∫ z₁ in c..b, ∫ z₂ in z₁..b, f_cl (waveGammaInv a (z₁, z₂))) =
      ∫ z₁ in c..b, ∫ z₂ in z₁..b, f (waveGammaInv a (z₁, z₂)) := by
    refine intervalIntegral.integral_congr fun z₁ hz₁ ↦ ?_
    rw [uIcc_of_le hcb] at hz₁
    refine intervalIntegral.integral_congr fun z₂ hz₂ ↦ ?_
    rw [uIcc_of_le hz₁.2] at hz₂
    refine hclamp_eq (waveGammaInv a (z₁, z₂)) ⟨?_, ?_⟩
    · rw [waveGammaInv_apply]
      refine ⟨div_nonneg (sub_nonneg.mpr hz₂.1) (by linarith), ?_⟩
      exact div_le_div_of_nonneg_right (by linarith [hz₁.1, hz₂.2]) (by linarith)
    · rw [waveGammaInv_apply]
      exact ⟨le_div_iff₀ (by linarith : (0 : ℝ) < 2) |>.mpr (by linarith [hz₁.1, hz₂.1]),
        div_le_iff₀ (by linarith : (0 : ℝ) < 2) |>.mpr (by linarith [hz₁.2, hz₂.2])⟩
  rw [hlhs, hrhs] at hbr
  exact hbr

end TriangleIntegralBridge

/-! ### Representation formulas (Eqs. (5.4)–(5.5)) and uniqueness -/

section RepresentationAndUniqueness

private lemma boundary_zero_of_fst_zero {u : ℝ × ℝ → ℝ} {φ : ℝ → ℝ}
    (hu : ContinuousOn u firstQuad) (hφ : ContinuousOn φ (Ici 0))
    (hbc : ∀ x₂ > 0, u (0, x₂) = φ x₂) : u (0, 0) = φ 0 := by
  have ht_u : Tendsto (fun s : ℝ ↦ u (0, s)) (𝓝[Ioi 0] 0) (𝓝 (u (0, 0))) := by
    refine (hu (0, 0) ⟨le_rfl, le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hc : Continuous (fun s : ℝ ↦ ((0 : ℝ), s)) := continuous_const.prodMk continuous_id
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · exact eventually_mem_nhdsWithin.mono fun s hs ↦ ⟨le_rfl, (mem_Ioi.mp hs).le⟩
  have ht_φ : Tendsto φ (𝓝[Ioi 0] 0) (𝓝 (φ 0)) :=
    (hφ 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have heq : (fun s : ℝ ↦ u (0, s)) =ᶠ[𝓝[Ioi 0] 0] φ :=
    eventually_mem_nhdsWithin.mono fun s hs ↦ hbc s hs
  exact tendsto_nhds_unique (ht_u.congr' heq) ht_φ

private lemma boundary_zero_of_snd_zero {u : ℝ × ℝ → ℝ} {μ : ℝ → ℝ}
    (hu : ContinuousOn u firstQuad) (hμ : ContinuousOn μ (Ici 0))
    (hbc : ∀ x₁ > 0, u (x₁, 0) = μ x₁) : u (0, 0) = μ 0 := by
  have ht_u : Tendsto (fun t : ℝ ↦ u (t, 0)) (𝓝[Ioi 0] 0) (𝓝 (u (0, 0))) := by
    refine (hu (0, 0) ⟨le_rfl, le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have hc : Continuous (fun t : ℝ ↦ (t, (0 : ℝ))) := continuous_id.prodMk continuous_const
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · exact eventually_mem_nhdsWithin.mono fun t ht ↦ ⟨(mem_Ioi.mp ht).le, le_rfl⟩
  have ht_μ : Tendsto μ (𝓝[Ioi 0] 0) (𝓝 (μ 0)) :=
    (hμ 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have heq : (fun t : ℝ ↦ u (t, 0)) =ᶠ[𝓝[Ioi 0] 0] μ :=
    eventually_mem_nhdsWithin.mono fun t ht ↦ hbc t ht
  exact tendsto_nhds_unique (ht_u.congr' heq) ht_μ

private lemma continuousOn_waveMixedUpperSol {a : ℝ} {f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    (ha : 0 < a) (hf : ContinuousOn f firstQuad)
    (hφ : ContinuousOn φ (Ici 0)) (hψ : ContinuousOn ψ (Ici 0)) :
    ContinuousOn (waveMixedUpperSol a f φ ψ) {x ∈ firstQuad | a * x.1 ≤ x.2} := by
  let S : Set (ℝ × ℝ) := {x ∈ firstQuad | a * x.1 ≤ x.2}
  let φc : ℝ → ℝ := fun t ↦ φ (max 0 t)
  let ψc : ℝ → ℝ := fun t ↦ ψ (max 0 t)
  let fc : ℝ × ℝ → ℝ := fun p ↦ f (max 0 p.1, max 0 p.2)
  have hφc : Continuous φc :=
    hφ.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hψc : Continuous ψc :=
    hψ.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hfc : Continuous fc :=
    hf.comp_continuous ((continuous_const.max continuous_fst).prodMk
      (continuous_const.max continuous_snd)) fun _ ↦ ⟨le_max_left _ _, le_max_left _ _⟩
  have hI_ψ_cont : Continuous (fun x : ℝ × ℝ ↦ ∫ ξ in (x.2 - a * x.1)..(x.2 + a * x.1), ψc ξ) := by
    have hr : ContDiffOn ℝ (0 : ℕ∞) (fun x : ℝ × ℝ ↦ x.2 - a * x.1) univ := by
      rw [WithTop.coe_zero, contDiffOn_zero]
      exact (continuous_snd.sub (continuous_const.mul continuous_fst)).continuousOn
    have hs : ContDiffOn ℝ (0 : ℕ∞) (fun x : ℝ × ℝ ↦ x.2 + a * x.1) univ := by
      rw [WithTop.coe_zero, contDiffOn_zero]
      exact (continuous_snd.add (continuous_const.mul continuous_fst)).continuousOn
    have hF : ContDiffOn ℝ (0 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ ψc q.2)
        ((univ : Set (ℝ × ℝ)) ×ˢ univ) := by
      rw [WithTop.coe_zero, contDiffOn_zero]
      exact (hψc.comp continuous_snd).continuousOn
    exact continuousOn_univ.mp
      (contDiffOn_moving_integral convex_univ uniqueDiffOn_univ convex_univ hr hs
        (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hF).continuousOn
  have hI_inner : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦
      ∫ ξ in (p.1.2 - a * (p.1.1 - p.2))..(p.1.2 + a * (p.1.1 - p.2)), fc (p.2, ξ)) univ := by
    have hr : ContDiffOn ℝ (0 : ℕ∞)
        (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2 - a * (p.1.1 - p.2)) univ := by
      rw [WithTop.coe_zero, contDiffOn_zero]
      exact (continuous_fst.snd.sub (continuous_const.mul
        (continuous_fst.fst.sub continuous_snd))).continuousOn
    have hs : ContDiffOn ℝ (0 : ℕ∞)
        (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2 + a * (p.1.1 - p.2)) univ := by
      rw [WithTop.coe_zero, contDiffOn_zero]
      exact (continuous_fst.snd.add (continuous_const.mul
        (continuous_fst.fst.sub continuous_snd))).continuousOn
    have hF : ContDiffOn ℝ (0 : ℕ∞) (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦ fc (q.1.2, q.2))
        ((univ : Set ((ℝ × ℝ) × ℝ)) ×ˢ univ) := by
      rw [WithTop.coe_zero, contDiffOn_zero]
      exact (hfc.comp (continuous_fst.snd.prodMk continuous_snd)).continuousOn
    exact (contDiffOn_moving_integral convex_univ uniqueDiffOn_univ convex_univ hr hs
      (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hF).continuousOn
  have hI_outer : ContinuousOn (fun x : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..x.1,
      ∫ ξ in (x.2 - a * (x.1 - τ))..(x.2 + a * (x.1 - τ)), fc (τ, ξ)) univ := by
    have hF : ContDiffOn ℝ (0 : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦
        ∫ ξ in (p.1.2 - a * (p.1.1 - p.2))..(p.1.2 + a * (p.1.1 - p.2)), fc (p.2, ξ))
        ((univ : Set (ℝ × ℝ)) ×ˢ univ) := by
      rw [WithTop.coe_zero, contDiffOn_zero]
      exact hI_inner.mono fun _ _ ↦ mem_univ _
    exact (contDiffOn_moving_integral convex_univ uniqueDiffOn_univ convex_univ
      contDiffOn_const contDiffOn_fst (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
      hF).continuousOn
  have hI_outer_cont : Continuous (fun x : ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..x.1,
      ∫ ξ in (x.2 - a * (x.1 - τ))..(x.2 + a * (x.1 - τ)), fc (τ, ξ)) :=
    continuousOn_univ.mp hI_outer
  have hS_cont : Continuous (waveMixedUpperSol a fc φc ψc) := by
    have heq : waveMixedUpperSol a fc φc ψc = fun x : ℝ × ℝ ↦
        (φc (x.2 - a * x.1) + φc (x.2 + a * x.1)) / 2 +
          (2 * a)⁻¹ * (∫ ξ in (x.2 - a * x.1)..(x.2 + a * x.1), ψc ξ) +
          (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..x.1,
            ∫ ξ in (x.2 - a * (x.1 - τ))..(x.2 + a * (x.1 - τ)), fc (τ, ξ) :=
      waveMixedUpperSol_def a fc φc ψc
    rw [heq]
    have h1 : Continuous (fun x : ℝ × ℝ ↦ φc (x.2 - a * x.1)) :=
      hφc.comp (continuous_snd.sub (continuous_const.mul continuous_fst))
    have h2 : Continuous (fun x : ℝ × ℝ ↦ φc (x.2 + a * x.1)) :=
      hφc.comp (continuous_snd.add (continuous_const.mul continuous_fst))
    exact (((h1.add h2).div_const 2).add (continuous_const.mul hI_ψ_cont)).add
      (continuous_const.mul hI_outer_cont)
  refine hS_cont.continuousOn.congr fun x hx ↦ ?_
  have hx1 : 0 ≤ x.1 := hx.1.1
  have hdiff : 0 ≤ x.2 - a * x.1 := sub_nonneg.mpr hx.2
  have hsum : 0 ≤ x.2 + a * x.1 := by nlinarith [ha]
  have hψ_eq : (∫ ξ in (x.2 - a * x.1)..(x.2 + a * x.1), ψc ξ) =
      ∫ ξ in (x.2 - a * x.1)..(x.2 + a * x.1), ψ ξ := by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le (by nlinarith [ha] : x.2 - a * x.1 ≤ x.2 + a * x.1)] at hξ
    dsimp only [ψc]
    rw [max_eq_right (hdiff.trans hξ.1)]
  have hf_eq : (∫ τ in (0 : ℝ)..x.1,
        ∫ ξ in (x.2 - a * (x.1 - τ))..(x.2 + a * (x.1 - τ)), fc (τ, ξ)) =
      ∫ τ in (0 : ℝ)..x.1,
        ∫ ξ in (x.2 - a * (x.1 - τ))..(x.2 + a * (x.1 - τ)), f (τ, ξ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hx1] at hτ
    have hle : x.2 - a * (x.1 - τ) ≤ x.2 + a * (x.1 - τ) := by nlinarith [ha, hτ.2]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hle] at hξ
    have hξ0 : 0 ≤ ξ := by nlinarith [ha, hτ.1, hξ.1]
    dsimp only [fc]
    rw [max_eq_right hτ.1, max_eq_right hξ0]
  simp only [waveMixedUpperSol_apply, hψ_eq, hf_eq]
  dsimp only [φc]
  rw [max_eq_right hdiff, max_eq_right hsum]

private lemma waveMixed_representation_upper_sector {a : ℝ} {f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (ha : 0 < a) (hf : ContinuousOn f firstQuad)
    (hu_smooth : ContDiffOn ℝ 2 u firstQuad)
    (hu_pde : ∀ x ∈ openFirstQuad, partialX₁X₁ u x - a ^ 2 * partialX₂X₂ u x = f x)
    (hu_bc₁ : ∀ x₂ > 0, u (0, x₂) = φ x₂)
    (hu_bc₂ : ∀ x₂ > 0, fderivWithin ℝ u firstQuad (0, x₂) (1, 0) = ψ x₂) :
    ∀ x ∈ waveMixedUpper a, u x = waveMixedUpperSol a f φ ψ x := by
  intro x hx
  have hx1 : 0 < x.1 := hx.1
  have hx2_gt : a * x.1 < x.2 := hx.2
  let p₁ : ℝ × ℝ → ℝ := fun y ↦ fderivWithin ℝ u firstQuad y (1, 0)
  have hp₁_cont : ContinuousOn p₁ firstQuad :=
    (hu_smooth.continuousOn_fderivWithin uniqueDiffOn_firstQuad
      (by norm_num)).clm_apply continuousOn_const
  have hp₁_open : ∀ y ∈ openFirstQuad, p₁ y = partialX₁ u y := fun y hy ↦ by
    dsimp only [p₁]
    rw [partialX₁_apply, fderivWithin_of_mem_nhds
      (mem_of_superset (isOpen_openFirstQuad.mem_nhds hy) openFirstQuad_subset_firstQuad)]
  let r : ℝ → ℝ := fun τ ↦ x.2 - a * (x.1 - τ)
  let s : ℝ → ℝ := fun τ ↦ x.2 + a * (x.1 - τ)
  let E : ℝ → ℝ := fun τ ↦
    (∫ ξ in r τ..s τ, p₁ (τ, ξ)) + a * (u (τ, s τ) + u (τ, r τ))
  have hr_cont : Continuous r := continuous_const.sub (continuous_const.mul (continuous_const.sub
    continuous_id))
  have hs_cont : Continuous s := continuous_const.add (continuous_const.mul (continuous_const.sub
    continuous_id))
  have h_mem_q : ∀ τ ∈ Icc (0 : ℝ) x.1, ∀ ξ ∈ uIcc (r τ) (s τ), (τ, ξ) ∈ firstQuad := by
    intro τ hτ ξ hξ
    have hτ1 : 0 ≤ τ := hτ.1
    have hτ2 : τ ≤ x.1 := hτ.2
    have hle : r τ ≤ s τ := by dsimp [r, s]; nlinarith [ha]
    rw [uIcc_of_le hle] at hξ
    have hξ1 : r τ ≤ ξ := hξ.1
    have hτa : 0 ≤ a * τ := mul_nonneg ha.le hτ1
    have hξ0 : 0 ≤ (τ, ξ).2 := by dsimp only [r] at hξ1; dsimp only; linarith [hx2_gt]
    exact ⟨hτ1, hξ0⟩
  let p₁c : ℝ × ℝ → ℝ := fun q ↦ p₁ (max 0 q.1, max 0 q.2)
  let fc : ℝ × ℝ → ℝ := fun q ↦ f (max 0 q.1, max 0 q.2)
  have hp₁c_cont : Continuous p₁c :=
    hp₁_cont.comp_continuous ((continuous_const.max continuous_fst).prodMk
      (continuous_const.max continuous_snd)) fun _ ↦ ⟨le_max_left _ _, le_max_left _ _⟩
  have hfc_cont : Continuous fc :=
    hf.comp_continuous ((continuous_const.max continuous_fst).prodMk
      (continuous_const.max continuous_snd)) fun _ ↦ ⟨le_max_left _ _, le_max_left _ _⟩
  have hEp_cont : ContinuousOn (fun τ ↦ ∫ ξ in r τ..s τ, p₁ (τ, ξ)) (Icc 0 x.1) := by
    have hF : ContDiffOn ℝ (0 : ℕ∞) (fun q : ℝ × ℝ ↦ p₁c (q.1, q.2))
        ((univ : Set ℝ) ×ˢ univ) := by
      rw [WithTop.coe_zero, contDiffOn_zero]
      exact hp₁c_cont.continuousOn
    have hC : ContinuousOn (fun τ ↦ ∫ ξ in r τ..s τ, p₁c (τ, ξ)) univ := by
      have hr0 : ContDiffOn ℝ (0 : ℕ∞) r univ := by
        rw [WithTop.coe_zero, contDiffOn_zero]; exact hr_cont.continuousOn
      have hs0 : ContDiffOn ℝ (0 : ℕ∞) s univ := by
        rw [WithTop.coe_zero, contDiffOn_zero]; exact hs_cont.continuousOn
      exact (contDiffOn_moving_integral convex_univ uniqueDiffOn_univ convex_univ hr0 hs0
        (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hF).continuousOn
    refine (hC.mono (subset_univ _)).congr fun τ hτ ↦ intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    have hq := h_mem_q τ hτ ξ hξ
    dsimp only [p₁c]
    rw [max_eq_right hq.1, max_eq_right hq.2]
  have hE_cont : ContinuousOn E (Icc 0 x.1) := by
    have hu1 : ContinuousOn (fun τ ↦ u (τ, s τ)) (Icc 0 x.1) :=
      hu_smooth.continuousOn.comp (continuous_id.prodMk hs_cont).continuousOn fun τ hτ ↦ by
        have h0 : 0 ≤ a * (x.1 - τ) := mul_nonneg ha.le (sub_nonneg.mpr hτ.2)
        have h1 : 0 ≤ a * x.1 := mul_nonneg ha.le hx1.le
        have hs0 : 0 ≤ (τ, s τ).2 := by dsimp only [s]; linarith [hx2_gt]
        exact ⟨hτ.1, hs0⟩
    have hu2 : ContinuousOn (fun τ ↦ u (τ, r τ)) (Icc 0 x.1) :=
      hu_smooth.continuousOn.comp (continuous_id.prodMk hr_cont).continuousOn fun τ hτ ↦ by
        have h0 : 0 ≤ a * τ := mul_nonneg ha.le hτ.1
        have hr0 : 0 ≤ (τ, r τ).2 := by dsimp only [r]; linarith [hx2_gt]
        exact ⟨hτ.1, hr0⟩
    exact hEp_cont.add (continuousOn_const.mul (hu1.add hu2))
  have hf_int_cont : ContinuousOn (fun τ ↦ ∫ ξ in r τ..s τ, f (τ, ξ)) (Icc 0 x.1) := by
    have hF : ContDiffOn ℝ (0 : ℕ∞) (fun q : ℝ × ℝ ↦ fc (q.1, q.2))
        ((univ : Set ℝ) ×ˢ univ) := by
      rw [WithTop.coe_zero, contDiffOn_zero]
      exact hfc_cont.continuousOn
    have hC : ContinuousOn (fun τ ↦ ∫ ξ in r τ..s τ, fc (τ, ξ)) univ := by
      have hr0 : ContDiffOn ℝ (0 : ℕ∞) r univ := by
        rw [WithTop.coe_zero, contDiffOn_zero]; exact hr_cont.continuousOn
      have hs0 : ContDiffOn ℝ (0 : ℕ∞) s univ := by
        rw [WithTop.coe_zero, contDiffOn_zero]; exact hs_cont.continuousOn
      exact (contDiffOn_moving_integral convex_univ uniqueDiffOn_univ convex_univ hr0 hs0
        (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hF).continuousOn
    refine (hC.mono (subset_univ _)).congr fun τ hτ ↦ intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    have hq := h_mem_q τ hτ ξ hξ
    dsimp only [fc]
    rw [max_eq_right hq.1, max_eq_right hq.2]
  have hE_deriv : ∀ τ ∈ Ioo 0 x.1, HasDerivAt E (∫ ξ in r τ..s τ, f (τ, ξ)) τ := by
    intro τ hτ
    let ε : ℝ := (x.2 - a * x.1) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let I : Set ℝ := Ioo 0 x.1
    let J : Set ℝ := Ioo ε (x.2 + a * x.1 + ε)
    have hIJ_open : IsOpen (I ×ˢ J) := isOpen_Ioo.prod isOpen_Ioo
    have hIJ_sub : I ×ˢ J ⊆ openFirstQuad := fun q hq ↦ ⟨hq.1.1, hε.trans hq.2.1⟩
    have hu_IJ : ContDiffOn ℝ 2 u (I ×ˢ J) :=
      hu_smooth.mono (hIJ_sub.trans openFirstQuad_subset_firstQuad)
    have h1_IJ : ContDiffOn ℝ 1 (partialX₁ u) (I ×ˢ J) := contDiffOn_partialX₁ hIJ_open hu_IJ
    have h11_cont : ContinuousOn (partialX₁X₁ u) (I ×ˢ J) := continuousOn_partialX₁X₁ hIJ_open hu_IJ
    have hr_in : ∀ t ∈ I, r t ∈ J := fun t ht ↦ ⟨by dsimp [r, ε]; nlinarith [ha, ht.1],
      by dsimp [r, ε]; nlinarith [ha, ht.2]⟩
    have hs_in : ∀ t ∈ I, s t ∈ J := fun t ht ↦ ⟨by dsimp [s, ε]; nlinarith [ha, ht.2],
      by dsimp [s, ε]; nlinarith [ha, ht.1]⟩
    have hr_der : HasDerivAt r a τ := by
      have h : r = fun t ↦ (x.2 - a * x.1) + a * t := by ext t; dsimp [r]; ring
      rw [h]
      exact ((hasDerivAt_const τ (x.2 - a * x.1)).fun_add
        ((hasDerivAt_id' τ).const_mul a)).congr_deriv (by ring)
    have hs_der : HasDerivAt s (-a) τ := by
      have h : s = fun t ↦ (x.2 + a * x.1) + (-a) * t := by ext t; dsimp [s]; ring
      rw [h]
      exact ((hasDerivAt_const τ (x.2 + a * x.1)).fun_add
        ((hasDerivAt_id' τ).const_mul (-a))).congr_deriv (by ring)
    have hderiv_1 : ∀ ξ ∈ J, ∀ t ∈ I,
        HasDerivWithinAt (fun t' ↦ partialX₁ u (t', ξ)) (partialX₁X₁ u (t, ξ)) I t := by
      intro ξ hξ t ht
      have hd1 : DifferentiableAt ℝ (partialX₁ u) (t, ξ) :=
        (h1_IJ.contDiffAt (hIJ_open.mem_nhds ⟨ht, hξ⟩)).differentiableAt one_ne_zero
      simpa only [partialX₁X₁_apply, partialX₁_apply] using
        (hasDerivAt_slice_x₁ hd1).hasDerivWithinAt
    have h_int_d : HasDerivAt (fun t ↦ ∫ ξ in r t..s t, partialX₁ u (t, ξ))
        (partialX₁ u (τ, s τ) * (-a) - partialX₁ u (τ, r τ) * a +
          ∫ ξ in r τ..s τ, partialX₁X₁ u (τ, ξ)) τ :=
      hasDerivAt_moving_rectIntegral (convex_Ioo 0 x.1) (convex_Ioo ε (x.2 + a * x.1 + ε))
        (by rw [interior_Ioo]; exact ⟨x.2,
          by have h0 : 0 < a * x.1 := mul_pos ha hx1; dsimp only [ε]; constructor <;> linarith⟩)
        (by rw [interior_Ioo]; exact hτ) (hr_in τ hτ) (hs_in τ hτ)
        h1_IJ.continuousOn h11_cont hderiv_1
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) hr_in)
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) hs_in) hr_der hs_der
    have h_int_eq : (fun t ↦ ∫ ξ in r t..s t, p₁ (t, ξ)) =ᶠ[𝓝 τ]
        fun t ↦ ∫ ξ in r t..s t, partialX₁ u (t, ξ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      have hle : r t ≤ s t := by dsimp [r, s]; nlinarith [ha, ht.2]
      rw [uIcc_of_le hle] at hξ
      have hξJ : ξ ∈ J := ⟨(hr_in t ht).1.trans_le hξ.1, hξ.2.trans_lt (hs_in t ht).2⟩
      exact hp₁_open (t, ξ) (hIJ_sub ⟨ht, hξJ⟩)
    have hEp_d := h_int_d.congr_of_eventuallyEq h_int_eq
    have hu_s_fd : HasFDerivAt u (partialX₁ u (τ, s τ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialX₂ u (τ, s τ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (τ, s τ) := by
      have hm : (τ, s τ) ∈ I ×ˢ J := ⟨hτ, hs_in τ hτ⟩
      have hd := (hu_IJ.contDiffAt (hIJ_open.mem_nhds hm)).differentiableAt (by norm_num)
      refine hd.hasFDerivAt.congr_fderiv ?_
      ext <;> simp [partialX₁_apply, partialX₂_apply]
    have hu_r_fd : HasFDerivAt u (partialX₁ u (τ, r τ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialX₂ u (τ, r τ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (τ, r τ) := by
      have hm : (τ, r τ) ∈ I ×ˢ J := ⟨hτ, hr_in τ hτ⟩
      have hd := (hu_IJ.contDiffAt (hIJ_open.mem_nhds hm)).differentiableAt (by norm_num)
      refine hd.hasFDerivAt.congr_fderiv ?_
      ext <;> simp [partialX₁_apply, partialX₂_apply]
    have hu_s_d : HasDerivAt (fun t ↦ u (t, s t))
        (partialX₁ u (τ, s τ) - a * partialX₂ u (τ, s τ)) τ := by
      have hc := (hu_s_fd.comp τ
        ((hasDerivAt_id' τ).hasFDerivAt.prodMk hs_der.hasFDerivAt)).hasDerivAt
      exact hc.congr_deriv (by simp [smul_eq_mul]; ring)
    have hu_r_d : HasDerivAt (fun t ↦ u (t, r t))
        (partialX₁ u (τ, r τ) + a * partialX₂ u (τ, r τ)) τ := by
      have hc := (hu_r_fd.comp τ
        ((hasDerivAt_id' τ).hasFDerivAt.prodMk hr_der.hasFDerivAt)).hasDerivAt
      exact hc.congr_deriv (by simp [smul_eq_mul]; ring)
    have hE_d := hEp_d.add ((hu_s_d.add hu_r_d).const_mul a)
    have hle : r τ ≤ s τ := by dsimp [r, s]; nlinarith [ha, hτ.2]
    have h2_int : (∫ ξ in r τ..s τ, partialX₂X₂ u (τ, ξ)) =
        partialX₂ u (τ, s τ) - partialX₂ u (τ, r τ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun ξ ↦ partialX₂ u (τ, ξ)) (f' := fun ξ ↦ partialX₂X₂ u (τ, ξ)) ?_ ?_
      · intro ξ hξ
        rw [uIcc_of_le hle] at hξ
        have hξJ : ξ ∈ J := ⟨(hr_in τ hτ).1.trans_le hξ.1, hξ.2.trans_lt (hs_in τ hτ).2⟩
        have hm : (τ, ξ) ∈ I ×ˢ J := ⟨hτ, hξJ⟩
        have h2_diff : DifferentiableAt ℝ (partialX₂ u) (τ, ξ) :=
          ((contDiffOn_partialX₂ hIJ_open hu_IJ).contDiffAt
            (hIJ_open.mem_nhds hm)).differentiableAt one_ne_zero
        simpa only [partialX₂X₂_apply, partialX₂_apply] using hasDerivAt_slice_x₂ h2_diff
      · have h22_c : ContinuousOn (fun ξ ↦ partialX₂X₂ u (τ, ξ)) (Icc (r τ) (s τ)) :=
          (continuousOn_partialX₂X₂ hIJ_open hu_IJ).comp
            (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦
              ⟨hτ, ⟨(hr_in τ hτ).1.trans_le hξ.1, hξ.2.trans_lt (hs_in τ hτ).2⟩⟩
        exact (h22_c.mono (uIcc_of_le hle).le).intervalIntegrable
    have hpde_int : (∫ ξ in r τ..s τ, partialX₁X₁ u (τ, ξ)) =
        a ^ 2 * (partialX₂ u (τ, s τ) - partialX₂ u (τ, r τ)) +
          ∫ ξ in r τ..s τ, f (τ, ξ) := by
      have h_eq : ∫ ξ in r τ..s τ, partialX₁X₁ u (τ, ξ) =
          ∫ ξ in r τ..s τ, (a ^ 2 * partialX₂X₂ u (τ, ξ) + f (τ, ξ)) := by
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        rw [uIcc_of_le hle] at hξ
        have hξJ : ξ ∈ J := ⟨(hr_in τ hτ).1.trans_le hξ.1, hξ.2.trans_lt (hs_in τ hτ).2⟩
        linarith [hu_pde (τ, ξ) (hIJ_sub ⟨hτ, hξJ⟩)]
      have hi1 : IntervalIntegrable (fun ξ ↦ a ^ 2 * partialX₂X₂ u (τ, ξ)) volume (r τ) (s τ) := by
        have h22_c : ContinuousOn (fun ξ ↦ partialX₂X₂ u (τ, ξ)) (Icc (r τ) (s τ)) :=
          (continuousOn_partialX₂X₂ hIJ_open hu_IJ).comp
            (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦
              ⟨hτ, ⟨(hr_in τ hτ).1.trans_le hξ.1, hξ.2.trans_lt (hs_in τ hτ).2⟩⟩
        exact ((continuousOn_const.mul h22_c).mono (uIcc_of_le hle).le).intervalIntegrable
      have hi2 : IntervalIntegrable (fun ξ ↦ f (τ, ξ)) volume (r τ) (s τ) :=
        ((hf.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦
          h_mem_q τ ⟨hτ.1.le, hτ.2.le⟩ ξ hξ).mono (by intro ξ hξ; exact hξ)).intervalIntegrable
      rw [h_eq, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, h2_int]
    refine hE_d.congr_deriv ?_
    rw [hpde_int]
    ring
  have hE_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx1.le hE_cont hE_deriv
    (hf_int_cont.mono (by rw [uIcc_of_le hx1.le])).intervalIntegrable
  have hEx1 : E x.1 = 2 * a * u x := by
    have hr1 : r x.1 = x.2 := by dsimp [r]; ring
    have hs1 : s x.1 = x.2 := by dsimp [s]; ring
    dsimp only [E]
    rw [hr1, hs1, intervalIntegral.integral_same, zero_add]
    have hxx : (x.1, x.2) = x := Prod.ext rfl rfl
    rw [hxx]
    ring
  have hE0 : E 0 = (∫ ξ in (x.2 - a * x.1)..(x.2 + a * x.1), ψ ξ) +
      a * (φ (x.2 + a * x.1) + φ (x.2 - a * x.1)) := by
    have hr0 : r 0 = x.2 - a * x.1 := by dsimp [r]; ring
    have hs0 : s 0 = x.2 + a * x.1 := by dsimp [s]; ring
    have hpos_r : 0 < x.2 - a * x.1 := sub_pos.mpr hx2_gt
    have hpos_s : 0 < x.2 + a * x.1 := by nlinarith [ha, hx1]
    dsimp only [E]
    rw [hr0, hs0, hu_bc₁ _ hpos_s, hu_bc₁ _ hpos_r]
    congr 1
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le (by nlinarith [ha, hx1])] at hξ
    exact hu_bc₂ ξ (hpos_r.trans_le hξ.1)
  rw [hEx1, hE0] at hE_ftc
  rw [waveMixedUpperSol_apply]
  have heq_f : (∫ τ in (0 : ℝ)..x.1,
        ∫ ξ in (x.2 - a * (x.1 - τ))..(x.2 + a * (x.1 - τ)), f (τ, ξ)) =
      ∫ t in (0 : ℝ)..x.1, ∫ ξ in r t..s t, f (t, ξ) := rfl
  rw [heq_f]
  have h2a : 2 * a * u x = a * (φ (x.2 - a * x.1) + φ (x.2 + a * x.1)) +
      (∫ ξ in (x.2 - a * x.1)..(x.2 + a * x.1), ψ ξ) +
      ∫ t in (0 : ℝ)..x.1, ∫ ξ in r t..s t, f (t, ξ) := by linarith [hE_ftc]
  have ha0 : a ≠ 0 := ha.ne'
  calc u x = (2 * a)⁻¹ * (2 * a * u x) := by field_simp [ha0]
    _ = (2 * a)⁻¹ * (a * (φ (x.2 - a * x.1) + φ (x.2 + a * x.1)) +
          (∫ ξ in (x.2 - a * x.1)..(x.2 + a * x.1), ψ ξ) +
          ∫ t in (0 : ℝ)..x.1, ∫ ξ in r t..s t, f (t, ξ)) := by rw [h2a]
    _ = (φ (x.2 - a * x.1) + φ (x.2 + a * x.1)) / 2 +
          (2 * a)⁻¹ * (∫ ξ in (x.2 - a * x.1)..(x.2 + a * x.1), ψ ξ) +
          (2 * a)⁻¹ * ∫ t in (0 : ℝ)..x.1, ∫ ξ in r t..s t, f (t, ξ) := by
        field_simp [ha0]

/-- **Eq. (5.4) derivation / representation in the upper sector `a x₁ ≤ x₂`**. -/
theorem waveMixed_representation_upper {a : ℝ} {f : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hf : ContinuousOn f firstQuad) (hφ : ContinuousOn φ (Ici 0))
    (hψ : ContinuousOn ψ (Ici 0)) (hu_smooth : ContDiffOn ℝ 2 u firstQuad)
    (hu_pde : ∀ x ∈ openFirstQuad, partialX₁X₁ u x - a ^ 2 * partialX₂X₂ u x = f x)
    (hu_bc₁ : ∀ x₂ > 0, u (0, x₂) = φ x₂)
    (hu_bc₂ : ∀ x₂ > 0, fderivWithin ℝ u firstQuad (0, x₂) (1, 0) = ψ x₂) :
    ∀ x ∈ firstQuad, a * x.1 ≤ x.2 → u x = waveMixedUpperSol a f φ ψ x := by
  let S : Set (ℝ × ℝ) := {x ∈ firstQuad | a * x.1 ≤ x.2}
  have hsub : waveMixedUpper a ⊆ S := fun x hx ↦
    ⟨⟨hx.1.le, le_of_lt ((mul_pos ha hx.1).trans hx.2)⟩, hx.2.le⟩
  have hclos : S ⊆ closure (waveMixedUpper a) := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := ε / (2 * max 1 (2 * a))
    have hM : 0 < max 1 (2 * a) := lt_max_of_lt_left one_pos
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hax : a * (x.1 + δ) < x.2 + 2 * a * δ := by
      have h0 : 0 < a * δ := mul_pos ha hδ
      linarith [hx.2]
    refine ⟨(x.1 + δ, x.2 + 2 * a * δ),
      ⟨by simpa using add_pos_of_nonneg_of_pos hx.1.1 hδ, by simpa using hax⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : |x.1 - (x.1 + δ, x.2 + 2 * a * δ).1| = δ := by
      change |x.1 - (x.1 + δ)| = δ
      rw [show x.1 - (x.1 + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
    have h2 : |x.2 - (x.1 + δ, x.2 + 2 * a * δ).2| = 2 * a * δ := by
      change |x.2 - (x.2 + 2 * a * δ)| = 2 * a * δ
      rw [show x.2 - (x.2 + 2 * a * δ) = -(2 * a * δ) by ring, abs_neg,
        abs_of_pos (by positivity)]
    rw [h1, h2]
    have hle : max δ (2 * a * δ) = max 1 (2 * a) * δ := by
      rcases le_total 1 (2 * a) with h | h
      · rw [max_eq_right h, max_eq_right (by nlinarith [hδ, h])]
      · rw [max_eq_left h, max_eq_left (by nlinarith [hδ, h]), one_mul]
    rw [hle]
    have hmul : max 1 (2 * a) * δ = ε / 2 := by dsimp [δ]; field_simp [hM.ne']
    linarith
  have h_eq : EqOn u (waveMixedUpperSol a f φ ψ) S :=
    Set.EqOn.of_subset_closure (waveMixed_representation_upper_sector ha hf hu_smooth hu_pde
      hu_bc₁ hu_bc₂) (hu_smooth.continuousOn.mono fun _ hx ↦ hx.1)
      (continuousOn_waveMixedUpperSol ha hf hφ hψ) hsub hclos
  exact fun x hx1 hx2 ↦ h_eq ⟨hx1, hx2⟩

/-- **Eq. (5.5) derivation / representation in the lower sector `x₂ ≤ a x₁`**. -/
theorem waveMixed_representation_lower {a : ℝ} {f : ℝ × ℝ → ℝ} {φ ψ μ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hf : ContinuousOn f firstQuad) (hφ : ContinuousOn φ (Ici 0))
    (hψ : ContinuousOn ψ (Ici 0)) (hμ : ContinuousOn μ (Ici 0))
    (hu_smooth : ContDiffOn ℝ 2 u firstQuad)
    (hu_pde : ∀ x ∈ openFirstQuad, partialX₁X₁ u x - a ^ 2 * partialX₂X₂ u x = f x)
    (hu_bc_φ : ∀ x₂ > 0, u (0, x₂) = φ x₂)
    (hu_bc_ψ : ∀ x₂ > 0, fderivWithin ℝ u firstQuad (0, x₂) (1, 0) = ψ x₂)
    (hu_bc_μ : ∀ x₁ > 0, u (x₁, 0) = μ x₁) :
    ∀ x ∈ firstQuad, x.2 ≤ a * x.1 → u x = waveMixedLowerSol a f φ ψ μ x := by
  have hu0_φ : u (0, 0) = φ 0 := boundary_zero_of_fst_zero hu_smooth.continuousOn hφ hu_bc_φ
  have hu0_μ : u (0, 0) = μ 0 := boundary_zero_of_snd_zero hu_smooth.continuousOn hμ hu_bc_μ
  have hμ0 : μ 0 = φ 0 := hu0_μ.symm.trans hu0_φ
  intro x hx hle
  rcases eq_or_lt_of_le hx.2 with hx2_0 | hx2_pos
  · rw [waveMixedLowerSol_apply, ← hx2_0]
    simp only [zero_div, sub_zero, add_zero, intervalIntegral.integral_same, mul_zero, sub_self]
    have hpt : (x.1, (0 : ℝ)) = x := Prod.ext rfl hx2_0
    rcases eq_or_lt_of_le hx.1 with hx1_0 | hx1_pos
    · have h00 : x = (0, 0) := Prod.ext hx1_0.symm hx2_0.symm
      rw [h00, hu0_μ]
      simp
    · rw [← hpt, hu_bc_μ x.1 hx1_pos]
      simp
  · rcases eq_or_lt_of_le hle with hline | hx2_lt
    · have hu_up := waveMixed_representation_upper ha hf hφ hψ hu_smooth hu_pde hu_bc_φ hu_bc_ψ
        x hx hline.ge
      rw [hu_up, waveMixedUpperSol_apply, waveMixedLowerSol_apply]
      have hx1_eq : x.1 - x.2 / a = 0 := by rw [hline]; field_simp [ha.ne']; ring
      have hdiff_eq : a * x.1 - x.2 = 0 := by linarith
      have hdiff_eq2 : x.2 - a * x.1 = 0 := by linarith
      have hdiv_eq : x.2 / a = x.1 := by rw [hline]; field_simp [ha.ne']
      have hsum_eq : a * x.1 + x.2 = x.2 + a * x.1 := by ring
      rw [hx1_eq, hdiff_eq, hdiff_eq2, hdiv_eq, hsum_eq, hμ0, intervalIntegral.integral_same,
        mul_zero]
      have h_int_eq : (∫ τ in (0 : ℝ)..x.1, ∫ ξ in (0 + a * τ)..(x.2 + a * x.1 - a * τ), f (τ, ξ)) =
          ∫ τ in (0 : ℝ)..x.1, ∫ ξ in (x.2 - a * (x.1 - τ))..(x.2 + a * (x.1 - τ)), f (τ, ξ) := by
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        have hl1 : 0 + a * τ = x.2 - a * (x.1 - τ) := by linarith
        have hl2 : x.2 + a * x.1 - a * τ = x.2 + a * (x.1 - τ) := by ring
        rw [hl1, hl2]
      rw [h_int_eq]
      ring
    · let l₁ : ℝ := x.2 - a * x.1
      let l₂ : ℝ := a * x.1 - x.2
      let r₁ : ℝ := a * x.1 - x.2
      let r₂ : ℝ := a * x.1 + x.2
      have hl : l₁ < l₂ := by dsimp [l₁, l₂]; linarith
      have hr : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
      have hrect_closed : ∀ z ∈ Icc l₁ l₂ ×ˢ Icc r₁ r₂, waveGammaInv a z ∈ firstQuad := by
        intro z hz
        rw [mem_firstQuad_iff, waveGammaInv_apply]
        have hz1 := mem_Icc.mp hz.1
        have hz2 := mem_Icc.mp hz.2
        dsimp [l₁, l₂, r₁, r₂] at hz1 hz2
        exact ⟨div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith)⟩
      have hrect_open : ∀ z ∈ Ioo l₁ l₂ ×ˢ Ioo r₁ r₂, waveGammaInv a z ∈ openFirstQuad := by
        intro z hz
        rw [mem_openFirstQuad_iff, waveGammaInv_apply]
        have hz1 := mem_Ioo.mp hz.1
        have hz2 := mem_Ioo.mp hz.2
        dsimp [l₁, l₂, r₁, r₂] at hz1 hz2
        exact ⟨div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith)⟩
      have hd := isCharDiffeoOn_wave ha isOpen_univ isOpen_univ (mapsTo_univ _ _) (mapsTo_univ _ _)
      let W : ℝ × ℝ → ℝ := fun z ↦ -(4 * a ^ 2)⁻¹ * f (waveGammaInv a z)
      have hW_cont : ContinuousOn W (Icc l₁ l₂ ×ˢ Icc r₁ r₂) :=
        continuousOn_const.mul (hf.comp (contDiff_waveGammaInv a).continuous.continuousOn
          hrect_closed)
      have hsol : IsSemilinearSolution waveA waveB (waveC a) (fun p ↦ f p.1) u
          (waveGammaInv a '' (Ioo l₁ l₂ ×ˢ Ioo r₁ r₂)) := by
        rw [isSemilinearSolution_iff]
        rintro _ ⟨z, hz, rfl⟩
        rw [hyperbolicOp_wave_eq]
        exact hu_pde _ (hrect_open z hz)
      have hW_eq : ∀ z ∈ Ioo l₁ l₂ ×ˢ Ioo r₁ r₂,
          W z = kernelKTilde waveA waveB (waveC a) (fun p ↦ f p.1)
            (waveGamma₁ a) (waveGamma₂ a) (waveGammaInv a) z
            (u (waveGammaInv a z)) (partialX₁ u (waveGammaInv a z))
            (partialX₂ u (waveGammaInv a z)) := fun z _ ↦ by
        rw [kernelKTilde_wave]
      have h41 := theorem_4_1_closure hl hr (isHyperbolicOn_wave ha univ)
        (isCharacteristicOn_wave₁ a univ) (isCharacteristicOn_wave₂ a univ) hd (subset_univ _)
        (hu_smooth.continuousOn.mono fun _ ⟨z, hz, hzx⟩ ↦ hzx ▸ hrect_closed z hz)
        (hu_smooth.mono fun _ ⟨z, hz, hzx⟩ ↦
          hzx ▸ openFirstQuad_subset_firstQuad (hrect_open z hz))
        hsol hW_cont hW_eq
      have hB_pt : waveGammaInv a (l₁, r₁) = (x.1 - x.2 / a, 0) := by
        simp only [waveGammaInv_apply, l₁, r₁]
        ext <;> dsimp only <;> field_simp [ha.ne'] <;> ring
      have hB_val : u (waveGammaInv a (l₁, r₁)) = μ (x.1 - x.2 / a) := by
        rw [hB_pt]
        exact hu_bc_μ _ (sub_pos.mpr ((div_lt_iff₀ ha).mpr (by nlinarith)))
      have hC_pt : waveGammaInv a (l₁, r₂) = x := by
        simp only [waveGammaInv_apply, l₁, r₂]
        ext <;> dsimp only <;> field_simp [ha.ne'] <;> ring
      have hA_pt : waveGammaInv a (l₂, r₁) = (0, a * x.1 - x.2) := by
        simp only [waveGammaInv_apply, l₂, r₁]
        ext <;> dsimp only <;> field_simp [ha.ne'] <;> ring
      have hA_val : u (waveGammaInv a (l₂, r₁)) = φ (a * x.1 - x.2) := by
        rw [hA_pt]
        exact hu_bc_φ _ (sub_pos.mpr hx2_lt)
      have hD_pt : waveGammaInv a (l₂, r₂) = (x.2 / a, a * x.1) := by
        simp only [waveGammaInv_apply, l₂, r₂]
        ext <;> dsimp only <;> field_simp [ha.ne'] <;> ring
      have hD_val : u (waveGammaInv a (l₂, r₂)) = waveMixedUpperSol a f φ ψ (x.2 / a, a * x.1) := by
        rw [hD_pt]
        have hax1 : 0 ≤ (x.2 / a, a * x.1).2 := by dsimp only; linarith [hx2_pos, hx2_lt]
        refine waveMixed_representation_upper ha hf hφ hψ hu_smooth hu_pde hu_bc_φ hu_bc_ψ
          (x.2 / a, a * x.1) ⟨(div_pos hx2_pos ha).le, hax1⟩ ?_
        have hm : a * (x.2 / a) = x.2 := by field_simp [ha.ne']
        rw [hm]
        exact hx2_lt.le
      have hD_simp : waveMixedUpperSol a f φ ψ (x.2 / a, a * x.1) =
          (φ (a * x.1 - x.2) + φ (a * x.1 + x.2)) / 2 +
            (2 * a)⁻¹ * (∫ ξ in (a * x.1 - x.2)..(a * x.1 + x.2), ψ ξ) +
            (2 * a)⁻¹ * ∫ τ in (0 : ℝ)..(x.2 / a),
              ∫ ξ in (a * x.1 - x.2 + a * τ)..(a * x.1 + x.2 - a * τ), f (τ, ξ) := by
        rw [waveMixedUpperSol_apply]
        have hm : a * (x.2 / a) = x.2 := by field_simp [ha.ne']
        have h_int : (∫ τ in (0 : ℝ)..(x.2 / a),
              ∫ ξ in (a * x.1 - a * (x.2 / a - τ))..(a * x.1 + a * (x.2 / a - τ)), f (τ, ξ)) =
            ∫ τ in (0 : ℝ)..(x.2 / a),
              ∫ ξ in (a * x.1 - x.2 + a * τ)..(a * x.1 + x.2 - a * τ), f (τ, ξ) := by
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          have hl1 : a * x.1 - a * (x.2 / a - τ) = a * x.1 - x.2 + a * τ := by
            rw [mul_sub, hm]; ring
          have hl2 : a * x.1 + a * (x.2 / a - τ) = a * x.1 + x.2 - a * τ := by
            rw [mul_sub, hm]; ring
          rw [hl1, hl2]
        rw [hm, h_int]
      have h_int_W : (∫ z₁ in l₁..l₂, ∫ z₂ in r₁..r₂, W (z₁, z₂)) =
          (4 * a ^ 2)⁻¹ * ∫ y₁ in l₂..l₁, ∫ y₂ in r₁..r₂, f (waveGammaInv a (y₁, y₂)) := by
        rw [intervalIntegral.integral_symm l₂ l₁]
        have hinner : ∀ y₁ : ℝ, (∫ y₂ in r₁..r₂, W (y₁, y₂)) =
            -(4 * a ^ 2)⁻¹ * ∫ y₂ in r₁..r₂, f (waveGammaInv a (y₁, y₂)) := fun y₁ ↦
          intervalIntegral.integral_const_mul _ fun y₂ ↦ f (waveGammaInv a (y₁, y₂))
        simp_rw [hinner, intervalIntegral.integral_const_mul]
        ring
      rw [hB_val, hC_pt, hA_val, hD_val, hD_simp, h_int_W] at h41
      rw [waveMixedLowerSol_apply]
      dsimp only [l₁, l₂, r₁, r₂] at h41
      have h_ux : u x = μ (x.1 - x.2 / a) +
          ((φ (a * x.1 - x.2) + φ (a * x.1 + x.2)) / 2 +
            (2 * a)⁻¹ * (∫ ξ in (a * x.1 - x.2)..(a * x.1 + x.2), ψ ξ) +
            (2 * a)⁻¹ * (∫ τ in (0 : ℝ)..(x.2 / a),
              ∫ ξ in (a * x.1 - x.2 + a * τ)..(a * x.1 + x.2 - a * τ), f (τ, ξ))) -
          φ (a * x.1 - x.2) -
          (4 * a ^ 2)⁻¹ * ∫ y₁ in (a * x.1 - x.2)..(x.2 - a * x.1),
            ∫ y₂ in (a * x.1 - x.2)..(a * x.1 + x.2), f (waveGammaInv a (y₁, y₂)) := by
        linarith [h41]
      rw [h_ux]
      ring

/-- Complete first-quadrant representation (Eqs. (5.4)–(5.5)). -/
theorem waveMixed_representation {a : ℝ} {f : ℝ × ℝ → ℝ} {φ ψ μ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hf : ContinuousOn f firstQuad) (hφ : ContinuousOn φ (Ici 0))
    (hψ : ContinuousOn ψ (Ici 0)) (hμ : ContinuousOn μ (Ici 0))
    (hu_smooth : ContDiffOn ℝ 2 u firstQuad)
    (hu_pde : ∀ x ∈ openFirstQuad, partialX₁X₁ u x - a ^ 2 * partialX₂X₂ u x = f x)
    (hu_bc_φ : ∀ x₂ > 0, u (0, x₂) = φ x₂)
    (hu_bc_ψ : ∀ x₂ > 0, fderivWithin ℝ u firstQuad (0, x₂) (1, 0) = ψ x₂)
    (hu_bc_μ : ∀ x₁ > 0, u (x₁, 0) = μ x₁) :
    ∀ x ∈ firstQuad, u x = waveMixedSol a f φ ψ μ x := by
  intro x hx
  rw [waveMixedSol_apply]
  split_ifs with h
  · exact waveMixed_representation_upper ha hf hφ hψ hu_smooth hu_pde hu_bc_φ hu_bc_ψ x hx
      (sub_nonneg.mp h)
  · exact waveMixed_representation_lower ha hf hφ hψ hμ hu_smooth hu_pde hu_bc_φ hu_bc_ψ hu_bc_μ
      x hx (le_of_not_ge (fun hle ↦ h (sub_nonneg.mpr hle)))

/-- Uniqueness of classical `C²([0, ∞)²)` solutions to the first mixed problem (5.3). -/
theorem waveMixed_unique {a : ℝ} {f : ℝ × ℝ → ℝ} {φ ψ μ : ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hf : ContinuousOn f firstQuad) (hφ : ContinuousOn φ (Ici 0))
    (hψ : ContinuousOn ψ (Ici 0)) (hμ : ContinuousOn μ (Ici 0))
    (hu₁ : ContDiffOn ℝ 2 u₁ firstQuad) (hu₂ : ContDiffOn ℝ 2 u₂ firstQuad)
    (hpde₁ : ∀ x ∈ openFirstQuad, partialX₁X₁ u₁ x - a ^ 2 * partialX₂X₂ u₁ x = f x)
    (hpde₂ : ∀ x ∈ openFirstQuad, partialX₁X₁ u₂ x - a ^ 2 * partialX₂X₂ u₂ x = f x)
    (hφ₁ : ∀ x₂ > 0, u₁ (0, x₂) = φ x₂) (hφ₂ : ∀ x₂ > 0, u₂ (0, x₂) = φ x₂)
    (hψ₁ : ∀ x₂ > 0, fderivWithin ℝ u₁ firstQuad (0, x₂) (1, 0) = ψ x₂)
    (hψ₂ : ∀ x₂ > 0, fderivWithin ℝ u₂ firstQuad (0, x₂) (1, 0) = ψ x₂)
    (hμ₁ : ∀ x₁ > 0, u₁ (x₁, 0) = μ x₁) (hμ₂ : ∀ x₁ > 0, u₂ (x₁, 0) = μ x₁) :
    ∀ x ∈ firstQuad, u₁ x = u₂ x := fun x hx ↦
  (waveMixed_representation ha hf hφ hψ hμ hu₁ hpde₁ hφ₁ hψ₁ hμ₁ x hx).trans
    (waveMixed_representation ha hf hφ hψ hμ hu₂ hpde₂ hφ₂ hψ₂ hμ₂ x hx).symm

end RepresentationAndUniqueness

/-! ### Necessary and sufficient matching conditions and classical `C²` existence -/

section MatchingAndExistence

/-- **Necessity of the matching conditions (line 411)**: any classical `C²([0, ∞)²)` solution
of the first mixed problem (5.3) satisfies `IsWaveMixedMatching a f φ ψ μ`. -/
theorem waveMixed_matching_necessary {a : ℝ} {f : ℝ × ℝ → ℝ} {φ ψ μ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (_ha : 0 < a) (hf : ContinuousOn f firstQuad) (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hψ : ContDiffOn ℝ 1 ψ (Ici 0)) (hμ : ContDiffOn ℝ 2 μ (Ici 0))
    (hu_smooth : ContDiffOn ℝ 2 u firstQuad)
    (hu_pde : ∀ x ∈ openFirstQuad, partialX₁X₁ u x - a ^ 2 * partialX₂X₂ u x = f x)
    (hu_bc_φ : ∀ x₂ > 0, u (0, x₂) = φ x₂)
    (hu_bc_ψ : ∀ x₂ > 0, fderivWithin ℝ u firstQuad (0, x₂) (1, 0) = ψ x₂)
    (hu_bc_μ : ∀ x₁ > 0, u (x₁, 0) = μ x₁) :
    IsWaveMixedMatching a f φ ψ μ := by
  have hu0_φ : u (0, 0) = φ 0 :=
    boundary_zero_of_fst_zero hu_smooth.continuousOn hφ.continuousOn hu_bc_φ
  have hu0_μ : u (0, 0) = μ 0 :=
    boundary_zero_of_snd_zero hu_smooth.continuousOn hμ.continuousOn hu_bc_μ
  have hmatch₀ : μ 0 = φ 0 := hu0_μ.symm.trans hu0_φ
  let p₁ : ℝ × ℝ → ℝ := fun y ↦ fderivWithin ℝ u firstQuad y (1, 0)
  let p₂ : ℝ × ℝ → ℝ := fun y ↦ fderivWithin ℝ u firstQuad y (0, 1)
  have hu_fd : ContDiffOn ℝ 1 (fderivWithin ℝ u firstQuad) firstQuad :=
    hu_smooth.fderivWithin uniqueDiffOn_firstQuad (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hp₁_c1 : ContDiffOn ℝ 1 p₁ firstQuad := hu_fd.clm_apply contDiffOn_const
  have hp₂_c1 : ContDiffOn ℝ 1 p₂ firstQuad := hu_fd.clm_apply contDiffOn_const
  have hp₁_cont : ContinuousOn p₁ firstQuad := hp₁_c1.continuousOn
  have hp₁_00 : p₁ (0, 0) = ψ 0 := by
    have ht_p : Tendsto (fun s : ℝ ↦ p₁ (0, s)) (𝓝[Ioi 0] 0) (𝓝 (p₁ (0, 0))) := by
      refine (hp₁_cont (0, 0) ⟨le_rfl, le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have hc : Continuous (fun s : ℝ ↦ ((0 : ℝ), s)) := continuous_const.prodMk continuous_id
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      · exact eventually_mem_nhdsWithin.mono fun s hs ↦ ⟨le_rfl, (mem_Ioi.mp hs).le⟩
    have ht_ψ : Tendsto ψ (𝓝[Ioi 0] 0) (𝓝 (ψ 0)) :=
      (hψ.continuousOn 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have heq : (fun s : ℝ ↦ p₁ (0, s)) =ᶠ[𝓝[Ioi 0] 0] ψ :=
      eventually_mem_nhdsWithin.mono fun s hs ↦ hu_bc_ψ s hs
    exact tendsto_nhds_unique (ht_p.congr' heq) ht_ψ
  have hμ_deriv : ∀ t ∈ Ici (0 : ℝ), derivWithin μ (Ici 0) t = p₁ (t, 0) := by
    intro t ht
    have hfd_u : HasFDerivWithinAt u (fderivWithin ℝ u firstQuad (t, 0)) firstQuad (t, 0) :=
      (hu_smooth.differentiableOn (by norm_num) (t, 0) ⟨ht, le_rfl⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) (Ici 0) t :=
      (hasDerivWithinAt_id t (Ici 0)).prodMk (hasDerivWithinAt_const t (Ici 0) (0 : ℝ))
    have hcomp : HasDerivWithinAt (fun s ↦ u (s, 0)) (p₁ (t, 0)) (Ici 0) t := by
      have hc := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ ↦ (s, (0 : ℝ))) t
        hfd_u hline fun s hs ↦ ⟨hs, le_rfl⟩
      exact hc.congr_deriv (by simp [p₁])
    have heq : EqOn (fun s : ℝ ↦ u (s, 0)) μ (Ici 0) := fun s hs ↦ by
      rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs_pos
      · exact hu0_μ
      · exact hu_bc_μ s hs_pos
    have hμ_at : HasDerivWithinAt μ (p₁ (t, 0)) (Ici 0) t :=
      hcomp.congr (fun s hs ↦ (heq hs).symm) (heq ht).symm
    exact hμ_at.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hmatch₁ : derivWithin μ (Ici 0) 0 = ψ 0 :=
    (hμ_deriv 0 le_rfl).trans hp₁_00
  have hφ_deriv : ∀ s ∈ Ici (0 : ℝ), derivWithin φ (Ici 0) s = p₂ (0, s) := by
    intro s hs
    have hfd_u : HasFDerivWithinAt u (fderivWithin ℝ u firstQuad (0, s)) firstQuad (0, s) :=
      (hu_smooth.differentiableOn (by norm_num) (0, s) ⟨le_rfl, hs⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun r : ℝ ↦ ((0 : ℝ), r)) ((0 : ℝ), (1 : ℝ)) (Ici 0) s :=
      (hasDerivWithinAt_const s (Ici 0) (0 : ℝ)).prodMk (hasDerivWithinAt_id s (Ici 0))
    have hcomp : HasDerivWithinAt (fun r ↦ u (0, r)) (p₂ (0, s)) (Ici 0) s := by
      have hc := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun r : ℝ ↦ ((0 : ℝ), r)) s
        hfd_u hline fun r hr ↦ ⟨le_rfl, hr⟩
      exact hc.congr_deriv (by simp [p₂])
    have heq : EqOn (fun r : ℝ ↦ u (0, r)) φ (Ici 0) := fun r hr ↦ by
      rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hr_pos
      · exact hu0_φ
      · exact hu_bc_φ r hr_pos
    have hφ_at : HasDerivWithinAt φ (p₂ (0, s)) (Ici 0) s :=
      hcomp.congr (fun r hr ↦ (heq hr).symm) (heq hs).symm
    exact hφ_at.derivWithin (uniqueDiffOn_Ici 0 s hs)
  let p₁₁ : ℝ × ℝ → ℝ := fun y ↦ fderivWithin ℝ p₁ firstQuad y (1, 0)
  let p₂₂ : ℝ × ℝ → ℝ := fun y ↦ fderivWithin ℝ p₂ firstQuad y (0, 1)
  have hp₁₁_cont : ContinuousOn p₁₁ firstQuad :=
    (hp₁_c1.continuousOn_fderivWithin uniqueDiffOn_firstQuad le_rfl).clm_apply continuousOn_const
  have hp₂₂_cont : ContinuousOn p₂₂ firstQuad :=
    (hp₂_c1.continuousOn_fderivWithin uniqueDiffOn_firstQuad le_rfl).clm_apply continuousOn_const
  have hpde_firstQuad : EqOn (fun y ↦ p₁₁ y - a ^ 2 * p₂₂ y) f firstQuad := by
    have hpde_open : EqOn (fun y ↦ p₁₁ y - a ^ 2 * p₂₂ y) f openFirstQuad := by
      intro y hy
      have hnhds : firstQuad ∈ 𝓝 y :=
        mem_of_superset (isOpen_openFirstQuad.mem_nhds hy) openFirstQuad_subset_firstQuad
      have hp₁_ev : p₁ =ᶠ[𝓝 y] partialX₁ u :=
        Filter.eventually_of_mem (isOpen_openFirstQuad.mem_nhds hy) fun w hw ↦ by
          dsimp only [p₁]
          rw [partialX₁_apply, fderivWithin_of_mem_nhds
            (mem_of_superset (isOpen_openFirstQuad.mem_nhds hw) openFirstQuad_subset_firstQuad)]
      have hp₂_ev : p₂ =ᶠ[𝓝 y] partialX₂ u :=
        Filter.eventually_of_mem (isOpen_openFirstQuad.mem_nhds hy) fun w hw ↦ by
          dsimp only [p₂]
          rw [partialX₂_apply, fderivWithin_of_mem_nhds
            (mem_of_superset (isOpen_openFirstQuad.mem_nhds hw) openFirstQuad_subset_firstQuad)]
      have hp₁₁_eq : p₁₁ y = partialX₁X₁ u y := by
        dsimp only [p₁₁]
        rw [fderivWithin_of_mem_nhds hnhds, hp₁_ev.fderiv_eq, partialX₁X₁_apply]
      have hp₂₂_eq : p₂₂ y = partialX₂X₂ u y := by
        dsimp only [p₂₂]
        rw [fderivWithin_of_mem_nhds hnhds, hp₂_ev.fderiv_eq, partialX₂X₂_apply]
      dsimp only
      rw [hp₁₁_eq, hp₂₂_eq]
      exact hu_pde y hy
    exact Set.EqOn.of_subset_closure hpde_open
      (hp₁₁_cont.sub (continuousOn_const.mul hp₂₂_cont)) hf
      openFirstQuad_subset_firstQuad firstQuad_subset_closure_openFirstQuad
  have hpde_00 : p₁₁ (0, 0) - a ^ 2 * p₂₂ (0, 0) = f (0, 0) :=
    hpde_firstQuad ⟨le_rfl, le_rfl⟩
  have hμ_dd : derivWithin (derivWithin μ (Ici 0)) (Ici 0) 0 = p₁₁ (0, 0) := by
    have hfd : HasFDerivWithinAt p₁ (fderivWithin ℝ p₁ firstQuad (0, 0)) firstQuad (0, 0) :=
      (hp₁_c1.differentiableOn one_ne_zero (0, 0) ⟨le_rfl, le_rfl⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun t : ℝ ↦ (t, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) (Ici 0) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).prodMk (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ))
    have hc := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun t : ℝ ↦ (t, (0 : ℝ))) (0 : ℝ)
      hfd hline fun t ht ↦ ⟨ht, le_rfl⟩
    have hcomp : HasDerivWithinAt (derivWithin μ (Ici 0)) (p₁₁ (0, 0)) (Ici 0) 0 :=
      (hc.congr_deriv (by simp [p₁₁])).congr
        (fun t ht ↦ hμ_deriv t ht) (hμ_deriv 0 le_rfl)
    exact hcomp.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  have hφ_dd : derivWithin (derivWithin φ (Ici 0)) (Ici 0) 0 = p₂₂ (0, 0) := by
    have hfd : HasFDerivWithinAt p₂ (fderivWithin ℝ p₂ firstQuad (0, 0)) firstQuad (0, 0) :=
      (hp₂_c1.differentiableOn one_ne_zero (0, 0) ⟨le_rfl, le_rfl⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun s : ℝ ↦ ((0 : ℝ), s)) ((0 : ℝ), (1 : ℝ)) (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).prodMk (hasDerivWithinAt_id (0 : ℝ) (Ici 0))
    have hc := HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ ↦ ((0 : ℝ), s)) (0 : ℝ)
      hfd hline fun s hs ↦ ⟨le_rfl, hs⟩
    have hcomp : HasDerivWithinAt (derivWithin φ (Ici 0)) (p₂₂ (0, 0)) (Ici 0) 0 :=
      (hc.congr_deriv (by simp [p₂₂])).congr
        (fun s hs ↦ hφ_deriv s hs) (hφ_deriv 0 le_rfl)
    exact hcomp.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  refine ⟨hmatch₀, hmatch₁, ?_⟩
  rw [hμ_dd, hφ_dd]
  linarith [hpde_00]

/-- Fréchet derivative of `q ↦ ∫ ξ in q.1..q.2, ψ ξ` for continuous `ψ`. -/
theorem hasFDerivAt_int_sub_add {ψ : ℝ → ℝ} (hψ : Continuous ψ) (y : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ ∫ ξ in q.1..q.2, ψ ξ)
      ((-ψ y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ψ y.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  have h1 : ∀ q ∈ Metric.ball y (1 : ℝ),
      HasDerivAt (fun t ↦ ∫ ξ in t..q.2, ψ ξ) (-ψ q.1) q.1 := fun q _ ↦ by
    have heq : (fun t ↦ ∫ ξ in t..q.2, ψ ξ) = fun t ↦ -∫ ξ in q.2..t, ψ ξ :=
      funext fun t ↦ intervalIntegral.integral_symm q.2 t
    rw [heq]
    exact (intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable _ _)
      (hψ.stronglyMeasurableAtFilter _ _) hψ.continuousAt).neg
  have h2 : ∀ q ∈ Metric.ball y (1 : ℝ),
      HasDerivAt (fun s ↦ ∫ ξ in q.1..s, ψ ξ) (ψ q.2) q.2 := fun q _ ↦
    intervalIntegral.integral_hasDerivAt_right (hψ.intervalIntegrable _ _)
      (hψ.stronglyMeasurableAtFilter _ _) hψ.continuousAt
  exact hasFDerivAt_of_slice_derivs (u := fun q : ℝ × ℝ ↦ ∫ ξ in q.1..q.2, ψ ξ)
    (g₁ := fun q ↦ -ψ q.1) (g₂ := fun q ↦ ψ q.2) one_pos h1 h2
    (hψ.neg.comp continuous_fst).continuousAt
    (hψ.comp continuous_snd).continuousAt

/-- Fréchet derivative of `q ↦ ∫ z₂ in q.1..q.2, G (q.1, z₂)` for `C¹` `G`. -/
theorem hasFDerivAt_tri_K1 {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (y : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ ∫ z₂ in q.1..q.2, G (q.1, z₂))
      ((-G (y.1, y.1) + ∫ z₂ in y.1..y.2, partialX₁ G (y.1, z₂)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        G (y.1, y.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  let K₁ : ℝ × ℝ → ℝ := fun q ↦ ∫ z₂ in q.1..q.2, G (q.1, z₂)
  have hK₁_c1 : ContDiff ℝ 1 K₁ := by
    have hF : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ G (p.1.1, p.2))
        ((univ : Set (ℝ × ℝ)) ×ˢ univ) :=
      (hG.comp (contDiff_fst.fst.prodMk contDiff_snd)).contDiffOn
    rw [← contDiffOn_univ]
    exact contDiffOn_moving_integral convex_univ uniqueDiffOn_univ convex_univ
      contDiffOn_fst contDiffOn_snd (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hF
  have hdiff : DifferentiableAt ℝ K₁ y :=
    (hK₁_c1.contDiffAt).differentiableAt one_ne_zero
  have h1_slice : HasDerivAt (fun t ↦ K₁ (t, y.2))
      (-G (y.1, y.1) + ∫ z₂ in y.1..y.2, partialX₁ G (y.1, z₂)) y.1 := by
    have hFt_c : ContinuousOn (fun p : ℝ × ℝ ↦ partialX₁ G (p.1, p.2)) (univ ×ˢ univ) :=
      (continuousOn_partialX₁ isOpen_univ hG.contDiffOn).comp continuousOn_id fun _ _ ↦ mem_univ _
    have hderiv : ∀ z₂ ∈ (univ : Set ℝ), ∀ t ∈ (univ : Set ℝ),
        HasDerivWithinAt (fun τ ↦ G (τ, z₂)) (partialX₁ G (t, z₂)) univ t := fun z₂ _ t _ ↦
      (hasDerivAt_slice_x₁
        ((hG.contDiffAt (x := (t, z₂))).differentiableAt one_ne_zero)).hasDerivWithinAt
    have hmv := hasDerivAt_moving_rectIntegral convex_univ convex_univ ⟨0, by simp⟩
      (by simp : y.1 ∈ interior (univ : Set ℝ)) (mem_univ _) (mem_univ _)
      hG.continuous.continuousOn hFt_c hderiv (.of_forall fun _ ↦ mem_univ _)
      (.of_forall fun _ ↦ mem_univ _) (hasDerivAt_id' y.1) (hasDerivAt_const y.1 y.2)
    simpa [mul_zero, mul_one, zero_sub] using hmv
  have h2_slice : HasDerivAt (fun s ↦ K₁ (y.1, s)) (G (y.1, y.2)) y.2 :=
    intervalIntegral.integral_hasDerivAt_right
      ((hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hG.continuous.comp (continuous_const.prodMk continuous_id)).stronglyMeasurableAtFilter
        _ _)
      ((hG.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt)
  have hp1 : partialX₁ K₁ y = -G (y.1, y.1) + ∫ z₂ in y.1..y.2, partialX₁ G (y.1, z₂) :=
    (hasDerivAt_slice_x₁ hdiff).unique h1_slice
  have hp2 : partialX₂ K₁ y = G (y.1, y.2) :=
    (hasDerivAt_slice_x₂ hdiff).unique h2_slice
  rw [partialX₁_apply] at hp1
  rw [partialX₂_apply] at hp2
  refine hdiff.hasFDerivAt.congr_fderiv ?_
  ext <;> simp [hp1, hp2]

/-- Fréchet derivative of `q ↦ ∫ z₁ in q.1..q.2, G (z₁, q.2)` for `C¹` `G`. -/
theorem hasFDerivAt_tri_K2 {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (y : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ ∫ z₁ in q.1..q.2, G (z₁, q.2))
      ((-G (y.1, y.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (G (y.2, y.2) + ∫ z₁ in y.1..y.2, partialX₂ G (z₁, y.2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  let K₂ : ℝ × ℝ → ℝ := fun q ↦ ∫ z₁ in q.1..q.2, G (z₁, q.2)
  have hK₂_c1 : ContDiff ℝ 1 K₂ := by
    have hF : ContDiffOn ℝ (1 : ℕ∞) (fun p : (ℝ × ℝ) × ℝ ↦ G (p.2, p.1.2))
        ((univ : Set (ℝ × ℝ)) ×ˢ univ) :=
      (hG.comp (contDiff_snd.prodMk contDiff_fst.snd)).contDiffOn
    rw [← contDiffOn_univ]
    exact contDiffOn_moving_integral convex_univ uniqueDiffOn_univ convex_univ
      contDiffOn_fst contDiffOn_snd (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hF
  have hdiff : DifferentiableAt ℝ K₂ y :=
    (hK₂_c1.contDiffAt).differentiableAt one_ne_zero
  have h1_slice : HasDerivAt (fun t ↦ K₂ (t, y.2)) (-G (y.1, y.2)) y.1 := by
    have heq : (fun t ↦ K₂ (t, y.2)) = fun t ↦ -∫ z₁ in y.2..t, G (z₁, y.2) :=
      funext fun t ↦ intervalIntegral.integral_symm y.2 t
    rw [heq]
    exact (intervalIntegral.integral_hasDerivAt_right
      ((hG.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      ((hG.continuous.comp (continuous_id.prodMk continuous_const)).stronglyMeasurableAtFilter
        _ _)
      ((hG.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt)).neg
  have h2_slice : HasDerivAt (fun s ↦ K₂ (y.1, s))
      (G (y.2, y.2) + ∫ z₁ in y.1..y.2, partialX₂ G (z₁, y.2)) y.2 := by
    have hFt_c : ContinuousOn (fun p : ℝ × ℝ ↦ partialX₂ G (p.2, p.1)) (univ ×ˢ univ) :=
      (continuousOn_partialX₂ isOpen_univ hG.contDiffOn).comp
        (continuousOn_snd.prodMk continuousOn_fst) fun _ _ ↦ mem_univ _
    have hF_c : ContinuousOn (fun p : ℝ × ℝ ↦ G (p.2, p.1)) (univ ×ˢ univ) :=
      (hG.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousOn
    have hderiv : ∀ z₁ ∈ (univ : Set ℝ), ∀ s ∈ (univ : Set ℝ),
        HasDerivWithinAt (fun σ ↦ G (z₁, σ)) (partialX₂ G (z₁, s)) univ s := fun z₁ _ s _ ↦
      (hasDerivAt_slice_x₂
        ((hG.contDiffAt (x := (z₁, s))).differentiableAt one_ne_zero)).hasDerivWithinAt
    have hmv := hasDerivAt_moving_rectIntegral convex_univ convex_univ ⟨0, by simp⟩
      (by simp : y.2 ∈ interior (univ : Set ℝ)) (mem_univ _) (mem_univ _)
      hF_c hFt_c hderiv (.of_forall fun _ ↦ mem_univ _)
      (.of_forall fun _ ↦ mem_univ _) (hasDerivAt_const y.2 y.1) (hasDerivAt_id' y.2)
    simpa [mul_zero, mul_one, sub_zero] using hmv
  have hp1 : partialX₁ K₂ y = -G (y.1, y.2) :=
    (hasDerivAt_slice_x₁ hdiff).unique h1_slice
  have hp2 : partialX₂ K₂ y = G (y.2, y.2) + ∫ z₁ in y.1..y.2, partialX₂ G (z₁, y.2) :=
    (hasDerivAt_slice_x₂ hdiff).unique h2_slice
  rw [partialX₁_apply] at hp1
  rw [partialX₂_apply] at hp2
  refine hdiff.hasFDerivAt.congr_fderiv ?_
  ext <;> simp [hp1, hp2]

/-- Fréchet derivative of the triangular double integral
`q ↦ ∫ z₁ in q.1..q.2, ∫ z₂ in z₁..q.2, G (z₁, z₂)`. -/
theorem hasFDerivAt_tri_J {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (y : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ ∫ z₁ in q.1..q.2, ∫ z₂ in z₁..q.2, G (z₁, z₂))
      ((-∫ z₂ in y.1..y.2, G (y.1, z₂)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ z₁ in y.1..y.2, G (z₁, y.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  let K₁ : ℝ × ℝ → ℝ := fun q ↦ ∫ z₂ in q.1..q.2, G (q.1, z₂)
  let K₂ : ℝ × ℝ → ℝ := fun q ↦ ∫ z₁ in q.1..q.2, G (z₁, q.2)
  have hK₁_cont : Continuous K₁ := continuous_iff_continuousAt.mpr fun q ↦
    (hasFDerivAt_tri_K1 hG q).continuousAt
  have hK₂_cont : Continuous K₂ := continuous_iff_continuousAt.mpr fun q ↦
    (hasFDerivAt_tri_K2 hG q).continuousAt
  have h1 : ∀ q ∈ Metric.ball y (1 : ℝ),
      HasDerivAt (fun t ↦ ∫ z₁ in t..q.2, ∫ z₂ in z₁..q.2, G (z₁, z₂)) (-K₁ q) q.1 := by
    intro q _
    have hK₁_slice : Continuous (fun z₁ ↦ ∫ z₂ in z₁..q.2, G (z₁, z₂)) :=
      hK₁_cont.comp (continuous_id.prodMk continuous_const)
    have heq : (fun t ↦ ∫ z₁ in t..q.2, ∫ z₂ in z₁..q.2, G (z₁, z₂)) =
        fun t ↦ -∫ z₁ in q.2..t, ∫ z₂ in z₁..q.2, G (z₁, z₂) :=
      funext fun t ↦ intervalIntegral.integral_symm q.2 t
    rw [heq]
    exact (intervalIntegral.integral_hasDerivAt_right (hK₁_slice.intervalIntegrable _ _)
      (hK₁_slice.stronglyMeasurableAtFilter _ _) hK₁_slice.continuousAt).neg
  have h2 : ∀ q ∈ Metric.ball y (1 : ℝ),
      HasDerivAt (fun s ↦ ∫ z₁ in q.1..s, ∫ z₂ in z₁..s, G (z₁, z₂)) (K₂ q) q.2 := by
    intro q _
    let F : ℝ × ℝ → ℝ := fun p ↦ ∫ z₂ in p.2..p.1, G (p.2, z₂)
    have hF_cont : ContinuousOn F (univ ×ˢ univ) := by
      have hC : Continuous F := hK₁_cont.comp (continuous_snd.prodMk continuous_fst)
      exact hC.continuousOn
    have hFt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G (p.2, p.1)) (univ ×ˢ univ) :=
      (hG.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousOn
    have hderiv : ∀ z₁ ∈ (univ : Set ℝ), ∀ s ∈ (univ : Set ℝ),
        HasDerivWithinAt (fun σ ↦ F (σ, z₁)) (G (z₁, s)) univ s := fun z₁ _ s _ ↦
      (intervalIntegral.integral_hasDerivAt_right
        ((hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        ((hG.continuous.comp (continuous_const.prodMk continuous_id)).stronglyMeasurableAtFilter
          _ _)
        ((hG.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt)
        ).hasDerivWithinAt
    have hmv := hasDerivAt_moving_rectIntegral convex_univ convex_univ ⟨0, by simp⟩
      (by simp : q.2 ∈ interior (univ : Set ℝ)) (mem_univ _) (mem_univ _)
      hF_cont hFt_cont hderiv (.of_forall fun _ ↦ mem_univ _)
      (.of_forall fun _ ↦ mem_univ _) (hasDerivAt_const q.2 q.1) (hasDerivAt_id' q.2)
    have hbd : F (q.2, q.2) = 0 := by dsimp only [F]; exact intervalIntegral.integral_same
    simpa [hbd, mul_zero, mul_one] using hmv
  exact hasFDerivAt_of_slice_derivs
    (u := fun q : ℝ × ℝ ↦ ∫ z₁ in q.1..q.2, ∫ z₂ in z₁..q.2, G (z₁, z₂))
    (g₁ := fun q ↦ -K₁ q) (g₂ := K₂) one_pos h1 h2
    hK₁_cont.neg.continuousAt hK₂_cont.continuousAt

end MatchingAndExistence

end Papers.arxiv_2204_09408

end
