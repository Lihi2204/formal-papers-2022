module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luobin Lin, Fuquan Chen, Xianhai Huang, "On
   solution of conformal mapping for a lower half plane containing a symmetrical noncircular
   cavity", arXiv:2209.05752, https://arxiv.org/abs/2209.05752v1. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ThreeCircles
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conformal Mapping for a Lower Half-Plane with a Symmetrical Cavity

Formalizes the Zeng-type conformal mapping from an annulus `Complex.openAnnulusAt 0 α 1` onto a
lower half-plane containing a cavity symmetric about the vertical axis `x = 0`, following Lin,
Chen, and Huang (`arXiv:2209.05752`).

## Main declarations

* `conformalMap`, `conformalMap_zero_laurent`, `polarConformalMap`, `rectX`, `rectY`: Complex
  Laurent-Möbius conformal map `ω(ζ)` (reducing to `Fin 0` when Laurent coefficients vanish),
  its polar coordinate representation `ω(ρ, θ)`, and rectangular components `(x(ρ, θ), y(ρ, θ))`.
* `innerX`, `innerY`, `outerX`, `outerY`: Boundary parameterizations at `ρ = α` (cavity wall) and
  `ρ = 1` (ground surface `y = 0`).
* `fig1ConformalMap`, `fig1InnerX`, `fig1InnerY`, `fig1OuterX`: Conventions appearing in the
  schematic diagram of the source, together with exact sign-flip equivalences and the outer-sum
  factor discrepancies `fig1OuterX_ne_outerX` and `fig1OuterX_zero_c0_ne_outerX`.
* `annulus_denom_pos`, `polarConformalMap_re`, `polarConformalMap_im`, `polarConformalMap_eq`,
  `polarConformalMap_alpha_eq`: Strict positivity of the Möbius denominator on `0 < α < 1` and
  equivalence between the complex polar formula and the real rectangular and inner-boundary
  formulas.
* `conformalMapDeriv`, `hasDerivAt_conformalMap`, `differentiableOn_conformalMap`,
  `annulus_eq_openAnnulusAt`, `differentiableOn_conformalMap_openAnnulusAt`,
  `differentiableOn_conformalMap_annulus`, `conformalAt_conformalMap`: Complex derivative `ω'(ζ)`,
  holomorphicity on `ℂ \ {0, 1}` and `Complex.openAnnulusAt 0 α 1`, and pointwise conformality.
* `rectY_one_eq_zero`, `rectX_one_eq_outerX`, `polarConformalMap_one_eq`, `rectX_neg`, `rectY_neg`,
  `conformalMap_conj`, `polarConformalMap_neg_angle`, `polarConformalMap_neg_angle_eq`,
  `rectX_add_two_pi`, `rectY_add_two_pi`: Ground-surface reduction, reflection symmetry about
  `x = 0` under `ζ ↦ conj(ζ)` and `θ ↦ -θ`, and `2π`-periodicity.

## Source correspondence

* Section 2, `\label{eq.1}`–`\label{eq.5}`: `conformalMap`, `conformalMap_zero_laurent`,
  `polarConformalMap`, `rectX`, `rectY`, `innerX`, `innerY`, `outerX`, `outerY`,
  `polarConformalMap_eq_explicit`, `polarConformalMap_re`, `polarConformalMap_im`,
  `polarConformalMap_eq`, `polarConformalMap_alpha_eq`, `rectY_one_eq_zero`,
  `rectX_one_eq_outerX`, `polarConformalMap_one_eq`.
* Section 5, `\label{eq.21}`: `conformalMap_conj`, `rectX_neg`, `rectY_neg`, `innerX_neg`,
  `innerY_neg`, `polarConformalMap_neg_angle`, `polarConformalMap_neg_angle_eq`,
  `rectX_add_two_pi`, `rectY_add_two_pi`.
* Figure 1: `fig1ConformalMap`, `fig1InnerX`, `fig1InnerY`, `fig1OuterX`, and
  discrepancy/sign-flip theorems (`fig1OuterX_ne_outerX`, `fig1OuterX_zero_c0_ne_outerX`).

## Source formalization notes

* In `arXiv:2209.05752`, Figure 1 uses opposite signs on the `c₀` terms
  compared with the text equations (`-i c₀ (1 + ζ) / (1 - ζ)` and matching signs on the inner
  and outer boundary formulas), writes `m` rather than `n` as the upper summation limit, and
  writes the ground-surface Laurent sum in `x(1, θ)` without the factor of `2` present in
  Eq. (5). Both conventions are formalized and compared via `fig1ConformalMap`, `fig1InnerX`,
  `fig1InnerY`, `fig1OuterX`, `fig1OuterX_ne_outerX`, and `fig1OuterX_zero_c0_ne_outerX`.
-/

@[expose] public section

namespace Papers.arxiv_2209_05752

/-! ### 1. Conformal Mapping and Coordinate Decompositions -/

section Definitions

/-- Zeng-type conformal mapping `ω(ζ)` from an annulus in the `ζ`-plane into the physical
`z`-plane with real shape coefficients `c₀` and `c : Fin n → ℝ`. -/
noncomputable def conformalMap {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ζ : ℂ) : ℂ :=
  Complex.I * (c₀ : ℂ) * ((1 + ζ) / (1 - ζ)) +
    Complex.I * ∑ k : Fin n, (c k : ℂ) * (ζ ^ ((k : ℕ) + 1) - ζ⁻¹ ^ ((k : ℕ) + 1))

lemma conformalMap_def {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ζ : ℂ) :
    conformalMap c₀ c ζ =
      Complex.I * (c₀ : ℂ) * ((1 + ζ) / (1 - ζ)) +
        Complex.I * ∑ k : Fin n, (c k : ℂ) * (ζ ^ ((k : ℕ) + 1) - ζ⁻¹ ^ ((k : ℕ) + 1)) :=
  rfl

/-- Setting all Laurent coefficients `c : Fin n → ℝ` to zero reduces Eq. (1) to the `Fin 0`
Möbius map. -/
@[simp]
theorem conformalMap_zero_laurent {n : ℕ} (c₀ : ℝ) (ζ : ℂ) :
    conformalMap c₀ (0 : Fin n → ℝ) ζ = conformalMap c₀ (0 : Fin 0 → ℝ) ζ := by
  simp [conformalMap_def]

/-- Polar coordinate form `ω(ρ, θ) = ω(ρ e^{i θ})` of the conformal mapping. -/
noncomputable def polarConformalMap {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ρ θ : ℝ) : ℂ :=
  conformalMap c₀ c ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

lemma polarConformalMap_def {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ρ θ : ℝ) :
    polarConformalMap c₀ c ρ θ =
      conformalMap c₀ c ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
  rfl

/-- Horizontal physical coordinate `x(ρ, θ)` of the conformal mapping in polar coordinates. -/
noncomputable def rectX {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ρ θ : ℝ) : ℝ :=
  -c₀ * (2 * ρ * Real.sin θ / (1 + ρ ^ 2 - 2 * ρ * Real.cos θ)) -
    ∑ k : Fin n, c k * (ρ ^ ((k : ℕ) + 1) + ρ⁻¹ ^ ((k : ℕ) + 1)) *
      Real.sin (((k : ℕ) + 1 : ℕ) * θ)

lemma rectX_def {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ρ θ : ℝ) :
    rectX c₀ c ρ θ =
      -c₀ * (2 * ρ * Real.sin θ / (1 + ρ ^ 2 - 2 * ρ * Real.cos θ)) -
        ∑ k : Fin n, c k * (ρ ^ ((k : ℕ) + 1) + ρ⁻¹ ^ ((k : ℕ) + 1)) *
          Real.sin (((k : ℕ) + 1 : ℕ) * θ) :=
  rfl

/-- Vertical physical coordinate `y(ρ, θ)` of the conformal mapping in polar coordinates. -/
noncomputable def rectY {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ρ θ : ℝ) : ℝ :=
  c₀ * ((1 - ρ ^ 2) / (1 + ρ ^ 2 - 2 * ρ * Real.cos θ)) +
    ∑ k : Fin n, c k * (ρ ^ ((k : ℕ) + 1) - ρ⁻¹ ^ ((k : ℕ) + 1)) *
      Real.cos (((k : ℕ) + 1 : ℕ) * θ)

lemma rectY_def {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ρ θ : ℝ) :
    rectY c₀ c ρ θ =
      c₀ * ((1 - ρ ^ 2) / (1 + ρ ^ 2 - 2 * ρ * Real.cos θ)) +
        ∑ k : Fin n, c k * (ρ ^ ((k : ℕ) + 1) - ρ⁻¹ ^ ((k : ℕ) + 1)) *
          Real.cos (((k : ℕ) + 1 : ℕ) * θ) :=
  rfl

/-- Horizontal physical coordinate `x(α, θ)` along the inner boundary circle `ρ = α`. -/
noncomputable def innerX {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) : ℝ :=
  rectX c₀ c α θ

lemma innerX_def {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) :
    innerX c₀ c α θ = rectX c₀ c α θ :=
  rfl

/-- Expanded formula for `innerX c₀ c α θ`. -/
theorem innerX_eq {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) :
    innerX c₀ c α θ =
      -c₀ * (2 * α * Real.sin θ / (1 + α ^ 2 - 2 * α * Real.cos θ)) -
        ∑ k : Fin n, c k * (α ^ ((k : ℕ) + 1) + α⁻¹ ^ ((k : ℕ) + 1)) *
          Real.sin (((k : ℕ) + 1 : ℕ) * θ) :=
  rfl

/-- Vertical physical coordinate `y(α, θ)` along the inner boundary circle `ρ = α`. -/
noncomputable def innerY {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) : ℝ :=
  rectY c₀ c α θ

lemma innerY_def {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) :
    innerY c₀ c α θ = rectY c₀ c α θ :=
  rfl

/-- Expanded formula for `innerY c₀ c α θ`. -/
theorem innerY_eq {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) :
    innerY c₀ c α θ =
      c₀ * ((1 - α ^ 2) / (1 + α ^ 2 - 2 * α * Real.cos θ)) +
        ∑ k : Fin n, c k * (α ^ ((k : ℕ) + 1) - α⁻¹ ^ ((k : ℕ) + 1)) *
          Real.cos (((k : ℕ) + 1 : ℕ) * θ) :=
  rfl

/-- Horizontal physical coordinate `x(1, θ)` along the outer boundary circle `ρ = 1`
(ground surface). -/
noncomputable def outerX {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (θ : ℝ) : ℝ :=
  -c₀ * (Real.sin θ / (1 - Real.cos θ)) -
    2 * ∑ k : Fin n, c k * Real.sin (((k : ℕ) + 1 : ℕ) * θ)

lemma outerX_def {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (θ : ℝ) :
    outerX c₀ c θ =
      -c₀ * (Real.sin θ / (1 - Real.cos θ)) -
        2 * ∑ k : Fin n, c k * Real.sin (((k : ℕ) + 1 : ℕ) * θ) :=
  rfl

/-- Vertical physical coordinate `y(1, θ) = 0` along the outer boundary circle `ρ = 1`
(ground surface). -/
def outerY : ℝ := 0

lemma outerY_def : outerY = 0 := rfl

@[simp, grind =]
theorem outerY_eq : outerY = 0 := rfl

/-- Complex conformal mapping with negated `c₀` convention as printed in the schematic diagram. -/
noncomputable def fig1ConformalMap {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ζ : ℂ) : ℂ :=
  conformalMap (-c₀) c ζ

lemma fig1ConformalMap_def {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ζ : ℂ) :
    fig1ConformalMap c₀ c ζ = conformalMap (-c₀) c ζ :=
  rfl

/-- Expanded formula for `fig1ConformalMap`. -/
theorem fig1ConformalMap_eq {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ζ : ℂ) :
    fig1ConformalMap c₀ c ζ =
      -Complex.I * (c₀ : ℂ) * ((1 + ζ) / (1 - ζ)) +
        Complex.I * ∑ k : Fin n, (c k : ℂ) * (ζ ^ ((k : ℕ) + 1) - ζ⁻¹ ^ ((k : ℕ) + 1)) := by
  simp only [fig1ConformalMap_def, conformalMap_def, Complex.ofReal_neg]
  ring

@[simp, grind =]
theorem fig1ConformalMap_neg {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ζ : ℂ) :
    fig1ConformalMap (-c₀) c ζ = conformalMap c₀ c ζ := by
  simp only [fig1ConformalMap_def, neg_neg]

/-- Horizontal inner-boundary coordinate under the schematic diagram sign convention. -/
noncomputable def fig1InnerX {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) : ℝ :=
  c₀ * (2 * α * Real.sin θ / (1 + α ^ 2 - 2 * α * Real.cos θ)) -
    ∑ k : Fin n, c k * (α ^ ((k : ℕ) + 1) + α⁻¹ ^ ((k : ℕ) + 1)) *
      Real.sin (((k : ℕ) + 1 : ℕ) * θ)

lemma fig1InnerX_def {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) :
    fig1InnerX c₀ c α θ =
      c₀ * (2 * α * Real.sin θ / (1 + α ^ 2 - 2 * α * Real.cos θ)) -
        ∑ k : Fin n, c k * (α ^ ((k : ℕ) + 1) + α⁻¹ ^ ((k : ℕ) + 1)) *
          Real.sin (((k : ℕ) + 1 : ℕ) * θ) :=
  rfl

/-- Sign-flip equivalence between `fig1InnerX` and `innerX`. -/
theorem fig1InnerX_eq {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) :
    fig1InnerX c₀ c α θ = innerX (-c₀) c α θ := by
  simp only [fig1InnerX_def, innerX_def, rectX_def, neg_neg]

@[simp, grind =]
theorem fig1InnerX_neg {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) :
    fig1InnerX (-c₀) c α θ = innerX c₀ c α θ := by
  rw [fig1InnerX_eq, neg_neg]

/-- Vertical inner-boundary coordinate under the schematic diagram sign convention. -/
noncomputable def fig1InnerY {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) : ℝ :=
  -c₀ * ((1 - α ^ 2) / (1 + α ^ 2 - 2 * α * Real.cos θ)) +
    ∑ k : Fin n, c k * (α ^ ((k : ℕ) + 1) - α⁻¹ ^ ((k : ℕ) + 1)) *
      Real.cos (((k : ℕ) + 1 : ℕ) * θ)

lemma fig1InnerY_def {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) :
    fig1InnerY c₀ c α θ =
      -c₀ * ((1 - α ^ 2) / (1 + α ^ 2 - 2 * α * Real.cos θ)) +
        ∑ k : Fin n, c k * (α ^ ((k : ℕ) + 1) - α⁻¹ ^ ((k : ℕ) + 1)) *
          Real.cos (((k : ℕ) + 1 : ℕ) * θ) :=
  rfl

/-- Sign-flip equivalence between `fig1InnerY` and `innerY`. -/
theorem fig1InnerY_eq {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) :
    fig1InnerY c₀ c α θ = innerY (-c₀) c α θ := by
  simp only [fig1InnerY_def, innerY_def, rectY_def]

@[simp, grind =]
theorem fig1InnerY_neg {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) :
    fig1InnerY (-c₀) c α θ = innerY c₀ c α θ := by
  rw [fig1InnerY_eq, neg_neg]

/-- Ground-surface horizontal coordinate `x(1, θ)` as printed in the schematic diagram, with
opposite sign on `c₀` and an omitted factor of `2` in front of the Laurent sum. -/
noncomputable def fig1OuterX {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (θ : ℝ) : ℝ :=
  c₀ * (Real.sin θ / (1 - Real.cos θ)) -
    ∑ k : Fin n, c k * Real.sin (((k : ℕ) + 1 : ℕ) * θ)

lemma fig1OuterX_def {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (θ : ℝ) :
    fig1OuterX c₀ c θ =
      c₀ * (Real.sin θ / (1 - Real.cos θ)) -
        ∑ k : Fin n, c k * Real.sin (((k : ℕ) + 1 : ℕ) * θ) :=
  rfl

/-- Exact discrepancy between `fig1OuterX (-c₀)` and `outerX c₀`: the schematic formula omits
one copy of the Laurent sum `∑ c_k sin((k + 1) θ)`. -/
theorem fig1OuterX_neg_eq {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (θ : ℝ) :
    fig1OuterX (-c₀) c θ =
      outerX c₀ c θ + ∑ k : Fin n, c k * Real.sin (((k : ℕ) + 1 : ℕ) * θ) := by
  simp only [fig1OuterX_def, outerX_def]
  ring

/-- Concrete counterexample showing that the ground-surface formula printed in the schematic
diagram differs from `outerX` (and `rectX c₀ c 1 θ`) whenever the Laurent sum is nonzero. -/
theorem fig1OuterX_ne_outerX :
    let c : Fin 1 → ℝ := fun _ ↦ 1
    fig1OuterX (-(-1 : ℝ)) c (Real.pi / 2) ≠ outerX (-1) c (Real.pi / 2) ∧
      outerX (-1) c (Real.pi / 2) = rectX (-1) c 1 (Real.pi / 2) := by
  intro c
  have hne : fig1OuterX (-(-1 : ℝ)) c (Real.pi / 2) ≠ outerX (-1) c (Real.pi / 2) := by
    rw [fig1OuterX_neg_eq]
    simp [c]
  have heq : outerX (-1) c (Real.pi / 2) = rectX (-1) c 1 (Real.pi / 2) := by
    simp only [rectX_def, outerX_def, one_pow, inv_one, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton]
    norm_num [c]
  exact ⟨hne, heq⟩

/-- Concrete counterexample showing that the ground-surface formula printed in the schematic
diagram differs from `outerX` even when `c₀ = 0`, due to the omitted factor of `2`. -/
theorem fig1OuterX_zero_c0_ne_outerX :
    let c : Fin 1 → ℝ := fun _ ↦ 1
    fig1OuterX 0 c (Real.pi / 2) ≠ outerX 0 c (Real.pi / 2) := by
  intro c
  have h := fig1OuterX_neg_eq (0 : ℝ) c (Real.pi / 2)
  rw [neg_zero] at h
  rw [h]
  simp [c]

end Definitions

/-! ### 2. Denominator Bounds, Polar-Rectangular Equivalence, and Conformality -/

section PolarAndHolomorphic

private lemma one_sub_ne_zero_of_norm_lt_one {ζ : ℂ} (hζ : ‖ζ‖ < 1) : 1 - ζ ≠ 0 := by
  intro h; have h1 : ζ = 1 := (sub_eq_zero.mp h).symm
  rw [h1, norm_one] at hζ; exact lt_irrefl 1 hζ

/-- Lower bound `0 < (1 - α)^2 ≤ 1 + α^2 - 2 α cos θ` for the Möbius denominator when
`0 < α < 1`. -/
theorem annulus_denom_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (θ : ℝ) :
    0 < (1 - α) ^ 2 ∧ (1 - α) ^ 2 ≤ 1 + α ^ 2 - 2 * α * Real.cos θ := by
  refine ⟨sq_pos_of_pos (sub_pos.mpr h1), ?_⟩
  have hmul : 2 * α * Real.cos θ ≤ 2 * α := by nlinarith [Real.cos_le_one θ]
  linarith

/-- Nonvanishing of `1 + α^2 - 2 α cos θ` for `0 < α < 1`. -/
theorem annulus_denom_ne_zero {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (θ : ℝ) :
    1 + α ^ 2 - 2 * α * Real.cos θ ≠ 0 := by
  obtain ⟨hpos, hle⟩ := annulus_denom_pos h0 h1 θ; linarith

/-- Nonvanishing of `1 - α e^{i θ}` for `0 < α < 1`. -/
theorem one_sub_polar_ne_zero {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (θ : ℝ) :
    1 - (α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
  apply one_sub_ne_zero_of_norm_lt_one
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact h1

/-- Explicit polar exponential expansion of `polarConformalMap c₀ c ρ θ` for `ρ ≠ 0`. -/
theorem polarConformalMap_eq_explicit {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) {ρ : ℝ}
    (hρ : ρ ≠ 0) (θ : ℝ) :
    polarConformalMap c₀ c ρ θ =
      Complex.I * (c₀ : ℂ) *
        ((1 + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          (1 - (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) +
      Complex.I * ∑ k : Fin n, (c k : ℂ) *
        ((ρ : ℂ) ^ ((k : ℕ) + 1) *
          Complex.exp ((((k : ℕ) + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) -
         (ρ⁻¹ : ℂ) ^ ((k : ℕ) + 1) *
          Complex.exp (-((((k : ℕ) + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))) := by
  simp only [polarConformalMap_def, conformalMap_def]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set m : ℕ := (k : ℕ) + 1
  have hpos : ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m =
      (ρ : ℂ) ^ m * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]; ring_nf
  have hinv1 : ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      (ρ⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    calc
      ((ρ⁻¹ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        = ((ρ⁻¹ : ℂ) * (ρ : ℂ)) *
            (Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
      _ = 1 := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hρ, Complex.ofReal_one,
          ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hneg : ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ m =
      (ρ⁻¹ : ℂ) ^ m * Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)) := by
    rw [hinv1, mul_pow, ← Complex.exp_nat_mul]; ring_nf
  rw [hpos, hneg]

private lemma mobius_polar_re_im (ρ θ : ℝ) (hden : 1 + ρ ^ 2 - 2 * ρ * Real.cos θ ≠ 0) :
    let w : ℂ := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    ((1 + w) / (1 - w)).re = (1 - ρ ^ 2) / (1 + ρ ^ 2 - 2 * ρ * Real.cos θ) ∧
    ((1 + w) / (1 - w)).im = 2 * ρ * Real.sin θ / (1 + ρ ^ 2 - 2 * ρ * Real.cos θ) := by
  intro w
  have hwre : w.re = ρ * Real.cos θ := by simp [w, Complex.exp_ofReal_mul_I_re]
  have hwim : w.im = ρ * Real.sin θ := by simp [w, Complex.exp_ofReal_mul_I_im]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hnsq : Complex.normSq (1 - w) = 1 + ρ ^ 2 - 2 * ρ * Real.cos θ := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, hwre, Complex.sub_im, Complex.one_im, hwim,
      zero_sub]
    linear_combination ρ ^ 2 * hcs
  rw [Complex.div_re, Complex.div_im, ← add_div, ← sub_div, hnsq]
  simp only [Complex.add_re, Complex.one_re, hwre, Complex.sub_re, Complex.add_im, Complex.one_im,
    hwim, Complex.sub_im, zero_add, zero_sub]
  constructor <;> rw [div_eq_div_iff hden hden]
  · linear_combination -(1 + ρ ^ 2 - 2 * ρ * Real.cos θ) * ρ ^ 2 * hcs
  · ring

private lemma laurent_term_re_im (ρ θ : ℝ) (m : ℕ) :
    let z : ℂ :=
      (ρ : ℂ) ^ m * Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) -
      (ρ⁻¹ : ℂ) ^ m * Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))
    z.re = (ρ ^ m - ρ⁻¹ ^ m) * Real.cos ((m : ℝ) * θ) ∧
    z.im = (ρ ^ m + ρ⁻¹ ^ m) * Real.sin ((m : ℝ) * θ) := by
  intro z
  have harg1 : (m : ℂ) * (θ : ℂ) * Complex.I = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have harg2 : -((m : ℂ) * (θ : ℂ) * Complex.I) = (((-(m : ℝ) * θ : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  have hexp1 : (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)).re = Real.cos ((m : ℝ) * θ) ∧
      (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)).im = Real.sin ((m : ℝ) * θ) := by
    rw [harg1]; exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩
  have hexp2 : (Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re = Real.cos ((m : ℝ) * θ) ∧
      (Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).im = -Real.sin ((m : ℝ) * θ) := by
    rw [harg2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hneg : -(m : ℝ) * θ = -((m : ℝ) * θ) := by ring
    rw [hneg, Real.cos_neg, Real.sin_neg]; exact ⟨rfl, rfl⟩
  have hr1 : ((ρ : ℂ) ^ m).re = ρ ^ m ∧ ((ρ : ℂ) ^ m).im = 0 := by
    rw [← Complex.ofReal_pow]; exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
  have hr2 : ((ρ⁻¹ : ℂ) ^ m).re = ρ⁻¹ ^ m ∧ ((ρ⁻¹ : ℂ) ^ m).im = 0 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow]
    exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
  simp only [z, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    hr1.1, hr1.2, hr2.1, hr2.2, hexp1.1, hexp1.2, hexp2.1, hexp2.2]
  constructor <;> ring

private lemma I_mul_ofReal_mul_re (r : ℝ) (z : ℂ) :
    (Complex.I * (r : ℂ) * z).re = -r * z.im := by simp [Complex.mul_re]

private lemma I_mul_ofReal_mul_im (r : ℝ) (z : ℂ) :
    (Complex.I * (r : ℂ) * z).im = r * z.re := by simp [Complex.mul_im]

/-- Real part of `polarConformalMap c₀ c ρ θ` equals `rectX c₀ c ρ θ`. -/
theorem polarConformalMap_re {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) {ρ θ : ℝ}
    (hρ : ρ ≠ 0) (hden : 1 + ρ ^ 2 - 2 * ρ * Real.cos θ ≠ 0) :
    (polarConformalMap c₀ c ρ θ).re = rectX c₀ c ρ θ := by
  rw [polarConformalMap_eq_explicit c₀ c hρ θ]
  obtain ⟨_, hmim⟩ := mobius_polar_re_im ρ θ hden
  have hsum : (∑ k : Fin n, ((c k : ℂ) *
      ((ρ : ℂ) ^ ((k : ℕ) + 1) *
        Complex.exp ((((k : ℕ) + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) -
       (ρ⁻¹ : ℂ) ^ ((k : ℕ) + 1) *
        Complex.exp (-((((k : ℕ) + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)))).im) =
      ∑ k : Fin n, c k * (ρ ^ ((k : ℕ) + 1) + ρ⁻¹ ^ ((k : ℕ) + 1)) *
        Real.sin (((k : ℕ) + 1 : ℕ) * θ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨_, hzim⟩ := laurent_term_re_im ρ θ ((k : ℕ) + 1)
    rw [Complex.im_ofReal_mul, hzim]
    ring
  rw [Complex.add_re, I_mul_ofReal_mul_re, hmim, Complex.I_mul_re, Complex.im_sum, hsum,
    rectX_def]
  ring

/-- Imaginary part of `polarConformalMap c₀ c ρ θ` equals `rectY c₀ c ρ θ`. -/
theorem polarConformalMap_im {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) {ρ θ : ℝ}
    (hρ : ρ ≠ 0) (hden : 1 + ρ ^ 2 - 2 * ρ * Real.cos θ ≠ 0) :
    (polarConformalMap c₀ c ρ θ).im = rectY c₀ c ρ θ := by
  rw [polarConformalMap_eq_explicit c₀ c hρ θ]
  obtain ⟨hmre, _⟩ := mobius_polar_re_im ρ θ hden
  rw [Complex.add_im, I_mul_ofReal_mul_im, hmre, Complex.I_mul_im, Complex.re_sum, rectY_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨hzre, _⟩ := laurent_term_re_im ρ θ ((k : ℕ) + 1)
  rw [Complex.re_ofReal_mul, hzre]
  ring

/-- Rectangular decomposition `ω(ρ, θ) = x(ρ, θ) + i y(ρ, θ)` of the polar conformal map. -/
theorem polarConformalMap_eq {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) {ρ θ : ℝ}
    (hρ : ρ ≠ 0) (hden : 1 + ρ ^ 2 - 2 * ρ * Real.cos θ ≠ 0) :
    polarConformalMap c₀ c ρ θ =
      (rectX c₀ c ρ θ : ℂ) + (rectY c₀ c ρ θ : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [polarConformalMap_re c₀ c hρ hden]
  · simp [polarConformalMap_im c₀ c hρ hden]

/-- Inner-boundary rectangular decomposition `ω(α, θ) = x(α, θ) + i y(α, θ)` for `0 < α < 1`
(Eq. (4)). -/
theorem polarConformalMap_alpha_eq {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) (θ : ℝ) :
    polarConformalMap c₀ c α θ = (innerX c₀ c α θ : ℂ) + (innerY c₀ c α θ : ℂ) * Complex.I := by
  rw [polarConformalMap_eq c₀ c h0.ne' (annulus_denom_ne_zero h0 h1 θ), innerX_def, innerY_def]

/-- Rectangular decomposition of `fig1ConformalMap` along the inner circle `ρ = α`. -/
theorem fig1ConformalMap_polar_eq {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) {α θ : ℝ}
    (hα : α ≠ 0) (hden : 1 + α ^ 2 - 2 * α * Real.cos θ ≠ 0) :
    fig1ConformalMap c₀ c ((α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (fig1InnerX c₀ c α θ : ℂ) + (fig1InnerY c₀ c α θ : ℂ) * Complex.I := by
  rw [fig1ConformalMap_def, ← polarConformalMap_def, polarConformalMap_eq (-c₀) c hα hden,
    fig1InnerX_eq, fig1InnerY_eq, innerX_def, innerY_def]

/-- Complex derivative `ω'(ζ)` of the Zeng-type conformal mapping. -/
noncomputable def conformalMapDeriv {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ζ : ℂ) : ℂ :=
  2 * Complex.I * (c₀ : ℂ) / (1 - ζ) ^ 2 +
    Complex.I * ∑ k : Fin n, (((k : ℕ) + 1 : ℕ) : ℂ) * (c k : ℂ) *
      (ζ ^ (k : ℕ) + ζ⁻¹ ^ ((k : ℕ) + 2))

lemma conformalMapDeriv_def {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ζ : ℂ) :
    conformalMapDeriv c₀ c ζ =
      2 * Complex.I * (c₀ : ℂ) / (1 - ζ) ^ 2 +
        Complex.I * ∑ k : Fin n, (((k : ℕ) + 1 : ℕ) : ℂ) * (c k : ℂ) *
          (ζ ^ (k : ℕ) + ζ⁻¹ ^ ((k : ℕ) + 2)) :=
  rfl

private lemma hasDerivAt_mobius_term (c₀ : ℝ) {ζ : ℂ} (hζ1 : ζ ≠ 1) :
    HasDerivAt (fun z : ℂ ↦ Complex.I * (c₀ : ℂ) * ((1 + z) / (1 - z)))
      (2 * Complex.I * (c₀ : ℂ) / (1 - ζ) ^ 2) ζ := by
  have h1 : HasDerivAt (fun z : ℂ ↦ 1 + z) 1 ζ := (hasDerivAt_id ζ).const_add 1
  have h2 : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) ζ := (hasDerivAt_id ζ).const_sub 1
  have hne : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have hdiv : HasDerivAt (fun z : ℂ ↦ (1 + z) / (1 - z))
      ((1 * (1 - ζ) - (1 + ζ) * (-1)) / (1 - ζ) ^ 2) ζ :=
    h1.div h2 hne
  have hmul : HasDerivAt (fun z : ℂ ↦ Complex.I * (c₀ : ℂ) * ((1 + z) / (1 - z)))
      ((Complex.I * (c₀ : ℂ)) * ((1 * (1 - ζ) - (1 + ζ) * (-1)) / (1 - ζ) ^ 2)) ζ :=
    hdiv.const_mul (Complex.I * (c₀ : ℂ))
  convert hmul using 1
  ring

private lemma hasDerivAt_laurent_term {ζ : ℂ} (hζ0 : ζ ≠ 0) (k : ℕ) :
    HasDerivAt (fun z : ℂ ↦ z ^ (k + 1) - z⁻¹ ^ (k + 1))
      (((k + 1 : ℕ) : ℂ) * (ζ ^ k + ζ⁻¹ ^ (k + 2))) ζ := by
  have hpow : HasDerivAt (fun z : ℂ ↦ z ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * ζ ^ k) ζ := by
    simpa using hasDerivAt_pow (k + 1) ζ
  have hpow_ne : ζ ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hζ0
  have hinv_raw : HasDerivAt (fun z : ℂ ↦ (z ^ (k + 1))⁻¹)
      (-(((k + 1 : ℕ) : ℂ) * ζ ^ k) / (ζ ^ (k + 1)) ^ 2) ζ :=
    hpow.inv hpow_ne
  have hinv : HasDerivAt (fun z : ℂ ↦ z⁻¹ ^ (k + 1))
      (-(((k + 1 : ℕ) : ℂ) * ζ⁻¹ ^ (k + 2))) ζ := by
    have hfn : (fun z : ℂ ↦ z⁻¹ ^ (k + 1)) = (fun z : ℂ ↦ (z ^ (k + 1))⁻¹) := by
      ext z
      exact inv_pow z (k + 1)
    rw [hfn]
    convert hinv_raw using 1
    rw [inv_pow]
    have hpow_split : (ζ ^ (k + 1)) ^ 2 = ζ ^ k * ζ ^ (k + 2) := by
      ring
    rw [hpow_split]
    have hzk : ζ ^ k ≠ 0 := pow_ne_zero k hζ0
    have hzk2 : ζ ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hζ0
    field_simp
  convert hpow.sub hinv using 1
  ring

/-- `conformalMap c₀ c` has complex derivative `conformalMapDeriv c₀ c ζ` at every
`ζ ∈ ℂ \ {0, 1}`. -/
theorem hasDerivAt_conformalMap {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) {ζ : ℂ}
    (hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1) :
    HasDerivAt (conformalMap c₀ c) (conformalMapDeriv c₀ c ζ) ζ := by
  have hmob := hasDerivAt_mobius_term c₀ hζ1
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun z : ℂ ↦ (c k : ℂ) * (z ^ ((k : ℕ) + 1) - z⁻¹ ^ ((k : ℕ) + 1)))
        ((((k : ℕ) + 1 : ℕ) : ℂ) * (c k : ℂ) * (ζ ^ (k : ℕ) + ζ⁻¹ ^ ((k : ℕ) + 2))) ζ := by
    intro k _
    have hk := (hasDerivAt_laurent_term hζ0 (k : ℕ)).const_mul (c k : ℂ)
    convert hk using 1
    ring
  have hsum : HasDerivAt
      (fun z : ℂ ↦ ∑ k : Fin n, (c k : ℂ) * (z ^ ((k : ℕ) + 1) - z⁻¹ ^ ((k : ℕ) + 1)))
      (∑ k : Fin n, (((k : ℕ) + 1 : ℕ) : ℂ) * (c k : ℂ) *
        (ζ ^ (k : ℕ) + ζ⁻¹ ^ ((k : ℕ) + 2))) ζ :=
    HasDerivAt.fun_sum hterm
  exact hmob.fun_add (hsum.const_mul Complex.I)

/-- `conformalMap c₀ c` is holomorphic on `ℂ \ {0, 1}`. -/
theorem differentiableOn_conformalMap {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) :
    DifferentiableOn ℂ (conformalMap c₀ c) {ζ : ℂ | ζ ≠ 0 ∧ ζ ≠ 1} := by
  intro ζ hζ
  exact (hasDerivAt_conformalMap c₀ c hζ.1 hζ.2).differentiableAt.differentiableWithinAt

/-- The annulus `{ζ : ℂ | α < ‖ζ‖ ∧ ‖ζ‖ < 1}` equals `Complex.openAnnulusAt 0 α 1`. -/
theorem annulus_eq_openAnnulusAt (α : ℝ) :
    {ζ : ℂ | α < ‖ζ‖ ∧ ‖ζ‖ < 1} = Complex.openAnnulusAt 0 α 1 := by
  ext ζ
  simp [Complex.mem_openAnnulusAt]

/-- For `0 ≤ α`, `conformalMap c₀ c` is holomorphic on `Complex.openAnnulusAt 0 α 1`. -/
theorem differentiableOn_conformalMap_openAnnulusAt {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ)
    {α : ℝ} (hα : 0 ≤ α) :
    DifferentiableOn ℂ (conformalMap c₀ c) (Complex.openAnnulusAt 0 α 1) := by
  refine (differentiableOn_conformalMap c₀ c).mono ?_
  intro ζ hζ
  rw [Complex.mem_openAnnulusAt, sub_zero] at hζ
  refine ⟨?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hζ
    linarith [hζ.1]
  · intro h1
    rw [h1, norm_one] at hζ
    linarith [hζ.2]

/-- For `0 ≤ α`, `conformalMap c₀ c` is holomorphic on `{ζ : ℂ | α < ‖ζ‖ ∧ ‖ζ‖ < 1}`. -/
theorem differentiableOn_conformalMap_annulus {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ)
    {α : ℝ} (hα : 0 ≤ α) :
    DifferentiableOn ℂ (conformalMap c₀ c) {ζ : ℂ | α < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
  rw [annulus_eq_openAnnulusAt α]
  exact differentiableOn_conformalMap_openAnnulusAt c₀ c hα

/-- At any `ζ ∈ ℂ \ {0, 1}` with nonvanishing derivative `conformalMapDeriv c₀ c ζ ≠ 0`,
`conformalMap c₀ c` is conformal at `ζ`. -/
theorem conformalAt_conformalMap {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) {ζ : ℂ}
    (hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1) (hderiv : conformalMapDeriv c₀ c ζ ≠ 0) :
    ConformalAt (conformalMap c₀ c) ζ := by
  have hd := hasDerivAt_conformalMap c₀ c hζ0 hζ1
  exact hd.differentiableAt.conformalAt (by rw [hd.deriv]; exact hderiv)

end PolarAndHolomorphic

/-! ### 3. Boundary Reductions, Reflection Symmetry, and Periodicity -/

section SymmetryAndBoundary

/-- On the outer boundary circle `ρ = 1`, the vertical coordinate `y(1, θ)` vanishes identically. -/
@[simp, grind =]
theorem rectY_one_eq_zero {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (θ : ℝ) :
    rectY c₀ c 1 θ = 0 := by
  simp [rectY_def]

/-- On the outer boundary circle `ρ = 1` away from the point at infinity (`cos θ ≠ 1`),
`rectX c₀ c 1 θ` reduces to the ground-surface parameterization `outerX c₀ c θ`. -/
theorem rectX_one_eq_outerX {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) {θ : ℝ}
    (hθ : Real.cos θ ≠ 1) :
    rectX c₀ c 1 θ = outerX c₀ c θ := by
  simp only [rectX_def, outerX_def, one_pow, inv_one]
  have hsub : 1 - Real.cos θ ≠ 0 := sub_ne_zero.mpr hθ.symm
  have hden : 1 + 1 - 2 * 1 * Real.cos θ = 2 * (1 - Real.cos θ) := by ring
  have hmob : -c₀ * (2 * 1 * Real.sin θ / (1 + 1 - 2 * 1 * Real.cos θ)) =
      -c₀ * (Real.sin θ / (1 - Real.cos θ)) := by
    rw [hden]
    field_simp
  rw [hmob]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Along the outer circle `ρ = 1` away from `cos θ = 1`, the real part of `polarConformalMap`
equals `outerX c₀ c θ`. -/
theorem polarConformalMap_one_re_eq_outerX {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) {θ : ℝ}
    (hθ : Real.cos θ ≠ 1) :
    (polarConformalMap c₀ c 1 θ).re = outerX c₀ c θ := by
  have hden : 1 + (1 : ℝ) ^ 2 - 2 * 1 * Real.cos θ ≠ 0 := by
    intro h
    apply hθ
    linarith
  rw [polarConformalMap_re c₀ c one_ne_zero hden, rectX_one_eq_outerX c₀ c hθ]

/-- Along the outer circle `ρ = 1`, `rectY` agrees with `outerY = 0`. -/
theorem rectY_one_eq_outerY {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (θ : ℝ) :
    rectY c₀ c 1 θ = outerY := by
  rw [rectY_one_eq_zero, outerY_eq]

/-- Along the outer circle `ρ = 1` away from `cos θ = 1`, the imaginary part of
`polarConformalMap` equals `outerY = 0`. -/
theorem polarConformalMap_one_im_eq_outerY {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) {θ : ℝ}
    (hθ : Real.cos θ ≠ 1) :
    (polarConformalMap c₀ c 1 θ).im = outerY := by
  have hden : 1 + (1 : ℝ) ^ 2 - 2 * 1 * Real.cos θ ≠ 0 := by
    intro h
    apply hθ
    linarith
  rw [polarConformalMap_im c₀ c one_ne_zero hden, rectY_one_eq_outerY]

/-- Along the outer boundary circle `ρ = 1` away from `cos θ = 1`, `polarConformalMap c₀ c 1 θ`
maps onto the real axis `y = 0` as `(outerX c₀ c θ : ℂ)`. -/
theorem polarConformalMap_one_eq {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) {θ : ℝ}
    (hθ : Real.cos θ ≠ 1) :
    polarConformalMap c₀ c 1 θ = (outerX c₀ c θ : ℂ) := by
  apply Complex.ext
  · simp [polarConformalMap_one_re_eq_outerX c₀ c hθ]
  · simp [polarConformalMap_one_im_eq_outerY c₀ c hθ]

/-- Odd reflection symmetry `x(ρ, -θ) = -x(ρ, θ)` of the horizontal coordinate. -/
@[simp, grind =]
theorem rectX_neg {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ρ θ : ℝ) :
    rectX c₀ c ρ (-θ) = -rectX c₀ c ρ θ := by
  simp only [rectX_def, Real.sin_neg, Real.cos_neg, mul_neg]
  rw [Finset.sum_neg_distrib]
  ring

/-- Even reflection symmetry `y(ρ, -θ) = y(ρ, θ)` of the vertical coordinate. -/
@[simp, grind =]
theorem rectY_neg {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ρ θ : ℝ) :
    rectY c₀ c ρ (-θ) = rectY c₀ c ρ θ := by
  simp only [rectY_def, Real.cos_neg, mul_neg]

/-- Odd reflection symmetry `x(α, -θ) = -x(α, θ)` along the inner boundary circle. -/
@[simp, grind =]
theorem innerX_neg {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) :
    innerX c₀ c α (-θ) = -innerX c₀ c α θ :=
  rectX_neg c₀ c α θ

/-- Even reflection symmetry `y(α, -θ) = y(α, θ)` along the inner boundary circle. -/
@[simp, grind =]
theorem innerY_neg {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) :
    innerY c₀ c α (-θ) = innerY c₀ c α θ :=
  rectY_neg c₀ c α θ

/-- Reflection symmetry across the imaginary axis `ω(ρ, -θ) = -conj(ω(ρ, θ))` for `ρ ≠ 0` and
nonvanishing denominator. -/
theorem polarConformalMap_neg_angle {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) {ρ θ : ℝ}
    (hρ : ρ ≠ 0) (hden : 1 + ρ ^ 2 - 2 * ρ * Real.cos θ ≠ 0) :
    polarConformalMap c₀ c ρ (-θ) = -starRingEnd ℂ (polarConformalMap c₀ c ρ θ) := by
  have hden' : 1 + ρ ^ 2 - 2 * ρ * Real.cos (-θ) ≠ 0 := by
    simpa [Real.cos_neg] using hden
  rw [polarConformalMap_eq c₀ c hρ hden', polarConformalMap_eq c₀ c hρ hden,
    rectX_neg, rectY_neg]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

/-- Unconditional reflection symmetry `ω(conj(ζ)) = -conj(ω(ζ))` across the imaginary axis
(Eq. (21)). -/
theorem conformalMap_conj {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ζ : ℂ) :
    conformalMap c₀ c (starRingEnd ℂ ζ) = -starRingEnd ℂ (conformalMap c₀ c ζ) := by
  simp only [conformalMap_def, map_add, map_mul, map_div₀, map_sub, map_one, map_inv₀, map_pow,
    map_sum, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Unconditional reflection symmetry `ω(ρ, -θ) = -conj(ω(ρ, θ))` across the imaginary axis
(Eq. (21)). -/
theorem polarConformalMap_neg_angle_eq {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ρ θ : ℝ) :
    polarConformalMap c₀ c ρ (-θ) = -starRingEnd ℂ (polarConformalMap c₀ c ρ θ) := by
  have harg : (ρ : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
      starRingEnd ℂ ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg]
    ring_nf
  rw [polarConformalMap_def, harg, conformalMap_conj, ← polarConformalMap_def]

/-- At `θ = 0`, the horizontal coordinate `x(ρ, 0)` vanishes (point `P₀` on the symmetry axis). -/
@[simp, grind =]
theorem rectX_zero {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ρ : ℝ) :
    rectX c₀ c ρ 0 = 0 := by
  simp [rectX_def]

/-- At `θ = π`, the horizontal coordinate `x(ρ, π)` vanishes (point `P_π` on the symmetry axis). -/
@[simp, grind =]
theorem rectX_pi {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ρ : ℝ) :
    rectX c₀ c ρ Real.pi = 0 := by
  have hsin : ∀ k : Fin n, Real.sin ((((k : ℕ) : ℝ) + 1) * Real.pi) = 0 := by
    intro k
    have hk : ((((k : ℕ) : ℝ) + 1) * Real.pi) = (((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [hk]
    exact Real.sin_nat_mul_pi ((k : ℕ) + 1)
  simp [rectX_def, hsin]

/-- At `θ = 0`, the inner boundary point lies on the vertical symmetry axis (`x(α, 0) = 0`). -/
@[simp, grind =]
theorem innerX_zero {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α : ℝ) :
    innerX c₀ c α 0 = 0 :=
  rectX_zero c₀ c α

/-- At `θ = π`, the inner boundary point lies on the vertical symmetry axis (`x(α, π) = 0`). -/
@[simp, grind =]
theorem innerX_pi {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α : ℝ) :
    innerX c₀ c α Real.pi = 0 :=
  rectX_pi c₀ c α

/-- Explicit vertical coordinate `y(α, 0)` at the invert point `θ = 0` for `α ≠ 1`. -/
theorem innerY_zero {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) {α : ℝ} (hα : α ≠ 1) :
    innerY c₀ c α 0 =
      c₀ * ((1 + α) / (1 - α)) +
        ∑ k : Fin n, c k * (α ^ ((k : ℕ) + 1) - α⁻¹ ^ ((k : ℕ) + 1)) := by
  simp only [innerY_def, rectY_def, mul_zero, Real.cos_zero, mul_one]
  congr 1
  have hsub : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  have hden : 1 + α ^ 2 - 2 * α = (1 - α) ^ 2 := by ring
  have hnum : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
  rw [hden, hnum]
  field_simp

/-- Explicit vertical coordinate `y(α, π)` at the crown point `θ = π` for `α ≠ -1`. -/
theorem innerY_pi {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) {α : ℝ} (hα : α ≠ -1) :
    innerY c₀ c α Real.pi =
      c₀ * ((1 - α) / (1 + α)) +
        ∑ k : Fin n, c k * (α ^ ((k : ℕ) + 1) - α⁻¹ ^ ((k : ℕ) + 1)) *
          (-1) ^ ((k : ℕ) + 1) := by
  simp only [innerY_def, rectY_def, Real.cos_pi, Real.cos_nat_mul_pi]
  congr 1
  have hadd : 1 + α ≠ 0 := by
    intro h
    apply hα
    linarith
  have hden : 1 + α ^ 2 - 2 * α * -1 = (1 + α) ^ 2 := by ring
  have hnum : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
  rw [hden, hnum]
  field_simp

/-- `2π`-periodicity of `rectX c₀ c ρ θ` in `θ`. -/
@[simp, grind =]
theorem rectX_add_two_pi {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ρ θ : ℝ) :
    rectX c₀ c ρ (θ + 2 * Real.pi) = rectX c₀ c ρ θ := by
  simp only [rectX_def, Real.sin_add_two_pi, Real.cos_add_two_pi]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : (((k : ℕ) + 1 : ℕ) : ℝ) * (θ + 2 * Real.pi) =
      (((k : ℕ) + 1 : ℕ) : ℝ) * θ + ((k : ℕ) + 1 : ℕ) * (2 * Real.pi) := by
    ring
  rw [harg, Real.sin_add_nat_mul_two_pi]

/-- `2π`-periodicity of `rectY c₀ c ρ θ` in `θ`. -/
@[simp, grind =]
theorem rectY_add_two_pi {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ρ θ : ℝ) :
    rectY c₀ c ρ (θ + 2 * Real.pi) = rectY c₀ c ρ θ := by
  simp only [rectY_def, Real.cos_add_two_pi]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : (((k : ℕ) + 1 : ℕ) : ℝ) * (θ + 2 * Real.pi) =
      (((k : ℕ) + 1 : ℕ) : ℝ) * θ + ((k : ℕ) + 1 : ℕ) * (2 * Real.pi) := by
    ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

/-- `2π`-periodicity of `rectX c₀ c ρ` under `- 2π` shifts. -/
@[simp, grind =]
theorem rectX_sub_two_pi {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ρ θ : ℝ) :
    rectX c₀ c ρ (θ - 2 * Real.pi) = rectX c₀ c ρ θ := by
  have h := rectX_add_two_pi c₀ c ρ (θ - 2 * Real.pi)
  simpa only [sub_add_cancel] using h.symm

/-- `2π`-periodicity of `rectY c₀ c ρ` under `- 2π` shifts. -/
@[simp, grind =]
theorem rectY_sub_two_pi {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (ρ θ : ℝ) :
    rectY c₀ c ρ (θ - 2 * Real.pi) = rectY c₀ c ρ θ := by
  have h := rectY_add_two_pi c₀ c ρ (θ - 2 * Real.pi)
  simpa only [sub_add_cancel] using h.symm

/-- `2π`-periodicity of `innerX c₀ c α` under `- 2π` shifts. -/
@[simp, grind =]
theorem innerX_sub_two_pi {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) :
    innerX c₀ c α (θ - 2 * Real.pi) = innerX c₀ c α θ :=
  rectX_sub_two_pi c₀ c α θ

/-- `2π`-periodicity of `innerY c₀ c α` under `- 2π` shifts. -/
@[simp, grind =]
theorem innerY_sub_two_pi {n : ℕ} (c₀ : ℝ) (c : Fin n → ℝ) (α θ : ℝ) :
    innerY c₀ c α (θ - 2 * Real.pi) = innerY c₀ c α θ :=
  rectY_sub_two_pi c₀ c α θ

end SymmetryAndBoundary

end Papers.arxiv_2209_05752
