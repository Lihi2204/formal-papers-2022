module

/- Source paper attribution (adapted work):
Title: Caustics of light rays and Euler's angle of inclination
Authors: Sergiy Koshkin and Ivan Rocha
Source: arXiv:2206.09510 (v1) (https://arxiv.org/abs/2206.09510; published 2022-06-19;
  PUMP Journal of Undergraduate Research, 3 (2020) 205-225)
Copyright: Copyright © 2020, 2022 Sergiy Koshkin and Ivan Rocha (retained under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty disclaimer: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The authors and licensors do not endorse this adapted work or its maintainers. -/

public import PaperLib.Analysis.ODE.LinearScalar
public import Papers.arxiv_2206_09510.CausticSimilarity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Skew-Evolutes: Point-by-Point and Inverse-Position Classifications

Formalization of Sections 3.1–3.2 (, `Def \ref{Skew-ev}`, `\eqref{SkewSimi}`,
`Def \ref{SkewCases}`, `Corollary \ref{Skew12}`, and the Section 3 remarks at l. 291) of
Sergiy Koshkin and Ivan Rocha, *Caustics of light rays and Euler's angle of inclination*
(`arXiv:2206.09510v1`), on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms.

## Main declarations

- **Skew-evolute and similarity predicates** (`Papers.arxiv_2206_09510.*`):
  `skewEvolute`, `skewEvolute_eq`, `skewEvolute_eq_unitNormal`, `skewEvolute_zero_tilt`,
  `skewCausticAngle_eq`, `skewCausticRadius`, `causticRadius_const_tilt`,
  `hasDerivWithinAt_skewEvolute`, `hasDerivAt_skewEvolute`, `simEq_const_tilt_iff`,
  `IsPointByPointSkewSol`, `IsInversePosSkewSol`, `IsDelaySkewSol`, `isDelaySkewSol_zero`,
  `IsDelaySkewSol.add`, `IsDelaySkewSol.smul`, `IsDelaySkewSol.finset_sum`,
  `isDelaySkewSol_neg_iff`, `isCausticSimilarOn_of_isPointByPointSkewSol`,
  `isCausticSimilarOn_reconstructCurve_of_isPointByPointSkewSol`,
  `isCausticSimilarOn_of_isInversePosSkewSol`,
  `isCausticSimilarOn_reconstructCurve_of_isInversePosSkewSol`,
  `isCausticSimilarOn_of_isDelaySkewSol`,
  `isCausticSimilarOn_reconstructCurve_of_isDelaySkewSol`.
- **Point-by-point and inverse-position classifications (`Corollary \ref{Skew12}` and l. 291)**:
  `isPointByPointSkewSol_iff`, `isPointByPointSkewSol_circle_iff`,
  `isPointByPointSkewSol_zero_iff`, `skewEvolute_const_of_isPointByPointSkewSol_zero`,
  `reconstructCurve_exp_eq`, `reconstructCurve_exp_neg_eq_logSpiralCurve`,
  `inversePosSkewSol_firstOrderSystem`, `inversePosSkewSol_secondOrderODE`,
  `inversePosSkewSol_classification`, `isInversePosSkewSol_linear_iff`,
  `isInversePosSkewSol_circleInvolute`, `evolute_of_circleInvolute_isCircle`,
  `isInversePosSkewSol_trig_iff`, `exists_alpha_isInversePosSkewSol_trig`,
  `isInversePosSkewSol_hyperbolic_iff`, `existsUnique_alpha_isInversePosSkewSol_hyperbolic`.
- **Concrete witnesses**:
  `isPointByPointSkewSol_logSpiral_pi_div_four`, `isCausticSimilarOn_logSpiral_pi_div_four`,
  `isPointByPointSkewSol_zero_pi_div_four`, `isInversePosSkewSol_cos_pi_div_four`,
  `isCausticSimilarOn_cos_pi_div_four`, `isInversePosSkewSol_circleInvolute_pi_div_four`,
  `isInversePosSkewSol_cosh_pi_div_three`, `isCausticSimilarOn_cosh_pi_div_three`.

## Source correspondence

- `main.tex` (, ll. 230–292):
  - `Def \ref{Skew-ev}`, `\eqref{SkewSimi}`, `Def \ref{SkewCases}` (ll. 234–245):
    `skewEvolute`, `skewCausticRadius`, `simEq_const_tilt_iff`, `IsPointByPointSkewSol`,
    `IsInversePosSkewSol`, `IsDelaySkewSol`, `isDelaySkewSol_neg_iff`.
  - `Corollary \ref{Skew12}` (ll. 266–280): `isPointByPointSkewSol_iff`,
    `isPointByPointSkewSol_circle_iff`, `isPointByPointSkewSol_zero_iff`,
    `reconstructCurve_exp_eq`, `inversePosSkewSol_firstOrderSystem`,
    `inversePosSkewSol_secondOrderODE`, `inversePosSkewSol_classification`,
    `isInversePosSkewSol_linear_iff`, `isInversePosSkewSol_circleInvolute`.
  - Section 3 remarks (l. 291): `evolute_of_circleInvolute_isCircle`,
    `isInversePosSkewSol_trig_iff`, `exists_alpha_isInversePosSkewSol_trig`,
    `isInversePosSkewSol_hyperbolic_iff`, `existsUnique_alpha_isInversePosSkewSol_hyperbolic`.

## Formalization notes

In `main.tex` (, l. 240), the shift parameter in
the skew-evolute similarity equation `\eqref{SkewSimi}` is written as `\alpha = \beta - \pi/2`;
substituting constant `\phi` into `\eqref{SimEq}` gives `\alpha = \beta - \pi/2 + \phi` (see
`Papers/arxiv_2206_09510/README.md`, `## Formalization Notes`). Because `\beta \in \mathbb{R}`
is arbitrary, `\alpha` still ranges over all of `\mathbb{R}` and the classification over `\alpha`
is unaffected; `simEq_const_tilt_iff` states the exact shift `\beta - \pi / 2 + \varphi₀`.
-/

public section

open Filter Topology EuclideanGeometry
open scoped Real InnerProductSpace

namespace Papers.arxiv_2206_09510

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Private Calculus Helpers -/

private lemma hasDerivAt_comp_const_mul {f : ℝ → ℝ} {f' c θ : ℝ}
    (hf : HasDerivAt f f' (c * θ)) : HasDerivAt (fun t ↦ f (c * t)) (c * f') θ := by
  simpa [Function.comp_def, mul_comm] using hf.comp θ ((hasDerivAt_id θ).const_mul c)

private lemma differentiable_of_hasDerivAt {f f' : ℝ → ℝ} (h : ∀ θ, HasDerivAt f (f' θ) θ) :
    Differentiable ℝ f := fun θ ↦ (h θ).differentiableAt

private lemma contDiff_two_of_deriv {f f' f'' : ℝ → ℝ}
    (hf : ∀ θ, HasDerivAt f (f' θ) θ) (hf' : ∀ θ, HasDerivAt f' (f'' θ) θ)
    (hf'' : Continuous f'') : ContDiff ℝ 2 f := by
  have h1 : ContDiff ℝ 1 (deriv f) := by
    rw [show deriv f = f' from funext fun θ ↦ (hf θ).deriv, contDiff_one_iff_deriv]
    exact ⟨differentiable_of_hasDerivAt hf',
      (show deriv f' = f'' from funext fun θ ↦ (hf' θ).deriv) ▸ hf''⟩
  exact (contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mpr
    ⟨differentiable_of_hasDerivAt hf, fun h ↦ by simp at h, h1⟩

private lemma eq_zero_of_cos_sin_comb {u v ω : ℝ} (hω : ω ≠ 0)
    (h : ∀ θ : ℝ, u * Real.cos (ω * θ) + v * Real.sin (ω * θ) = 0) : u = 0 ∧ v = 0 := by
  have h0 : u = 0 := by simpa using h 0
  have h1 := h (π / (2 * ω))
  rw [show ω * (π / (2 * ω)) = π / 2 by field_simp [hω], Real.cos_pi_div_two,
    Real.sin_pi_div_two, mul_zero, zero_add, mul_one] at h1
  exact ⟨h0, h1⟩

private lemma eq_zero_of_cosh_sinh_comb {u v b : ℝ} (hb : b ≠ 0)
    (h : ∀ θ : ℝ, u * Real.cosh (b * θ) + v * Real.sinh (b * θ) = 0) : u = 0 ∧ v = 0 := by
  have h0 : u = 0 := by simpa using h 0
  have h1 := h (1 / b)
  rw [show b * (1 / b) = 1 by field_simp [hb], h0, zero_mul, zero_add] at h1
  have hsinh1 : Real.sinh 1 ≠ 0 := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)]
  exact ⟨h0, (mul_eq_zero.mp h1).resolve_right hsinh1⟩

private lemma exists_cos_sin_eq_of_sq_add_sq_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ ψ : ℝ, Real.cos ψ = x ∧ Real.sin ψ = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hsq : Real.sin (Real.arccos x) ^ 2 = y ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith)]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact ⟨Real.arccos x, Real.cos_arccos hx1 hx2, hpos⟩
  · exact ⟨-Real.arccos x, by rw [Real.cos_neg, Real.cos_arccos hx1 hx2],
      by rw [Real.sin_neg, hneg, neg_neg]⟩

/-! ### Section 1: Skew-Evolute and Similarity Predicates -/

section SkewEvoluteDefs

/-- The **skew-evolute** of a plane curve `r` with radius `R` at constant tilting angle `φ₀`. -/
noncomputable def skewEvolute (r : ℝ → ℝ²) (R : ℝ → ℝ) (φ₀ : ℝ) (θ : ℝ) : ℝ² :=
  conormalCaustic r R (fun _ ↦ φ₀) (fun _ ↦ 0) θ

/-- Definitional unfolding of `skewEvolute`. -/
theorem skewEvolute_def (r : ℝ → ℝ²) (R : ℝ → ℝ) (φ₀ : ℝ) :
    skewEvolute r R φ₀ = fun θ ↦ conormalCaustic r R (fun _ ↦ φ₀) (fun _ ↦ 0) θ := by rfl

/-- Pointwise evaluation of `skewEvolute`. -/
@[simp, grind =]
theorem skewEvolute_apply (r : ℝ → ℝ²) (R : ℝ → ℝ) (φ₀ θ : ℝ) :
    skewEvolute r R φ₀ θ = conormalCaustic r R (fun _ ↦ φ₀) (fun _ ↦ 0) θ := by rfl

/-- Explicit ray-envelope formula for the skew-evolute. -/
theorem skewEvolute_eq (r : ℝ → ℝ²) (R : ℝ → ℝ) (φ₀ θ : ℝ) :
    skewEvolute r R φ₀ θ = r θ + (R θ * Real.cos φ₀) • conormalField (fun _ ↦ φ₀) θ := by
  rw [skewEvolute_apply, conormalCaustic_apply, sub_zero, div_one]

/-- Normal-direction formula for the skew-evolute. -/
theorem skewEvolute_eq_unitNormal (r : ℝ → ℝ²) (R : ℝ → ℝ) (φ₀ θ : ℝ) :
    skewEvolute r R φ₀ θ = r θ + (R θ * Real.cos φ₀) • unitNormal (θ - φ₀) := by
  rw [skewEvolute_eq, conormalField_eq_unitNormal]

/-- At zero tilting angle `φ₀ = 0`, the skew-evolute coincides with the evolute. -/
theorem skewEvolute_zero_tilt (r : ℝ → ℝ²) (R : ℝ → ℝ) (θ : ℝ) :
    skewEvolute r R 0 θ = evoluteCurve r R θ := by
  rw [skewEvolute_apply, conormalCaustic_zero_tilt_at rfl rfl]

/-- Angle of inclination of the skew-evolute at constant tilting angle `φ₀`. -/
theorem skewCausticAngle_eq (φ₀ θ : ℝ) :
    causticAngle (fun _ ↦ φ₀) θ = θ + π / 2 - φ₀ := by rw [causticAngle_apply]

/-- Signed radius of curvature of the skew-evolute at constant tilting angle `φ₀`. -/
noncomputable def skewCausticRadius (R R' : ℝ → ℝ) (φ₀ : ℝ) (θ : ℝ) : ℝ :=
  Real.sin φ₀ * R θ + Real.cos φ₀ * R' θ

/-- Definitional unfolding of `skewCausticRadius`. -/
theorem skewCausticRadius_def (R R' : ℝ → ℝ) (φ₀ : ℝ) :
    skewCausticRadius R R' φ₀ = fun θ ↦ Real.sin φ₀ * R θ + Real.cos φ₀ * R' θ := by rfl

/-- Pointwise evaluation of `skewCausticRadius`. -/
@[simp, grind =]
theorem skewCausticRadius_apply (R R' : ℝ → ℝ) (φ₀ θ : ℝ) :
    skewCausticRadius R R' φ₀ θ = Real.sin φ₀ * R θ + Real.cos φ₀ * R' θ := by rfl

/-- Specialization of `causticRadius` to constant tilting angle `φ₀`. -/
theorem causticRadius_const_tilt (R R' : ℝ → ℝ) (φ₀ θ : ℝ) :
    causticRadius R R' (fun _ ↦ φ₀) (fun _ ↦ 0) (fun _ ↦ 0) θ =
      skewCausticRadius R R' φ₀ θ := by
  rw [causticRadius_apply, skewCausticRadius_apply]; ring

/-- Derivative within `S` of `skewEvolute r R φ₀` at `θ`. -/
theorem hasDerivWithinAt_skewEvolute {r : ℝ → ℝ²} {R R' : ℝ → ℝ} {S : Set ℝ} {φ₀ θ : ℝ}
    (hr : HasDerivWithinAt r (R θ • unitTangent θ) S θ) (hR : HasDerivWithinAt R (R' θ) S θ) :
    HasDerivWithinAt (skewEvolute r R φ₀)
      (skewCausticRadius R R' φ₀ θ • unitTangent (θ + π / 2 - φ₀)) S θ := by
  have hc := hasDerivWithinAt_conormalCaustic (φ := fun _ ↦ φ₀) (φ' := fun _ ↦ 0)
    (φ'' := fun _ ↦ 0) zero_ne_one hr hR (hasDerivWithinAt_const θ S φ₀)
    (hasDerivWithinAt_const θ S 0)
  rw [sub_zero, one_mul, causticRadius_const_tilt, skewCausticAngle_eq] at hc
  simpa only [skewEvolute_def] using hc

/-- Derivative of `skewEvolute r R φ₀` at `θ`. -/
theorem hasDerivAt_skewEvolute {r : ℝ → ℝ²} {R R' : ℝ → ℝ} {φ₀ θ : ℝ}
    (hr : HasDerivAt r (R θ • unitTangent θ) θ) (hR : HasDerivAt R (R' θ) θ) :
    HasDerivAt (skewEvolute r R φ₀)
      (skewCausticRadius R R' φ₀ θ • unitTangent (θ + π / 2 - φ₀)) θ := by
  rw [← hasDerivWithinAt_univ] at hr hR ⊢; exact hasDerivWithinAt_skewEvolute hr hR

/-- Constant-tilt specialization of `SimEq` with exact angle shift `α = β - π / 2 + φ₀`. -/
theorem simEq_const_tilt_iff {R R' : ℝ → ℝ} {φ₀ a β : ℝ} {sgn : ℤ} {θ : ℝ} :
    SimEq R R' (fun _ ↦ φ₀) (fun _ ↦ 0) (fun _ ↦ 0) a β sgn θ ↔
      Real.cos φ₀ * R' θ + Real.sin φ₀ * R θ =
        a * R ((sgn : ℝ) * (θ - (β - π / 2 + φ₀))) := by
  rw [simEq_iff, causticRadius_const_tilt, skewCausticRadius_apply, skewCausticAngle_eq,
    show θ + π / 2 - φ₀ - β = θ - (β - π / 2 + φ₀) by ring, add_comm (Real.sin φ₀ * R θ)]

/-- Point-by-point skew-evolute similarity: `cos φ₀ * R'(θ) + sin φ₀ * R(θ) = a * R(θ)`. -/
def IsPointByPointSkewSol (R : ℝ → ℝ) (φ₀ a : ℝ) : Prop :=
  Differentiable ℝ R ∧ ∀ θ, Real.cos φ₀ * deriv R θ + Real.sin φ₀ * R θ = a * R θ

/-- Definitional unfolding of `IsPointByPointSkewSol`. -/
theorem isPointByPointSkewSol_def (R : ℝ → ℝ) (φ₀ a : ℝ) :
    IsPointByPointSkewSol R φ₀ a =
      (Differentiable ℝ R ∧
        ∀ θ, Real.cos φ₀ * deriv R θ + Real.sin φ₀ * R θ = a * R θ) := by rfl

/-- Equivalence unfolding of `IsPointByPointSkewSol`. -/
@[simp, grind =]
theorem isPointByPointSkewSol_iff_deriv {R : ℝ → ℝ} {φ₀ a : ℝ} :
    IsPointByPointSkewSol R φ₀ a ↔
      Differentiable ℝ R ∧
        ∀ θ, Real.cos φ₀ * deriv R θ + Real.sin φ₀ * R θ = a * R θ := by rfl

/-- Helper constructor for `IsPointByPointSkewSol` from an explicit derivative `R'`. -/
theorem isPointByPointSkewSol_of_hasDerivAt {R R' : ℝ → ℝ} {φ₀ a : ℝ}
    (hR : ∀ θ, HasDerivAt R (R' θ) θ)
    (heq : ∀ θ, Real.cos φ₀ * R' θ + Real.sin φ₀ * R θ = a * R θ) :
    IsPointByPointSkewSol R φ₀ a :=
  ⟨differentiable_of_hasDerivAt hR, fun θ ↦ by rw [(hR θ).deriv]; exact heq θ⟩

/-- Inverse-position skew-evolute similarity: `cos φ₀ * R'(θ) + sin φ₀ * R(θ) = a * R(α - θ)`. -/
def IsInversePosSkewSol (R : ℝ → ℝ) (φ₀ a α : ℝ) : Prop :=
  Differentiable ℝ R ∧ ∀ θ, Real.cos φ₀ * deriv R θ + Real.sin φ₀ * R θ = a * R (α - θ)

/-- Definitional unfolding of `IsInversePosSkewSol`. -/
theorem isInversePosSkewSol_def (R : ℝ → ℝ) (φ₀ a α : ℝ) :
    IsInversePosSkewSol R φ₀ a α =
      (Differentiable ℝ R ∧
        ∀ θ, Real.cos φ₀ * deriv R θ + Real.sin φ₀ * R θ = a * R (α - θ)) := by rfl

/-- Equivalence unfolding of `IsInversePosSkewSol`. -/
@[simp, grind =]
theorem isInversePosSkewSol_iff {R : ℝ → ℝ} {φ₀ a α : ℝ} :
    IsInversePosSkewSol R φ₀ a α ↔
      Differentiable ℝ R ∧
        ∀ θ, Real.cos φ₀ * deriv R θ + Real.sin φ₀ * R θ = a * R (α - θ) := by rfl

/-- Helper constructor for `IsInversePosSkewSol` from an explicit derivative `R'`. -/
theorem isInversePosSkewSol_of_hasDerivAt {R R' : ℝ → ℝ} {φ₀ a α : ℝ}
    (hR : ∀ θ, HasDerivAt R (R' θ) θ)
    (heq : ∀ θ, Real.cos φ₀ * R' θ + Real.sin φ₀ * R θ = a * R (α - θ)) :
    IsInversePosSkewSol R φ₀ a α :=
  ⟨differentiable_of_hasDerivAt hR, fun θ ↦ by rw [(hR θ).deriv]; exact heq θ⟩

/-- Delay/advance skew-evolute similarity: `cos φ₀ * R'(θ) + sin φ₀ * R(θ) = a * R(θ - α)`. -/
def IsDelaySkewSol (R : ℝ → ℝ) (φ₀ a α : ℝ) : Prop :=
  Differentiable ℝ R ∧ ∀ θ, Real.cos φ₀ * deriv R θ + Real.sin φ₀ * R θ = a * R (θ - α)

/-- Definitional unfolding of `IsDelaySkewSol`. -/
theorem isDelaySkewSol_def (R : ℝ → ℝ) (φ₀ a α : ℝ) :
    IsDelaySkewSol R φ₀ a α =
      (Differentiable ℝ R ∧
        ∀ θ, Real.cos φ₀ * deriv R θ + Real.sin φ₀ * R θ = a * R (θ - α)) := by rfl

/-- Equivalence unfolding of `IsDelaySkewSol`. -/
@[simp, grind =]
theorem isDelaySkewSol_iff {R : ℝ → ℝ} {φ₀ a α : ℝ} :
    IsDelaySkewSol R φ₀ a α ↔
      Differentiable ℝ R ∧
        ∀ θ, Real.cos φ₀ * deriv R θ + Real.sin φ₀ * R θ = a * R (θ - α) := by rfl

/-- Helper constructor for `IsDelaySkewSol` from an explicit derivative `R'`. -/
theorem isDelaySkewSol_of_hasDerivAt {R R' : ℝ → ℝ} {φ₀ a α : ℝ}
    (hR : ∀ θ, HasDerivAt R (R' θ) θ)
    (heq : ∀ θ, Real.cos φ₀ * R' θ + Real.sin φ₀ * R θ = a * R (θ - α)) :
    IsDelaySkewSol R φ₀ a α :=
  ⟨differentiable_of_hasDerivAt hR, fun θ ↦ by rw [(hR θ).deriv]; exact heq θ⟩

/-- Zero solves the delay skew-evolute equation for all parameters. -/
theorem isDelaySkewSol_zero (φ₀ a α : ℝ) : IsDelaySkewSol 0 φ₀ a α :=
  ⟨differentiable_const 0, fun θ ↦ by simp⟩

/-- Additivity of delay skew-evolute solutions. -/
theorem IsDelaySkewSol.add {R₁ R₂ : ℝ → ℝ} {φ₀ a α : ℝ}
    (h₁ : IsDelaySkewSol R₁ φ₀ a α) (h₂ : IsDelaySkewSol R₂ φ₀ a α) :
    IsDelaySkewSol (R₁ + R₂) φ₀ a α := by
  refine isDelaySkewSol_of_hasDerivAt
    (fun θ ↦ (h₁.1 θ).hasDerivAt.add (h₂.1 θ).hasDerivAt) fun θ ↦ ?_
  simp only [Pi.add_apply]; linear_combination h₁.2 θ + h₂.2 θ

/-- Scalar homogeneity of delay skew-evolute solutions. -/
theorem IsDelaySkewSol.smul {R : ℝ → ℝ} {φ₀ a α : ℝ}
    (h : IsDelaySkewSol R φ₀ a α) (c : ℝ) : IsDelaySkewSol (fun θ ↦ c * R θ) φ₀ a α := by
  refine isDelaySkewSol_of_hasDerivAt (fun θ ↦ (h.1 θ).hasDerivAt.const_mul c) fun θ ↦ ?_
  linear_combination c * h.2 θ

/-- Finite-sum superposition of delay skew-evolute solutions. -/
theorem IsDelaySkewSol.finset_sum {ι : Type*} (s : Finset ι) {R : ι → ℝ → ℝ} {φ₀ a α : ℝ}
    (h : ∀ i ∈ s, IsDelaySkewSol (R i) φ₀ a α) :
    IsDelaySkewSol (fun θ ↦ ∑ i ∈ s, R i θ) φ₀ a α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsum := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    convert hsum using 1; ext θ; simp [Finset.sum_insert hi]

/-- Advance-to-delay sign-flip symmetry: `(fun θ ↦ R (-θ))` solves the delay equation with
parameters `(-φ₀, -a, -α)` iff `R` solves it with `(φ₀, a, α)`. -/
theorem isDelaySkewSol_neg_iff (R : ℝ → ℝ) (φ₀ a α : ℝ) :
    IsDelaySkewSol (fun θ ↦ R (-θ)) (-φ₀) (-a) (-α) ↔ IsDelaySkewSol R φ₀ a α := by
  constructor
  · rintro ⟨hd, heq⟩
    have hdR : Differentiable ℝ R := by simpa [Function.comp_def] using hd.comp differentiable_neg
    refine ⟨hdR, fun θ ↦ ?_⟩
    have hcomp : HasDerivAt (fun t ↦ R (-t)) (-deriv R θ) (-θ) :=
      ((hdR θ).hasDerivAt.comp_of_eq (-θ) (hasDerivAt_neg (-θ)) (by simp)).congr_deriv (by ring)
    have hspec := heq (-θ); dsimp only at hspec
    rw [hcomp.deriv, Real.cos_neg, Real.sin_neg, neg_neg,
      show -θ - -α = -(θ - α) by ring, neg_neg] at hspec
    linarith
  · rintro ⟨hd, heq⟩
    refine isDelaySkewSol_of_hasDerivAt (R' := fun θ ↦ -deriv R (-θ))
      (fun θ ↦ ((hd (-θ)).hasDerivAt.comp θ (hasDerivAt_neg θ)).congr_deriv (by ring)) fun θ ↦ ?_
    rw [Real.cos_neg, Real.sin_neg, show -(θ - -α) = -θ - α by ring]; linarith [heq (-θ)]

private theorem isCausticSimilarOn_of_const_tilt_simEq {r : ℝ → ℝ²} {R : ℝ → ℝ}
    {φ₀ a β : ℝ} {sgn : ℤ} (hs : sgn = 1 ∨ sgn = -1) (hr : IsInclinationParam r R)
    (hR : Differentiable ℝ R)
    (hsim : ∀ θ, Real.cos φ₀ * deriv R θ + Real.sin φ₀ * R θ =
      a * R ((sgn : ℝ) * (θ - (β - π / 2 + φ₀)))) :
    IsCausticSimilarOn Set.univ r R (fun _ ↦ φ₀) (fun _ ↦ 0) a β sgn :=
  isCausticSimilarOn_of_simEq_of_isOpen isOpen_univ isPreconnected_univ hs hr
    (fun θ _ ↦ (hR θ).hasDerivAt.hasDerivWithinAt)
    (fun θ _ ↦ hasDerivWithinAt_const θ Set.univ φ₀)
    (fun θ _ ↦ hasDerivWithinAt_const θ Set.univ 0)
    (fun _ _ ↦ zero_ne_one) (fun θ _ ↦ simEq_const_tilt_iff.mpr (hsim θ))

/-- Geometric similarity bridge for point-by-point solutions along `r`. -/
theorem isCausticSimilarOn_of_isPointByPointSkewSol {r : ℝ → ℝ²} {R : ℝ → ℝ} {φ₀ a : ℝ}
    (hr : IsInclinationParam r R) (hsol : IsPointByPointSkewSol R φ₀ a) :
    IsCausticSimilarOn Set.univ r R (fun _ ↦ φ₀) (fun _ ↦ 0) a (π / 2 - φ₀) 1 :=
  isCausticSimilarOn_of_const_tilt_simEq (Or.inl rfl) hr hsol.1 fun θ ↦ by
    simpa [sub_self] using hsol.2 θ

/-- Geometric similarity bridge for point-by-point solutions via `reconstructCurve`. -/
theorem isCausticSimilarOn_reconstructCurve_of_isPointByPointSkewSol {R : ℝ → ℝ}
    {φ₀ a θ₀ : ℝ} {r₀ : ℝ²} (hsol : IsPointByPointSkewSol R φ₀ a) :
    IsCausticSimilarOn Set.univ (reconstructCurve R θ₀ r₀) R (fun _ ↦ φ₀) (fun _ ↦ 0)
      a (π / 2 - φ₀) 1 :=
  isCausticSimilarOn_of_isPointByPointSkewSol
    (isInclinationParam_reconstructCurve hsol.1.continuous θ₀ r₀) hsol

/-- Geometric similarity bridge for inverse-position solutions along `r`. -/
theorem isCausticSimilarOn_of_isInversePosSkewSol {r : ℝ → ℝ²} {R : ℝ → ℝ} {φ₀ a α : ℝ}
    (hr : IsInclinationParam r R) (hsol : IsInversePosSkewSol R φ₀ a α) :
    IsCausticSimilarOn Set.univ r R (fun _ ↦ φ₀) (fun _ ↦ 0) a (α + π / 2 - φ₀) (-1) :=
  isCausticSimilarOn_of_const_tilt_simEq (Or.inr rfl) hr hsol.1 fun θ ↦ by
    simpa [show (-1 : ℝ) * (θ - (α + π / 2 - φ₀ - π / 2 + φ₀)) = α - θ by ring] using hsol.2 θ

/-- Geometric similarity bridge for inverse-position solutions via `reconstructCurve`. -/
theorem isCausticSimilarOn_reconstructCurve_of_isInversePosSkewSol {R : ℝ → ℝ}
    {φ₀ a α θ₀ : ℝ} {r₀ : ℝ²} (hsol : IsInversePosSkewSol R φ₀ a α) :
    IsCausticSimilarOn Set.univ (reconstructCurve R θ₀ r₀) R (fun _ ↦ φ₀) (fun _ ↦ 0)
      a (α + π / 2 - φ₀) (-1) :=
  isCausticSimilarOn_of_isInversePosSkewSol
    (isInclinationParam_reconstructCurve hsol.1.continuous θ₀ r₀) hsol

/-- Geometric similarity bridge for delay solutions along `r`. -/
theorem isCausticSimilarOn_of_isDelaySkewSol {r : ℝ → ℝ²} {R : ℝ → ℝ} {φ₀ a α : ℝ}
    (hr : IsInclinationParam r R) (hsol : IsDelaySkewSol R φ₀ a α) :
    IsCausticSimilarOn Set.univ r R (fun _ ↦ φ₀) (fun _ ↦ 0) a (α + π / 2 - φ₀) 1 :=
  isCausticSimilarOn_of_const_tilt_simEq (Or.inl rfl) hr hsol.1 fun θ ↦ by
    simpa [show (1 : ℝ) * (θ - (α + π / 2 - φ₀ - π / 2 + φ₀)) = θ - α by ring] using hsol.2 θ

/-- Geometric similarity bridge for delay solutions via `reconstructCurve`. -/
theorem isCausticSimilarOn_reconstructCurve_of_isDelaySkewSol {R : ℝ → ℝ}
    {φ₀ a α θ₀ : ℝ} {r₀ : ℝ²} (hsol : IsDelaySkewSol R φ₀ a α) :
    IsCausticSimilarOn Set.univ (reconstructCurve R θ₀ r₀) R (fun _ ↦ φ₀) (fun _ ↦ 0)
      a (α + π / 2 - φ₀) 1 :=
  isCausticSimilarOn_of_isDelaySkewSol
    (isInclinationParam_reconstructCurve hsol.1.continuous θ₀ r₀) hsol

end SkewEvoluteDefs

/-! ### Section 2: Point-by-Point and Inverse-Position Classifications -/

section PointByPointAndInversePos

/-- **Point-by-point classification**: for `cos φ₀ ≠ 0`, `R` satisfies the point-by-point
skew-evolute similarity equation iff `R θ = A * exp (((a - sin φ₀) / cos φ₀) * θ)` for some
`A : ℝ`. -/
theorem isPointByPointSkewSol_iff {R : ℝ → ℝ} {φ₀ a : ℝ} (hcos : Real.cos φ₀ ≠ 0) :
    IsPointByPointSkewSol R φ₀ a ↔
      ∃ A : ℝ, ∀ θ, R θ = A * Real.exp (((a - Real.sin φ₀) / Real.cos φ₀) * θ) := by
  set k : ℝ := (a - Real.sin φ₀) / Real.cos φ₀
  constructor
  · rintro ⟨hd, heq⟩
    let g : ℝ → ℝ := fun θ ↦ R θ * Real.exp (-(k * θ))
    have hg : ∀ θ, HasDerivAt g 0 θ := fun θ ↦ by
      have hexp : HasDerivAt (fun t ↦ Real.exp (-(k * t))) (-k * Real.exp (-(k * θ))) θ := by
        simpa [neg_mul] using hasDerivAt_comp_const_mul (Real.hasDerivAt_exp (-k * θ))
      convert (hd θ).hasDerivAt.mul hexp using 1
      have hR' : deriv R θ = k * R θ := by
        have hθ := heq θ; dsimp [k]; field_simp [hcos]; linarith
      rw [hR']; ring
    refine ⟨R 0, fun θ ↦ ?_⟩
    have h0 : R θ * Real.exp (-(k * θ)) = R 0 := by
      simpa [g] using
        is_const_of_deriv_eq_zero (differentiable_of_hasDerivAt hg) (fun t ↦ (hg t).deriv) θ 0
    calc R θ = (R θ * Real.exp (-(k * θ))) * Real.exp (k * θ) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = R 0 * Real.exp (k * θ) := by rw [h0]
  · rintro ⟨A, hR⟩
    rw [show R = fun θ ↦ A * Real.exp (k * θ) from funext hR]
    refine isPointByPointSkewSol_of_hasDerivAt (R' := fun θ ↦ A * (k * Real.exp (k * θ)))
      (fun θ ↦ (hasDerivAt_comp_const_mul (Real.hasDerivAt_exp (k * θ))).const_mul A) fun θ ↦ ?_
    dsimp [k]; field_simp [hcos]; ring

/-- Degenerate circle case (`a = sin φ₀`) of the point-by-point skew-evolute equation. -/
theorem isPointByPointSkewSol_circle_iff {R : ℝ → ℝ} {φ₀ : ℝ} (hcos : Real.cos φ₀ ≠ 0) :
    IsPointByPointSkewSol R φ₀ (Real.sin φ₀) ↔ ∃ A : ℝ, ∀ θ, R θ = A := by
  rw [isPointByPointSkewSol_iff hcos]; simp

/-- Single-point caustic case (`a = 0`) of the point-by-point skew-evolute equation. -/
theorem isPointByPointSkewSol_zero_iff {R : ℝ → ℝ} {φ₀ : ℝ} (hcos : Real.cos φ₀ ≠ 0) :
    IsPointByPointSkewSol R φ₀ 0 ↔ ∃ A : ℝ, ∀ θ, R θ = A * Real.exp (-Real.tan φ₀ * θ) := by
  rw [isPointByPointSkewSol_iff hcos]
  simp only [zero_sub, neg_div, ← Real.tan_eq_sin_div_cos]

/-- When `a = 0`, any inclination-parametrized solution of the point-by-point skew-evolute
equation has a constant (single-point) skew-evolute. -/
theorem skewEvolute_const_of_isPointByPointSkewSol_zero {r : ℝ → ℝ²} {R : ℝ → ℝ} {φ₀ : ℝ}
    (hr : IsInclinationParam r R) (hsol : IsPointByPointSkewSol R φ₀ 0) (θ : ℝ) :
    skewEvolute r R φ₀ θ = skewEvolute r R φ₀ 0 := by
  have hd : ∀ t, HasDerivAt (skewEvolute r R φ₀) 0 t := fun t ↦ by
    have hrad : skewCausticRadius R (deriv R) φ₀ t = 0 := by
      rw [skewCausticRadius_apply]; linarith [hsol.2 t]
    have hs := hasDerivAt_skewEvolute (φ₀ := φ₀) (isInclinationParam_iff.mp hr t)
      (hsol.1 t).hasDerivAt
    rwa [hrad, zero_smul] at hs
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) θ 0

/-- Explicit closed-form logarithmic spiral reconstruction from `R(θ) = A * exp (k * θ)`. -/
theorem reconstructCurve_exp_eq (A k : ℝ) (r₀ : ℝ²) (θ : ℝ) :
    reconstructCurve (fun u ↦ A * Real.exp (k * u)) 0 r₀ θ =
      r₀ + (A / (k ^ 2 + 1)) •
        (Real.exp (k * θ) • (k • unitTangent θ - unitNormal θ) -
          (k • unitTangent 0 - unitNormal 0)) := by
  let f : ℝ → ℝ² := fun t ↦ r₀ + (A / (k ^ 2 + 1)) •
    (Real.exp (k * t) • (k • unitTangent t - unitNormal t) - (k • unitTangent 0 - unitNormal 0))
  have hf_param : IsInclinationParam f (fun u ↦ A * Real.exp (k * u)) := by
    rw [isInclinationParam_iff]; intro t
    have hvec : HasDerivAt (fun s ↦ k • unitTangent s - unitNormal s)
        (k • unitNormal t - (-unitTangent t)) t :=
      ((hasDerivAt_unitTangent t).const_smul k).sub (hasDerivAt_unitNormal t)
    have hd : HasDerivAt f ((A / (k ^ 2 + 1)) •
        (Real.exp (k * t) • (k • unitNormal t - (-unitTangent t)) +
          (k * Real.exp (k * t)) • (k • unitTangent t - unitNormal t))) t :=
      ((((hasDerivAt_comp_const_mul (Real.hasDerivAt_exp (k * t))).smul hvec).sub_const
        _).const_smul (A / (k ^ 2 + 1))).const_add r₀
    refine hd.congr_deriv ?_
    have hk2 : k ^ 2 + 1 ≠ 0 := by positivity
    have hsimp : Real.exp (k * t) • (k • unitNormal t - (-unitTangent t)) +
          (k * Real.exp (k * t)) • (k • unitTangent t - unitNormal t) =
        ((k ^ 2 + 1) * Real.exp (k * t)) • unitTangent t := by
      ext i; fin_cases i <;> simp <;> ring
    rw [hsimp, smul_smul]; congr 1; field_simp [hk2]
  have hcont : Continuous (fun u ↦ A * Real.exp (k * u)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have heq := eq_reconstructCurve_of_isInclinationParam hf_param hcont 0 θ
  rw [show f 0 = r₀ by simp [f]] at heq; exact heq.symm

/-- For `A = 1`, `k = -1`, and `r₀ = logSpiralCurve 0`, `reconstructCurve` reproduces
`logSpiralCurve` identically. -/
theorem reconstructCurve_exp_neg_eq_logSpiralCurve (θ : ℝ) :
    reconstructCurve (fun u ↦ Real.exp (-u)) 0 (logSpiralCurve 0) θ = logSpiralCurve θ := by
  rw [show (fun u ↦ Real.exp (-u)) = fun u ↦ 1 * Real.exp ((-1) * u) by ext u; simp,
    reconstructCurve_exp_eq]
  ext i; fin_cases i <;> simp <;> ring

/-- First-order ODE system satisfied by `R` and `Q θ := R (α - θ)` in the inverse-position case
when `cos φ₀ ≠ 0`. -/
theorem inversePosSkewSol_firstOrderSystem {R : ℝ → ℝ} {φ₀ a α : ℝ}
    (hsol : IsInversePosSkewSol R φ₀ a α) (hcos : Real.cos φ₀ ≠ 0) :
    Differentiable ℝ (fun θ ↦ R (α - θ)) ∧
      ∀ θ, HasDerivAt R (-Real.tan φ₀ * R θ + (a / Real.cos φ₀) * R (α - θ)) θ ∧
        HasDerivAt (fun t ↦ R (α - t))
          (Real.tan φ₀ * R (α - θ) - (a / Real.cos φ₀) * R θ) θ := by
  refine ⟨hsol.1.comp ((differentiable_const α).sub differentiable_id), fun θ ↦ ?_⟩
  have h1 : deriv R θ = -Real.tan φ₀ * R θ + (a / Real.cos φ₀) * R (α - θ) := by
    have heq := hsol.2 θ; rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]; linarith
  have h2_raw : deriv R (α - θ) = -Real.tan φ₀ * R (α - θ) + (a / Real.cos φ₀) * R θ := by
    have heq := hsol.2 (α - θ); rw [sub_sub_cancel] at heq
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]; linarith
  have hQat : HasDerivAt (fun t ↦ R (α - t)) (-deriv R (α - θ)) θ := by
    have harg : HasDerivAt (fun t ↦ α - t) (-1) θ := by
      simpa using (hasDerivAt_const θ α).fun_sub (hasDerivAt_id θ)
    change HasDerivAt (R ∘ fun t ↦ α - t) _ θ
    convert (hsol.1 (α - θ)).hasDerivAt.comp θ harg using 1; ring
  refine ⟨h1 ▸ (hsol.1 θ).hasDerivAt, ?_⟩; convert hQat using 1; rw [h2_raw]; ring

/-- Second-order constant-coefficient linear ODE and automatic `C²` regularity for every
inverse-position skew-evolute solution with `cos φ₀ ≠ 0`. -/
theorem inversePosSkewSol_secondOrderODE {R : ℝ → ℝ} {φ₀ a α : ℝ}
    (hsol : IsInversePosSkewSol R φ₀ a α) (hcos : Real.cos φ₀ ≠ 0) :
    ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ 0)
      (fun _ ↦ a ^ 2 / Real.cos φ₀ ^ 2 - Real.tan φ₀ ^ 2) 0 R := by
  obtain ⟨_, hsys⟩ := inversePosSkewSol_firstOrderSystem hsol hcos
  let R₁ : ℝ → ℝ := fun θ ↦ -Real.tan φ₀ * R θ + (a / Real.cos φ₀) * R (α - θ)
  let R₂ : ℝ → ℝ := fun θ ↦ -(a ^ 2 / Real.cos φ₀ ^ 2 - Real.tan φ₀ ^ 2) * R θ
  have hR₁ : ∀ θ, HasDerivAt R₁ (R₂ θ) θ := fun θ ↦ by
    convert (((hsys θ).1.const_mul (-Real.tan φ₀)).add
      ((hsys θ).2.const_mul (a / Real.cos φ₀))) using 1; dsimp [R₂]; ring
  have hC2 : ContDiff ℝ 2 R :=
    contDiff_two_of_deriv (fun θ ↦ (hsys θ).1) hR₁ (hsol.1.continuous.const_mul _)
  refine (ODE.isSecondOrderLinearSol_iff ..).mpr ⟨hC2, fun θ ↦ ?_⟩
  have hiter2 : iteratedDeriv 2 R θ = R₂ θ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv R = R₁ from funext fun t ↦ (hsys t).1.deriv, (hR₁ θ).deriv]
  rw [ODE.secondOrderLinearOp_apply, Pi.zero_apply, hiter2]; dsimp [R₂]; ring

/-- **Complete three-regime classification of inverse-position skew-evolute solutions**:
depending on the sign of `κ := a² / cos² φ₀ - tan² φ₀`, any inverse-position solution is
trigonometric (`κ > 0`), affine (`κ = 0`), or hyperbolic (`κ < 0`). -/
theorem inversePosSkewSol_classification {R : ℝ → ℝ} {φ₀ a α : ℝ}
    (hsol : IsInversePosSkewSol R φ₀ a α) (hcos : Real.cos φ₀ ≠ 0) :
    let κ : ℝ := a ^ 2 / Real.cos φ₀ ^ 2 - Real.tan φ₀ ^ 2
    (0 < κ → ∃ A B : ℝ, ∀ θ,
      R θ = A * Real.cos (Real.sqrt κ * θ) + B * Real.sin (Real.sqrt κ * θ)) ∧
    (κ = 0 → ∃ A B : ℝ, ∀ θ, R θ = A * θ + B) ∧
    (κ < 0 → ∃ A B : ℝ, ∀ θ,
      R θ = A * Real.cosh (Real.sqrt (-κ) * θ) + B * Real.sinh (Real.sqrt (-κ) * θ)) := by
  intro κ
  have hode := inversePosSkewSol_secondOrderODE hsol hcos
  refine ⟨fun hpos ↦ ?_, fun hzero ↦ ?_, fun hneg ↦ ?_⟩
  · have hω : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hode' : ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ -(2 * 0))
        (fun _ ↦ 0 ^ 2 + Real.sqrt κ ^ 2) 0 R := by
      simpa [κ, Real.sq_sqrt hpos.le] using hode
    obtain ⟨c₁, c₂, hc⟩ := (ODE.isSecondOrderLinearSol_const_complexRoots_iff 0 hω R).mp hode'
    exact ⟨c₁, c₂, fun θ ↦ by simpa using hc θ⟩
  · have hode' : ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ -(2 * 0))
        (fun _ ↦ (0 : ℝ) ^ 2) 0 R := by simpa [κ, hzero] using hode
    obtain ⟨c₁, c₂, hc⟩ := (ODE.isSecondOrderLinearSol_const_doubleRoot_iff 0 R).mp hode'
    exact ⟨c₂, c₁, fun θ ↦ by have hθ := hc θ; simp at hθ; linarith⟩
  · set b : ℝ := Real.sqrt (-κ)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (neg_pos.mpr hneg)
    have hode' : ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ -(b + -b))
        (fun _ ↦ b * -b) 0 R := by
      have hκ : b * -b = κ := by rw [mul_neg, ← sq, Real.sq_sqrt (neg_pos.mpr hneg).le]; ring
      simpa [κ, hκ] using hode
    obtain ⟨c₁, c₂, hc⟩ :=
      (ODE.isSecondOrderLinearSol_const_distinctRoots_iff (by linarith : b ≠ -b) R).mp hode'
    refine ⟨c₁ + c₂, c₁ - c₂, fun θ ↦ ?_⟩
    rw [hc θ, (Real.cosh_add_sinh (b * θ)).symm, neg_mul, (Real.cosh_sub_sinh (b * θ)).symm]; ring

/-- Exact algebraic characterization of affine solutions `R(θ) = A * θ + B` to the
inverse-position skew-evolute equation: nonconstant circle involutes (`A ≠ 0`) arise iff
`a = -sin φ₀` with `cos φ₀ * A + 2 * sin φ₀ * B + sin φ₀ * A * α = 0`. -/
theorem isInversePosSkewSol_linear_iff (A B φ₀ a α : ℝ) :
    IsInversePosSkewSol (fun θ ↦ A * θ + B) φ₀ a α ↔
      (A = 0 ∧ (Real.sin φ₀ - a) * B = 0) ∨
        (A ≠ 0 ∧ a = -Real.sin φ₀ ∧
          Real.cos φ₀ * A + 2 * Real.sin φ₀ * B + Real.sin φ₀ * A * α = 0) := by
  have hderiv : ∀ θ, HasDerivAt (fun t ↦ A * t + B) A θ := fun θ ↦ by
    simpa using ((hasDerivAt_id θ).const_mul A).add_const B
  constructor
  · rintro ⟨_, heq⟩
    have hpt : ∀ θ, (Real.sin φ₀ + a) * A * θ +
        (Real.cos φ₀ * A + Real.sin φ₀ * B - a * A * α - a * B) = 0 := fun θ ↦ by
      have hθ := heq θ; rw [(hderiv θ).deriv] at hθ; linarith
    have hslope : (Real.sin φ₀ + a) * A = 0 := by linarith [hpt 0, hpt 1]
    have hconst : Real.cos φ₀ * A + Real.sin φ₀ * B - a * A * α - a * B = 0 := by
      linarith [hpt 0, hpt 1]
    by_cases hA : A = 0
    · left; subst hA; exact ⟨rfl, by linarith⟩
    · right
      have ha : a = -Real.sin φ₀ := by
        rcases mul_eq_zero.mp hslope with hsum | hA0
        · linarith
        · exact absurd hA0 hA
      exact ⟨hA, ha, by rw [ha] at hconst; linarith⟩
  · rintro (⟨rfl, hB⟩ | ⟨_, rfl, hbal⟩) <;>
      refine isInversePosSkewSol_of_hasDerivAt hderiv fun θ ↦ by linarith

/-- Explicit circle-involute solution in the `κ = 0` inverse-position regime (`a = -sin φ₀`). -/
theorem isInversePosSkewSol_circleInvolute {A B φ₀ : ℝ}
    (hsin : Real.sin φ₀ ≠ 0) (hA : A ≠ 0) :
    IsInversePosSkewSol (fun θ ↦ A * θ + B) φ₀ (-Real.sin φ₀)
      (-(Real.cos φ₀ * A + 2 * Real.sin φ₀ * B) / (Real.sin φ₀ * A)) := by
  rw [isInversePosSkewSol_linear_iff]; right
  have hden : Real.sin φ₀ * A ≠ 0 := mul_ne_zero hsin hA
  exact ⟨hA, rfl, by field_simp [hden]; ring⟩

/-- **Circle involutes have circular evolutes** (Section 3 remark, l. 291): if a plane curve `r`
has affine inclination equation `R(θ) = A * θ + B`, then its angle-shifted normal evolute
`c₁(θ₁) = evoluteCurve r R (θ₁ - π / 2)` is parametrized by inclination with constant signed
radius of curvature `A`, has constant evolute `v₀ = evoluteCurve c₁ (fun _ ↦ A) 0`, and equals
the translated circle `v₀ + circleCurve A θ₁`. -/
theorem evolute_of_circleInvolute_isCircle {r : ℝ → ℝ²} {A B : ℝ}
    (hr : IsInclinationParam r (fun θ ↦ A * θ + B)) :
    let c₁ : ℝ → ℝ² := fun θ₁ ↦ evoluteCurve r (fun θ ↦ A * θ + B) (θ₁ - π / 2)
    IsInclinationParam c₁ (fun _ ↦ A) ∧
      (∀ θ₁, evoluteCurve c₁ (fun _ ↦ A) θ₁ = evoluteCurve c₁ (fun _ ↦ A) 0) ∧
      ∀ θ₁, c₁ θ₁ = evoluteCurve c₁ (fun _ ↦ A) 0 + circleCurve A θ₁ := by
  intro c₁
  have hR : ∀ θ, HasDerivAt (fun t ↦ A * t + B) A θ := fun θ ↦ by
    simpa using ((hasDerivAt_id θ).const_mul A).add_const B
  have hc₁_param : IsInclinationParam c₁ (fun _ ↦ A) := evolute_inclination_param hr hR
  have hc₁_evo : ∀ θ₁, evoluteCurve c₁ (fun _ ↦ A) θ₁ = evoluteCurve c₁ (fun _ ↦ A) 0 := by
    have hd : ∀ t, HasDerivAt (evoluteCurve c₁ (fun _ ↦ A)) 0 t := fun t ↦ by
      simpa using hasDerivAt_evoluteCurve hc₁_param (hasDerivAt_const t A)
    exact fun θ₁ ↦
      is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) θ₁ 0
  refine ⟨hc₁_param, hc₁_evo, fun θ₁ ↦ ?_⟩
  have hN : circleCurve A θ₁ = -(A • unitNormal θ₁) := by ext i; fin_cases i <;> simp
  rw [← hc₁_evo θ₁, evoluteCurve_apply, hN, add_neg_cancel_right]

/-- **Trigonometric inverse-position characterization** (Section 3 remark, l. 291): for `ω ≠ 0`,
`R(θ) = C * cos (ω * θ) + D * sin (ω * θ)` satisfies `IsInversePosSkewSol R φ₀ a α` iff
`sin φ₀ * C + cos φ₀ * ω * D = a * (C * cos (ω * α) + D * sin (ω * α))` and
`sin φ₀ * D - cos φ₀ * ω * C = a * (C * sin (ω * α) - D * cos (ω * α))`. -/
theorem isInversePosSkewSol_trig_iff {ω : ℝ} (hω : ω ≠ 0) (C D φ₀ a α : ℝ) :
    IsInversePosSkewSol (fun θ ↦ C * Real.cos (ω * θ) + D * Real.sin (ω * θ)) φ₀ a α ↔
      Real.sin φ₀ * C + Real.cos φ₀ * ω * D =
          a * (C * Real.cos (ω * α) + D * Real.sin (ω * α)) ∧
        Real.sin φ₀ * D - Real.cos φ₀ * ω * C =
          a * (C * Real.sin (ω * α) - D * Real.cos (ω * α)) := by
  have hderiv : ∀ θ, HasDerivAt (fun t ↦ C * Real.cos (ω * t) + D * Real.sin (ω * t))
      (D * ω * Real.cos (ω * θ) - C * ω * Real.sin (ω * θ)) θ := fun θ ↦ by
    convert ((hasDerivAt_comp_const_mul (Real.hasDerivAt_cos (ω * θ))).const_mul C).add
      ((hasDerivAt_comp_const_mul (Real.hasDerivAt_sin (ω * θ))).const_mul D) using 1; ring
  have hpoint : ∀ θ,
      Real.cos φ₀ * (D * ω * Real.cos (ω * θ) - C * ω * Real.sin (ω * θ)) +
        Real.sin φ₀ * (C * Real.cos (ω * θ) + D * Real.sin (ω * θ)) -
        a * (C * Real.cos (ω * (α - θ)) + D * Real.sin (ω * (α - θ))) =
      (Real.sin φ₀ * C + Real.cos φ₀ * ω * D -
          a * (C * Real.cos (ω * α) + D * Real.sin (ω * α))) * Real.cos (ω * θ) +
        (Real.sin φ₀ * D - Real.cos φ₀ * ω * C -
          a * (C * Real.sin (ω * α) - D * Real.cos (ω * α))) * Real.sin (ω * θ) := fun θ ↦ by
    rw [show ω * (α - θ) = ω * α - ω * θ by ring, Real.cos_sub, Real.sin_sub]; ring
  constructor
  · rintro ⟨_, heq⟩
    have hzero : ∀ θ,
        (Real.sin φ₀ * C + Real.cos φ₀ * ω * D -
            a * (C * Real.cos (ω * α) + D * Real.sin (ω * α))) * Real.cos (ω * θ) +
          (Real.sin φ₀ * D - Real.cos φ₀ * ω * C -
            a * (C * Real.sin (ω * α) - D * Real.cos (ω * α))) * Real.sin (ω * θ) = 0 :=
      fun θ ↦ by have hθ := heq θ; rw [(hderiv θ).deriv] at hθ; linarith [hpoint θ]
    obtain ⟨h1, h2⟩ := eq_zero_of_cos_sin_comb hω hzero
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  · rintro ⟨h1, h2⟩
    refine isInversePosSkewSol_of_hasDerivAt hderiv fun θ ↦ ?_
    have hp := hpoint θ
    rw [sub_eq_zero.mpr h1, sub_eq_zero.mpr h2, zero_mul, zero_mul, add_zero] at hp; linarith

/-- **Free integration constants specify `α` (trigonometric regime, l. 291)**: in the trigonometric
regime `ω ^ 2 = a ^ 2 / cos ^ 2 φ₀ - tan ^ 2 φ₀` with `ω > 0`, `a ≠ 0`, and `cos φ₀ ≠ 0`, any
choice of constants `(C, D) : ℝ × ℝ` specifies a shift `α : ℝ` such that
`R(θ) = C * cos (ω * θ) + D * sin (ω * θ)` satisfies `IsInversePosSkewSol R φ₀ a α`. -/
theorem exists_alpha_isInversePosSkewSol_trig {φ₀ a ω : ℝ}
    (hcos : Real.cos φ₀ ≠ 0) (ha : a ≠ 0) (hω : 0 < ω)
    (hω_sq : ω ^ 2 = a ^ 2 / Real.cos φ₀ ^ 2 - Real.tan φ₀ ^ 2) (C D : ℝ) :
    ∃ α : ℝ,
      IsInversePosSkewSol (fun θ ↦ C * Real.cos (ω * θ) + D * Real.sin (ω * θ)) φ₀ a α := by
  by_cases hCD : C ^ 2 + D ^ 2 = 0
  · have hC : C = 0 := by nlinarith [sq_nonneg C, sq_nonneg D]
    have hD : D = 0 := by nlinarith [sq_nonneg C, sq_nonneg D]
    exact ⟨0, (isInversePosSkewSol_trig_iff hω.ne' C D φ₀ a 0).mpr (by simp [hC, hD])⟩
  · have hpos : 0 < C ^ 2 + D ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hCD)
    have hrel : Real.sin φ₀ ^ 2 + (Real.cos φ₀ * ω) ^ 2 = a ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow] at hω_sq
      have hmul := congrArg (fun t ↦ Real.cos φ₀ ^ 2 * t) hω_sq
      field_simp [pow_ne_zero 2 hcos] at hmul; linarith
    set P : ℝ := Real.sin φ₀ * C + Real.cos φ₀ * ω * D
    set Q : ℝ := Real.sin φ₀ * D - Real.cos φ₀ * ω * C
    have hnorm_eq : P ^ 2 + Q ^ 2 = a ^ 2 * (C ^ 2 + D ^ 2) := by
      dsimp only [P, Q]; linear_combination (C ^ 2 + D ^ 2) * hrel
    set den : ℝ := a * (C ^ 2 + D ^ 2)
    have hden : den ≠ 0 := mul_ne_zero ha hpos.ne'
    have hxy : ((C * P - D * Q) / den) ^ 2 + ((D * P + C * Q) / den) ^ 2 = 1 := by
      have hnum : (C * P - D * Q) ^ 2 + (D * P + C * Q) ^ 2 =
          (C ^ 2 + D ^ 2) * (P ^ 2 + Q ^ 2) := by ring
      rw [div_pow, div_pow, ← add_div, hnum, hnorm_eq]; dsimp only [den]; field_simp [hden]
    obtain ⟨ψ, hcosψ, hsinψ⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hxy
    refine ⟨ψ / ω, (isInversePosSkewSol_trig_iff hω.ne' C D φ₀ a (ψ / ω)).mpr ?_⟩
    rw [mul_div_cancel₀ _ hω.ne', hcosψ, hsinψ]; dsimp only [den, P, Q]
    constructor <;> field_simp [hden] <;> ring

/-- **Hyperbolic inverse-position characterization** (Section 3 remark, l. 291): for `b ≠ 0`,
`R(θ) = A * cosh (b * θ) + B * sinh (b * θ)` satisfies `IsInversePosSkewSol R φ₀ a α` iff
`sin φ₀ * A + cos φ₀ * b * B = a * (A * cosh (b * α) + B * sinh (b * α))` and
`sin φ₀ * B + cos φ₀ * b * A = -a * (A * sinh (b * α) + B * cosh (b * α))`. -/
theorem isInversePosSkewSol_hyperbolic_iff {b : ℝ} (hb : b ≠ 0) (A B φ₀ a α : ℝ) :
    IsInversePosSkewSol (fun θ ↦ A * Real.cosh (b * θ) + B * Real.sinh (b * θ)) φ₀ a α ↔
      Real.sin φ₀ * A + Real.cos φ₀ * b * B =
          a * (A * Real.cosh (b * α) + B * Real.sinh (b * α)) ∧
        Real.sin φ₀ * B + Real.cos φ₀ * b * A =
          -a * (A * Real.sinh (b * α) + B * Real.cosh (b * α)) := by
  have hderiv : ∀ θ, HasDerivAt (fun t ↦ A * Real.cosh (b * t) + B * Real.sinh (b * t))
      (B * b * Real.cosh (b * θ) + A * b * Real.sinh (b * θ)) θ := fun θ ↦ by
    convert ((hasDerivAt_comp_const_mul (Real.hasDerivAt_cosh (b * θ))).const_mul A).add
      ((hasDerivAt_comp_const_mul (Real.hasDerivAt_sinh (b * θ))).const_mul B) using 1; ring
  have hpoint : ∀ θ,
      Real.cos φ₀ * (B * b * Real.cosh (b * θ) + A * b * Real.sinh (b * θ)) +
        Real.sin φ₀ * (A * Real.cosh (b * θ) + B * Real.sinh (b * θ)) -
        a * (A * Real.cosh (b * (α - θ)) + B * Real.sinh (b * (α - θ))) =
      (Real.sin φ₀ * A + Real.cos φ₀ * b * B -
          a * (A * Real.cosh (b * α) + B * Real.sinh (b * α))) * Real.cosh (b * θ) +
        (Real.sin φ₀ * B + Real.cos φ₀ * b * A +
          a * (A * Real.sinh (b * α) + B * Real.cosh (b * α))) * Real.sinh (b * θ) := fun θ ↦ by
    rw [show b * (α - θ) = b * α - b * θ by ring, Real.cosh_sub, Real.sinh_sub]; ring
  constructor
  · rintro ⟨_, heq⟩
    have hzero : ∀ θ,
        (Real.sin φ₀ * A + Real.cos φ₀ * b * B -
            a * (A * Real.cosh (b * α) + B * Real.sinh (b * α))) * Real.cosh (b * θ) +
          (Real.sin φ₀ * B + Real.cos φ₀ * b * A +
            a * (A * Real.sinh (b * α) + B * Real.cosh (b * α))) * Real.sinh (b * θ) = 0 :=
      fun θ ↦ by have hθ := heq θ; rw [(hderiv θ).deriv] at hθ; linarith [hpoint θ]
    obtain ⟨h1, h2⟩ := eq_zero_of_cosh_sinh_comb hb hzero
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine isInversePosSkewSol_of_hasDerivAt hderiv fun θ ↦ ?_
    have hp := hpoint θ
    have h1' : Real.sin φ₀ * A + Real.cos φ₀ * b * B -
        a * (A * Real.cosh (b * α) + B * Real.sinh (b * α)) = 0 := by linarith
    have h2' : Real.sin φ₀ * B + Real.cos φ₀ * b * A +
        a * (A * Real.sinh (b * α) + B * Real.cosh (b * α)) = 0 := by linarith
    rw [h1', h2', zero_mul, zero_mul, add_zero] at hp; linarith

/-- **Free integration constants uniquely specify `α` (hyperbolic regime, l. 291)**: in the
hyperbolic regime `b ^ 2 = tan ^ 2 φ₀ - a ^ 2 / cos ^ 2 φ₀` (`b > 0`, `a ≠ 0`, `cos φ₀ ≠ 0`),
free constants `(A, B)` with `A ^ 2 ≠ B ^ 2` and sign compatibility
`0 < (a / (sin φ₀ + cos φ₀ * b)) * ((A - B) / (A + B))` determine a unique `α : ℝ` such that
`R(θ) = A * cosh (b * θ) + B * sinh (b * θ)` satisfies `IsInversePosSkewSol R φ₀ a α`. -/
theorem existsUnique_alpha_isInversePosSkewSol_hyperbolic {φ₀ a b : ℝ}
    (hcos : Real.cos φ₀ ≠ 0) (ha : a ≠ 0) (hb : 0 < b)
    (hb_sq : b ^ 2 = Real.tan φ₀ ^ 2 - a ^ 2 / Real.cos φ₀ ^ 2) {A B : ℝ}
    (hAB : A ^ 2 ≠ B ^ 2)
    (hsign : 0 < (a / (Real.sin φ₀ + Real.cos φ₀ * b)) * ((A - B) / (A + B))) :
    ∃! α : ℝ,
      IsInversePosSkewSol (fun θ ↦ A * Real.cosh (b * θ) + B * Real.sinh (b * θ)) φ₀ a α := by
  have hrel : (Real.sin φ₀ + Real.cos φ₀ * b) * (Real.sin φ₀ - Real.cos φ₀ * b) = a ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow] at hb_sq
    have hmul := congrArg (fun t ↦ Real.cos φ₀ ^ 2 * t) hb_sq
    field_simp [pow_ne_zero 2 hcos] at hmul; linarith
  have hApB : A + B ≠ 0 := fun h ↦ hAB (by linear_combination (A - B) * h)
  have hAmB : A - B ≠ 0 := fun h ↦ hAB (by linear_combination (A + B) * h)
  have hsplus : Real.sin φ₀ + Real.cos φ₀ * b ≠ 0 := fun h ↦
    ha (sq_eq_zero_iff.mp (by rw [← hrel, h, zero_mul]))
  set r : ℝ := (a / (Real.sin φ₀ + Real.cos φ₀ * b)) * ((A - B) / (A + B))
  have hiff_exp : ∀ α : ℝ,
      IsInversePosSkewSol (fun θ ↦ A * Real.cosh (b * θ) + B * Real.sinh (b * θ)) φ₀ a α ↔
        Real.exp (b * α) = r := fun α ↦ by
    rw [isInversePosSkewSol_hyperbolic_iff hb.ne']
    have hexp_pos : Real.cosh (b * α) + Real.sinh (b * α) = Real.exp (b * α) :=
      Real.cosh_add_sinh (b * α)
    have hexp_neg : Real.cosh (b * α) - Real.sinh (b * α) = Real.exp (-b * α) := by
      rw [neg_mul]; exact Real.cosh_sub_sinh (b * α)
    have hprod_exp : Real.exp (b * α) * Real.exp (-b * α) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    constructor
    · rintro ⟨h1, h2⟩
      have hsum : (Real.sin φ₀ + Real.cos φ₀ * b) * (A + B) =
          a * (A - B) * Real.exp (-b * α) := by rw [← hexp_neg]; linear_combination h1 + h2
      have hmul : (Real.sin φ₀ + Real.cos φ₀ * b) * (A + B) * Real.exp (b * α) =
          a * (A - B) := by linear_combination Real.exp (b * α) * hsum + a * (A - B) * hprod_exp
      dsimp only [r]; rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hsplus hApB)]
      linear_combination hmul
    · intro hexp
      have hneg_exp : Real.exp (-b * α) = r⁻¹ := by rw [neg_mul, Real.exp_neg, hexp]
      have hsum : (Real.sin φ₀ + Real.cos φ₀ * b) * (A + B) =
          a * (A - B) * (Real.cosh (b * α) - Real.sinh (b * α)) := by
        rw [hexp_neg, hneg_exp]; dsimp only [r]; field_simp [hsplus, hApB, ha, hAmB]
      have hdiff : (Real.sin φ₀ - Real.cos φ₀ * b) * (A - B) =
          a * (A + B) * (Real.cosh (b * α) + Real.sinh (b * α)) := by
        rw [hexp_pos, hexp]; dsimp only [r]
        have hsm : Real.sin φ₀ - Real.cos φ₀ * b = a ^ 2 / (Real.sin φ₀ + Real.cos φ₀ * b) := by
          field_simp [hsplus]; linarith [hrel]
        rw [hsm]; field_simp [hsplus, hApB]
      exact ⟨by linear_combination (hsum + hdiff) / 2, by linear_combination (hsum - hdiff) / 2⟩
  refine ⟨Real.log r / b, (hiff_exp _).mpr ?_, fun α hα ↦ ?_⟩
  · rw [mul_div_cancel₀ _ hb.ne', Real.exp_log hsign]
  · have hba : b * α = Real.log r := by rw [← Real.log_exp (b * α), (hiff_exp α).mp hα]
    rw [← hba, mul_div_cancel_left₀ _ hb.ne']

end PointByPointAndInversePos

/-! ### Section 3: Concrete Witnesses -/

section ConcreteWitnesses

/-- Concrete point-by-point logarithmic spiral (`φ₀ = π / 4`, `a = 1`, `A = 1`). -/
theorem isPointByPointSkewSol_logSpiral_pi_div_four :
    IsPointByPointSkewSol (fun θ ↦ Real.exp ((Real.sqrt 2 - 1) * θ)) (π / 4) 1 := by
  rw [isPointByPointSkewSol_iff (by simp [Real.cos_pi_div_four])]
  refine ⟨1, fun θ ↦ ?_⟩
  rw [one_mul, Real.sin_pi_div_four, Real.cos_pi_div_four]
  congr 2; field_simp; linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- Geometric caustic similarity of the `φ₀ = π / 4, a = 1` logarithmic spiral. -/
theorem isCausticSimilarOn_logSpiral_pi_div_four :
    IsCausticSimilarOn Set.univ
      (reconstructCurve (fun θ ↦ Real.exp ((Real.sqrt 2 - 1) * θ)) 0 0)
      (fun θ ↦ Real.exp ((Real.sqrt 2 - 1) * θ)) (fun _ ↦ π / 4) (fun _ ↦ 0) 1 (π / 4) 1 := by
  simpa [show π / 2 - π / 4 = π / 4 by ring] using
    isCausticSimilarOn_reconstructCurve_of_isPointByPointSkewSol
      (θ₀ := 0) (r₀ := 0) isPointByPointSkewSol_logSpiral_pi_div_four

/-- Concrete single-point caustic witness (`φ₀ = π / 4`, `a = 0`, `R(θ) = exp (-θ)`). -/
theorem isPointByPointSkewSol_zero_pi_div_four :
    IsPointByPointSkewSol (fun θ ↦ Real.exp (-θ)) (π / 4) 0 ∧
      ∀ θ : ℝ, skewEvolute logSpiralCurve (fun t ↦ Real.exp (-t)) (π / 4) θ =
        skewEvolute logSpiralCurve (fun t ↦ Real.exp (-t)) (π / 4) 0 := by
  have hsol : IsPointByPointSkewSol (fun θ ↦ Real.exp (-θ)) (π / 4) 0 :=
    (isPointByPointSkewSol_zero_iff (by simp [Real.cos_pi_div_four])).mpr
      ⟨1, fun θ ↦ by simp [Real.tan_pi_div_four]⟩
  exact ⟨hsol, skewEvolute_const_of_isPointByPointSkewSol_zero isInclinationParam_logSpiralCurve
    hsol⟩

/-- Concrete inverse-position cycloidal cosine solution (`φ₀ = π / 4`, `a = 1`, `α = -π / 4`). -/
theorem isInversePosSkewSol_cos_pi_div_four :
    IsInversePosSkewSol Real.cos (π / 4) 1 (-(π / 4)) :=
  isInversePosSkewSol_of_hasDerivAt Real.hasDerivAt_cos fun θ ↦ by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, one_mul,
      show -(π / 4) - θ = -(θ + π / 4) by ring, Real.cos_neg, Real.cos_add,
      Real.cos_pi_div_four, Real.sin_pi_div_four]; ring

/-- Geometric caustic similarity of the `φ₀ = π / 4, a = 1` inverse-position cycloidal cosine. -/
theorem isCausticSimilarOn_cos_pi_div_four :
    IsCausticSimilarOn Set.univ (reconstructCurve Real.cos 0 0) Real.cos
      (fun _ ↦ π / 4) (fun _ ↦ 0) 1 0 (-1) := by
  simpa [show -(π / 4) + π / 2 - π / 4 = 0 by ring] using
    isCausticSimilarOn_reconstructCurve_of_isInversePosSkewSol
      (θ₀ := 0) (r₀ := 0) isInversePosSkewSol_cos_pi_div_four

/-- Concrete circle-involute solution (`φ₀ = π / 4`, `a = -sin (π / 4)`, `R(θ) = θ`, `α = -1`). -/
theorem isInversePosSkewSol_circleInvolute_pi_div_four :
    IsInversePosSkewSol (fun θ ↦ θ) (π / 4) (-Real.sin (π / 4)) (-1) := by
  simpa [Real.cos_pi_div_four, Real.sin_pi_div_four] using
    isInversePosSkewSol_circleInvolute (A := 1) (B := 0) (φ₀ := π / 4)
      (by simp [Real.sin_pi_div_four]) one_ne_zero

/-- Concrete hyperbolic inverse-position solution (`φ₀ = π / 3`, `a = 1 / 2`). -/
theorem isInversePosSkewSol_cosh_pi_div_three :
    IsInversePosSkewSol (fun θ ↦ Real.cosh (Real.sqrt 2 * θ)) (π / 3) (1 / 2)
      (-(Real.log (Real.sqrt 3 + Real.sqrt 2)) / Real.sqrt 2) := by
  set δ : ℝ := Real.log (Real.sqrt 3 + Real.sqrt 2)
  have hprod : (Real.sqrt 3 + Real.sqrt 2) * (Real.sqrt 3 - Real.sqrt 2) = 1 := by
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3) -
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hexp_pos : Real.exp δ = Real.sqrt 3 + Real.sqrt 2 := Real.exp_log (by positivity)
  have hexp_neg : Real.exp (-δ) = Real.sqrt 3 - Real.sqrt 2 := by
    rw [Real.exp_neg, hexp_pos]; exact inv_eq_of_mul_eq_one_right hprod
  have hcosh_δ : Real.cosh δ = Real.sqrt 3 := by rw [Real.cosh_eq, hexp_pos, hexp_neg]; ring
  have hsinh_δ : Real.sinh δ = Real.sqrt 2 := by rw [Real.sinh_eq, hexp_pos, hexp_neg]; ring
  refine isInversePosSkewSol_of_hasDerivAt
    (fun θ ↦ hasDerivAt_comp_const_mul (Real.hasDerivAt_cosh (Real.sqrt 2 * θ))) fun θ ↦ ?_
  have harg : Real.sqrt 2 * (-δ / Real.sqrt 2 - θ) = -(Real.sqrt 2 * θ + δ) := by
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]; ring
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three, harg, Real.cosh_neg, Real.cosh_add,
    hcosh_δ, hsinh_δ]; ring

/-- Geometric caustic similarity of the `φ₀ = π / 3, a = 1 / 2` hyperbolic solution. -/
theorem isCausticSimilarOn_cosh_pi_div_three :
    IsCausticSimilarOn Set.univ
      (reconstructCurve (fun θ ↦ Real.cosh (Real.sqrt 2 * θ)) 0 0)
      (fun θ ↦ Real.cosh (Real.sqrt 2 * θ)) (fun _ ↦ π / 3) (fun _ ↦ 0) (1 / 2)
      (-(Real.log (Real.sqrt 3 + Real.sqrt 2)) / Real.sqrt 2 + π / 6) (-1) := by
  simpa [show -(Real.log (Real.sqrt 3 + Real.sqrt 2)) / Real.sqrt 2 + π / 2 - π / 3 =
    -(Real.log (Real.sqrt 3 + Real.sqrt 2)) / Real.sqrt 2 + π / 6 by ring] using
    isCausticSimilarOn_reconstructCurve_of_isInversePosSkewSol
      (θ₀ := 0) (r₀ := 0) isInversePosSkewSol_cosh_pi_div_three

end ConcreteWitnesses

end Papers.arxiv_2206_09510
