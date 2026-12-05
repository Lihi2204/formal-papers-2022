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

public import Papers.arxiv_2206_09510.CausticSimilarity
public import Papers.arxiv_2206_09510.Mirrors
public import Papers.arxiv_2206_09510.PantographSeries

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Mirror Pantograph Equation, Cycloidal Mirror, and Collinearity of Caustic Cusps

Formalization of the second half of Section 4 (, ll. 385–432) of Sergiy Koshkin
and Ivan Rocha, *Caustics of light rays and Euler's angle of inclination* (`arXiv:2206.09510v1`),
on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms.

## Main declarations

- **Mirror pantograph equation and reflection similarity (`\eqref{RefSimi}`, `\eqref{RefPant}`,
  `Definition \ref{MirPant}`)**:
  `Papers.arxiv_2206_09510.IsMirrorPantographSolOn`,
  `Papers.arxiv_2206_09510.isMirrorPantographSolOn_def`,
  `Papers.arxiv_2206_09510.isMirrorPantographSolOn_iff`,
  `Papers.arxiv_2206_09510.IsMirrorPantographSol`,
  `Papers.arxiv_2206_09510.isMirrorPantographSol_def`,
  `Papers.arxiv_2206_09510.isMirrorPantographSol_iff`,
  `Papers.arxiv_2206_09510.IsMirrorPantographSol.on`,
  `Papers.arxiv_2206_09510.IsMirrorPantographSolOn.mono`,
  `Papers.arxiv_2206_09510.isMirrorPantographSolOn_univ_iff`,
  `Papers.arxiv_2206_09510.reflection_simEq_iff`,
  `Papers.arxiv_2206_09510.mirrorPantograph_simEq_iff`,
  `Papers.arxiv_2206_09510.isMirrorPantographSolOn_iff_simEq`,
  `Papers.arxiv_2206_09510.isCausticSimilarOn_reflectionCaustic_iff`,
  `Papers.arxiv_2206_09510.isCausticSimilarOn_reflectionCaustic_iff_on`.
- **Auxiliary substitution (`\eqref{RefPantQ}`), parabolic mirror (`a = 0`), and local series
  mirrors**:
  `Papers.arxiv_2206_09510.isMirrorPantographSolOn_sin_mul_iff`,
  `Papers.arxiv_2206_09510.isMirrorPantographSolOn_sin_mul_iff_on`,
  `Papers.arxiv_2206_09510.isMirrorPantographSolOn_parabolaRadius`,
  `Papers.arxiv_2206_09510.isMirrorPantographSolOn_zero_iff_parabolaRadius`,
  `Papers.arxiv_2206_09510.isMirrorPantographSolOn_zero_eq_parabolaRadius`,
  `Papers.arxiv_2206_09510.isMirrorPantographSolOn_auxPantographSol_mul_sin`.
- **Cycloidal mirror (`a = 1 / 2`, `R(θ) = A * sin θ`)**:
  `Papers.arxiv_2206_09510.cycloid_isMirrorPantographSol`,
  `Papers.arxiv_2206_09510.cycloidMirrorCurve`,
  `Papers.arxiv_2206_09510.cycloidMirrorCurve_def`,
  `Papers.arxiv_2206_09510.cycloidMirrorCurve_apply_zero`,
  `Papers.arxiv_2206_09510.cycloidMirrorCurve_apply_one`,
  `Papers.arxiv_2206_09510.cycloidMirrorCurve_zero`,
  `Papers.arxiv_2206_09510.cycloidMirrorCurve_add_pi`,
  `Papers.arxiv_2206_09510.isInclinationParam_cycloidMirrorCurve`,
  `Papers.arxiv_2206_09510.cycloidMirrorCurve_reflectionCaustic`,
  `Papers.arxiv_2206_09510.isCausticSimilarOn_cycloidMirrorCurve_reflection`,
  `Papers.arxiv_2206_09510.isVerticalCurveOn_cycloidMirrorCurve`,
  `Papers.arxiv_2206_09510.isVerticalCurveOn_reflectionCaustic_cycloidMirrorCurve`,
  `Papers.arxiv_2206_09510.reflectionCausticRadius_cycloidMirrorCurve`,
  `Papers.arxiv_2206_09510.cycloidMirrorCurve_reflectionCaustic_second_arc`,
  `Papers.arxiv_2206_09510.cycloidMirrorCurve_reflectionCaustic_cusps`.
- **Collinearity of caustic cusps (`Corollary \ref{CuspLine}`)**:
  `Papers.arxiv_2206_09510.pantograph_caustic_pos_rel_on_Ici`,
  `Papers.arxiv_2206_09510.pantograph_caustic_pos_rel`,
  `Papers.arxiv_2206_09510.pantograph_caustic_cusp_mem_affineSpan_on_Ici`,
  `Papers.arxiv_2206_09510.pantograph_caustic_cusp_mem_affineSpan`,
  `Papers.arxiv_2206_09510.pantograph_caustic_cusps_collinear_on_Ici`,
  `Papers.arxiv_2206_09510.pantograph_caustic_cusps_collinear`,
  `Papers.arxiv_2206_09510.cycloidMirrorCurve_reflectionCaustic_cusps_collinear`.

## Source correspondence

- `main.tex` (, ll. 385–432):
  - Reflection similarity equation (`\eqref{RefSimi}`, ll. 385–388): `reflection_simEq_iff`,
    `isCausticSimilarOn_reflectionCaustic_iff`, `isCausticSimilarOn_reflectionCaustic_iff_on`.
  - Parabolic mirror as the `a = 0` mirror pantograph solution (ll. 389–394):
    `isMirrorPantographSolOn_parabolaRadius`, `isMirrorPantographSolOn_zero_iff_parabolaRadius`,
    `isMirrorPantographSolOn_zero_eq_parabolaRadius`.
  - Mirror pantograph equation (`\eqref{RefPant}`, `Definition \ref{MirPant}`, ll. 396–402):
    `IsMirrorPantographSolOn`, `IsMirrorPantographSol`, `mirrorPantograph_simEq_iff`,
    `isMirrorPantographSolOn_iff_simEq`.
  - Auxiliary substitution `R = Q * sin θ` (`\eqref{RefPantQ}`, ll. 413–416) and local series
    mirrors: `isMirrorPantographSolOn_sin_mul_iff`, `isMirrorPantographSolOn_sin_mul_iff_on`,
    `isMirrorPantographSolOn_auxPantographSol_mul_sin`.
  - Cycloidal mirror (`a = 1 / 2`, ll. 417–424): `cycloid_isMirrorPantographSol`,
    `cycloidMirrorCurve`, `isInclinationParam_cycloidMirrorCurve`,
    `cycloidMirrorCurve_reflectionCaustic`, `isCausticSimilarOn_cycloidMirrorCurve_reflection`,
    `isVerticalCurveOn_cycloidMirrorCurve`, `cycloidMirrorCurve_reflectionCaustic_second_arc`,
    `cycloidMirrorCurve_reflectionCaustic_cusps`.
  - Collinearity of caustic cusps (`Corollary \ref{CuspLine}`, ll. 425–432):
    `pantograph_caustic_pos_rel_on_Ici`, `pantograph_caustic_pos_rel`,
    `pantograph_caustic_cusp_mem_affineSpan_on_Ici`, `pantograph_caustic_cusp_mem_affineSpan`,
    `pantograph_caustic_cusps_collinear_on_Ici`, `pantograph_caustic_cusps_collinear`,
    `cycloidMirrorCurve_reflectionCaustic_cusps_collinear`.

## Formalization Notes

None.
-/

public section

open Filter Topology EuclideanGeometry
open scoped Real InnerProductSpace

namespace Papers.arxiv_2206_09510

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Mirror Pantograph Equation and Reflection Similarity -/

section MirrorPantograph

/-- Predicate stating that `R : ℝ → ℝ` satisfies the mirror pantograph equation
`sin θ * deriv R θ = 4 * a * R (2 * θ) - 3 * cos θ * R θ` on `S : Set ℝ`. -/
def IsMirrorPantographSolOn (S : Set ℝ) (a : ℝ) (R : ℝ → ℝ) : Prop :=
  ∀ θ ∈ S, Real.sin θ * deriv R θ = 4 * a * R (2 * θ) - 3 * Real.cos θ * R θ

/-- Definitional unfolding of `Papers.arxiv_2206_09510.IsMirrorPantographSolOn`. -/
theorem isMirrorPantographSolOn_def (S : Set ℝ) (a : ℝ) (R : ℝ → ℝ) :
    IsMirrorPantographSolOn S a R =
      (∀ θ ∈ S, Real.sin θ * deriv R θ = 4 * a * R (2 * θ) - 3 * Real.cos θ * R θ) := by
  rfl

/-- Equivalence unfolding of `Papers.arxiv_2206_09510.IsMirrorPantographSolOn`. -/
@[simp, grind =]
theorem isMirrorPantographSolOn_iff {S : Set ℝ} {a : ℝ} {R : ℝ → ℝ} :
    IsMirrorPantographSolOn S a R ↔
      ∀ θ ∈ S, Real.sin θ * deriv R θ = 4 * a * R (2 * θ) - 3 * Real.cos θ * R θ := by
  rfl

/-- Predicate stating that `R : ℝ → ℝ` satisfies the mirror pantograph equation globally on `ℝ`. -/
def IsMirrorPantographSol (a : ℝ) (R : ℝ → ℝ) : Prop :=
  ∀ θ, Real.sin θ * deriv R θ = 4 * a * R (2 * θ) - 3 * Real.cos θ * R θ

/-- Definitional unfolding of `Papers.arxiv_2206_09510.IsMirrorPantographSol`. -/
theorem isMirrorPantographSol_def (a : ℝ) (R : ℝ → ℝ) :
    IsMirrorPantographSol a R =
      (∀ θ, Real.sin θ * deriv R θ = 4 * a * R (2 * θ) - 3 * Real.cos θ * R θ) := by
  rfl

/-- Equivalence unfolding of `Papers.arxiv_2206_09510.IsMirrorPantographSol`. -/
@[simp, grind =]
theorem isMirrorPantographSol_iff {a : ℝ} {R : ℝ → ℝ} :
    IsMirrorPantographSol a R ↔
      ∀ θ, Real.sin θ * deriv R θ = 4 * a * R (2 * θ) - 3 * Real.cos θ * R θ := by
  rfl

/-- Restricting a global mirror pantograph solution to any set `S : Set ℝ`. -/
theorem IsMirrorPantographSol.on {a : ℝ} {R : ℝ → ℝ} (h : IsMirrorPantographSol a R)
    (S : Set ℝ) : IsMirrorPantographSolOn S a R :=
  fun θ _ ↦ isMirrorPantographSol_iff.mp h θ

/-- Monotonicity of `IsMirrorPantographSolOn` under set inclusion. -/
theorem IsMirrorPantographSolOn.mono {S T : Set ℝ} {a : ℝ} {R : ℝ → ℝ}
    (h : IsMirrorPantographSolOn T a R) (hST : S ⊆ T) : IsMirrorPantographSolOn S a R :=
  fun θ hθ ↦ isMirrorPantographSolOn_iff.mp h θ (hST hθ)

/-- Equivalence between global `IsMirrorPantographSol` and `IsMirrorPantographSolOn Set.univ`. -/
theorem isMirrorPantographSolOn_univ_iff {a : ℝ} {R : ℝ → ℝ} :
    IsMirrorPantographSolOn Set.univ a R ↔ IsMirrorPantographSol a R := by
  simp

/-- General similarity equation for caustics by reflection (`SimEq` specialized to
`reflectionTilt`): `sin θ * R' θ + 3 * cos θ * R θ = 4 * a * R (sgn * (2 * θ - β))`. -/
theorem reflection_simEq_iff (R R' : ℝ → ℝ) (a β : ℝ) (sgn : ℤ) (θ : ℝ) :
    SimEq R R' reflectionTilt (fun _ ↦ -1) (fun _ ↦ 0) a β sgn θ ↔
      Real.sin θ * R' θ + 3 * Real.cos θ * R θ = 4 * a * R ((sgn : ℝ) * (2 * θ - β)) := by
  rw [simEq_iff, causticRadius_reflectionTilt, reflectionCausticAngle_eq,
    reflectionCausticRadius_apply]
  constructor <;> intro h <;> linarith

/-- Pointwise equivalence between `SimEq` for `reflectionTilt` (`β = 0`, `sgn = 1`) and the
mirror pantograph equation on `{θ}`. -/
theorem mirrorPantograph_simEq_iff (a : ℝ) (R : ℝ → ℝ) (θ : ℝ) :
    SimEq R (deriv R) reflectionTilt (fun _ ↦ -1) (fun _ ↦ 0) a 0 1 θ ↔
      IsMirrorPantographSolOn {θ} a R := by
  rw [reflection_simEq_iff, Int.cast_one, one_mul, sub_zero, isMirrorPantographSolOn_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor <;> intro h <;> linarith

/-- Setwise equivalence between `IsMirrorPantographSolOn S a R` and `SimEq` for `reflectionTilt`
with `β = 0, sgn = 1`. -/
theorem isMirrorPantographSolOn_iff_simEq (S : Set ℝ) (a : ℝ) (R : ℝ → ℝ) :
    IsMirrorPantographSolOn S a R ↔
      ∀ θ ∈ S, SimEq R (deriv R) reflectionTilt (fun _ ↦ -1) (fun _ ↦ 0) a 0 1 θ := by
  refine ⟨fun h θ hθ ↦
      (mirrorPantograph_simEq_iff a R θ).mpr (h.mono (Set.singleton_subset_iff.mpr hθ)),
    fun h θ hθ ↦ ?_⟩
  exact isMirrorPantographSolOn_iff.mp ((mirrorPantograph_simEq_iff a R θ).mp (h θ hθ)) θ
    (Set.mem_singleton θ)

/-- Characterization of caustic similarity on an open preconnected set `S ⊆ S₀` of an open
inclination domain `S₀` closed under `θ ↦ 2 * θ` for points of `S`: `r` is similar to its caustic
by reflection with factor `a` iff `R` satisfies `IsMirrorPantographSolOn S a R`. -/
theorem isCausticSimilarOn_reflectionCaustic_iff_on {S S₀ : Set ℝ} {a : ℝ} {r : ℝ → ℝ²}
    {R : ℝ → ℝ} (hS : IsOpen S) (hSc : IsPreconnected S) (hS₀ : IsOpen S₀) (hsub : S ⊆ S₀)
    (hmaps : ∀ θ ∈ S, 2 * θ ∈ S₀) (hr : IsInclinationParamOn S₀ r R)
    (hR : DifferentiableOn ℝ R S) :
    IsCausticSimilarOn S r R reflectionTilt (fun _ ↦ -1) a 0 1 ↔
      IsMirrorPantographSolOn S a R := by
  have hR_deriv : ∀ θ ∈ S, HasDerivWithinAt R (deriv R θ) S θ :=
    fun θ hθ ↦ (hR.differentiableAt (hS.mem_nhds hθ)).hasDerivAt.hasDerivWithinAt
  have hmaps' : ∀ θ ∈ S, ((1 : ℤ) : ℝ) * (causticAngle reflectionTilt θ - 0) ∈ S₀ := by
    intro θ hθ
    simpa [reflectionCausticAngle_eq] using hmaps θ hθ
  rw [← simEq_iff_isCausticSimilarOn_on hS hSc hS₀ hsub hmaps' (Or.inl rfl) hr hR_deriv
    (fun θ _ ↦ hasDerivWithinAt_reflectionTilt S θ)
    (fun θ _ ↦ hasDerivWithinAt_const θ S (-1)) (fun _ _ ↦ by norm_num),
    isMirrorPantographSolOn_iff_simEq]

/-- Characterization of caustic similarity on an open interval `Set.Ioo α β` for a reflection
caustic (`β = 0, sgn = 1`): `r` is similar to its caustic by reflection with factor `a` iff `R`
satisfies `IsMirrorPantographSolOn (Set.Ioo α β) a R`. -/
theorem isCausticSimilarOn_reflectionCaustic_iff {α β a : ℝ} {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParam r R) (hR : DifferentiableOn ℝ R (Set.Ioo α β)) :
    IsCausticSimilarOn (Set.Ioo α β) r R reflectionTilt (fun _ ↦ -1) a 0 1 ↔
      IsMirrorPantographSolOn (Set.Ioo α β) a R :=
  isCausticSimilarOn_reflectionCaustic_iff_on isOpen_Ioo isPreconnected_Ioo isOpen_univ
    (Set.subset_univ _) (fun _ _ ↦ Set.mem_univ _) (hr.on Set.univ) hR

end MirrorPantograph

/-! ### Section 2: Auxiliary Substitution, Parabolic Mirror, and Local Series Solutions -/

section AuxiliaryAndLocalSolutions

/-- Substitution `R(t) = Q(t) * sin t`: for `Q` differentiable at `θ` with `sin θ ≠ 0` and
`cos θ ≠ 0`, `R` solves the mirror pantograph equation at `θ` iff `Q` solves the auxiliary
pantograph equation `IsAuxPantographSolOn {θ} a Q`. -/
theorem isMirrorPantographSolOn_sin_mul_iff {a θ : ℝ} {Q : ℝ → ℝ}
    (hQ : DifferentiableAt ℝ Q θ) (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0) :
    IsMirrorPantographSolOn {θ} a (fun t ↦ Q t * Real.sin t) ↔
      IsAuxPantographSolOn {θ} a Q := by
  have hd : HasDerivAt (fun t ↦ Q t * Real.sin t)
      (deriv Q θ * Real.sin θ + Q θ * Real.cos θ) θ :=
    hQ.hasDerivAt.mul (Real.hasDerivAt_sin θ)
  rw [isMirrorPantographSolOn_iff, isAuxPantographSolOn_iff]
  simp only [Set.mem_singleton_iff, forall_eq, hd.deriv, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
  have hprod : Real.sin θ * Real.cos θ ≠ 0 := mul_ne_zero hsin hcos
  constructor <;> intro h
  · apply mul_left_cancel₀ hprod
    calc Real.sin θ * Real.cos θ * (Real.sin θ / Real.cos θ * deriv Q θ)
        = Real.sin θ * (deriv Q θ * Real.sin θ + Q θ * Real.cos θ) -
            Real.sin θ * Real.cos θ * Q θ := by field_simp [hcos]; ring
      _ = 4 * a * (Q (2 * θ) * (2 * Real.sin θ * Real.cos θ)) -
            3 * Real.cos θ * (Q θ * Real.sin θ) - Real.sin θ * Real.cos θ * Q θ := by rw [h]
      _ = Real.sin θ * Real.cos θ * (8 * a * Q (2 * θ) - 4 * Q θ) := by ring
  · calc Real.sin θ * (deriv Q θ * Real.sin θ + Q θ * Real.cos θ)
        = Real.sin θ * Real.cos θ * (Real.sin θ / Real.cos θ * deriv Q θ) +
            Real.sin θ * Real.cos θ * Q θ := by field_simp [hcos]
      _ = Real.sin θ * Real.cos θ * (8 * a * Q (2 * θ) - 4 * Q θ) +
            Real.sin θ * Real.cos θ * Q θ := by rw [h]
      _ = 4 * a * (Q (2 * θ) * (2 * Real.sin θ * Real.cos θ)) -
            3 * Real.cos θ * (Q θ * Real.sin θ) := by ring

/-- Setwise version of `isMirrorPantographSolOn_sin_mul_iff`. -/
theorem isMirrorPantographSolOn_sin_mul_iff_on {S : Set ℝ} {a : ℝ} {Q : ℝ → ℝ}
    (hQ : ∀ θ ∈ S, DifferentiableAt ℝ Q θ) (hsin : ∀ θ ∈ S, Real.sin θ ≠ 0)
    (hcos : ∀ θ ∈ S, Real.cos θ ≠ 0) :
    IsMirrorPantographSolOn S a (fun t ↦ Q t * Real.sin t) ↔ IsAuxPantographSolOn S a Q := by
  rw [isMirrorPantographSolOn_iff, isAuxPantographSolOn_iff]
  refine ⟨fun h θ hθ ↦ ?_, fun h θ hθ ↦ ?_⟩
  · have h1 := (isMirrorPantographSolOn_sin_mul_iff (hQ θ hθ) (hsin θ hθ) (hcos θ hθ)).mp
      (isMirrorPantographSolOn_iff.mpr fun t ht ↦ by
        rw [Set.mem_singleton_iff.mp ht]; exact h θ hθ)
    exact isAuxPantographSolOn_iff.mp h1 θ (Set.mem_singleton θ)
  · have h1 := (isMirrorPantographSolOn_sin_mul_iff (hQ θ hθ) (hsin θ hθ) (hcos θ hθ)).mpr
      (isAuxPantographSolOn_iff.mpr fun t ht ↦ by
        rw [Set.mem_singleton_iff.mp ht]; exact h θ hθ)
    exact isMirrorPantographSolOn_iff.mp h1 θ (Set.mem_singleton θ)

/-- The parabolic mirror radius `parabolaRadius A` satisfies the mirror pantograph equation at
`a = 0` on `Set.Ioo 0 π`. -/
theorem isMirrorPantographSolOn_parabolaRadius (A : ℝ) :
    IsMirrorPantographSolOn (Set.Ioo 0 π) 0 (parabolaRadius A) := by
  rw [isMirrorPantographSolOn_iff]
  intro θ hθ
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  have hpow : HasDerivAt (fun t ↦ Real.sin t ^ 3) (3 * Real.sin θ ^ 2 * Real.cos θ) θ := by
    convert (Real.hasDerivAt_sin θ).pow 3 using 1
  have hd : HasDerivAt (parabolaRadius A) (-3 * A * Real.cos θ / Real.sin θ ^ 4) θ := by
    have hfun : parabolaRadius A = fun t ↦ A / Real.sin t ^ 3 := parabolaRadius_def A
    rw [hfun]
    convert (hasDerivAt_const θ A).div hpow (pow_ne_zero 3 hsin) using 1
    field_simp [hsin]
    ring
  simp only [mul_zero, zero_mul, zero_sub, hd.deriv, parabolaRadius_apply]
  field_simp [hsin]

/-- General solution of the `a = 0` mirror pantograph equation on `Set.Ioo 0 π`: a function `R`
differentiable on `(0, π)` satisfies `IsMirrorPantographSolOn (Set.Ioo 0 π) 0 R` iff
`R θ = parabolaRadius A θ = A / sin θ ^ 3` on `(0, π)` for some constant `A : ℝ`. -/
theorem isMirrorPantographSolOn_zero_iff_parabolaRadius {R : ℝ → ℝ}
    (hR : DifferentiableOn ℝ R (Set.Ioo 0 π)) :
    IsMirrorPantographSolOn (Set.Ioo 0 π) 0 R ↔
      ∃ A : ℝ, ∀ θ ∈ Set.Ioo 0 π, R θ = parabolaRadius A θ := by
  constructor
  · intro hsol
    let g : ℝ → ℝ := fun θ ↦ R θ * Real.sin θ ^ 3
    have hg_diff : DifferentiableOn ℝ g (Set.Ioo 0 π) :=
      hR.mul (Real.differentiable_sin.pow 3).differentiableOn
    have hg_deriv : Set.EqOn (deriv g) 0 (Set.Ioo 0 π) := by
      intro θ hθ
      have hR_at : HasDerivAt R (deriv R θ) θ :=
        (hR.differentiableAt (isOpen_Ioo.mem_nhds hθ)).hasDerivAt
      have hsin_at : HasDerivAt (fun t ↦ Real.sin t ^ 3) (3 * Real.sin θ ^ 2 * Real.cos θ) θ := by
        convert (Real.hasDerivAt_sin θ).pow 3 using 1
      have hg_at : HasDerivAt g
          (deriv R θ * Real.sin θ ^ 3 + R θ * (3 * Real.sin θ ^ 2 * Real.cos θ)) θ :=
        hR_at.mul hsin_at
      have hode := isMirrorPantographSolOn_iff.mp hsol θ hθ
      simp only [mul_zero, zero_mul, zero_sub] at hode
      rw [Pi.zero_apply, hg_at.deriv]
      calc deriv R θ * Real.sin θ ^ 3 + R θ * (3 * Real.sin θ ^ 2 * Real.cos θ)
          = (Real.sin θ * deriv R θ + 3 * Real.cos θ * R θ) * Real.sin θ ^ 2 := by ring
        _ = (-(3 * Real.cos θ * R θ) + 3 * Real.cos θ * R θ) * Real.sin θ ^ 2 := by rw [hode]
        _ = 0 := by ring
    obtain ⟨A, hA⟩ :=
      isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hg_diff hg_deriv
    refine ⟨A, fun θ hθ ↦ ?_⟩
    have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
    rw [parabolaRadius_apply, eq_div_iff (pow_ne_zero 3 hsin)]
    exact hA θ hθ
  · rintro ⟨A, hA⟩
    rw [isMirrorPantographSolOn_iff]
    intro θ hθ
    have hev : R =ᶠ[𝓝 θ] parabolaRadius A :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hθ) hA
    have hpar := isMirrorPantographSolOn_iff.mp (isMirrorPantographSolOn_parabolaRadius A) θ hθ
    simp only [mul_zero, zero_mul, zero_sub] at hpar ⊢
    rw [hev.deriv_eq, hA θ hθ]
    exact hpar

/-- Explicit integration constant for `a = 0` mirror pantograph solutions on `Set.Ioo 0 π`:
any differentiable solution `R` equals `parabolaRadius (R (π / 2))` on `(0, π)`. -/
theorem isMirrorPantographSolOn_zero_eq_parabolaRadius {R : ℝ → ℝ}
    (hR : DifferentiableOn ℝ R (Set.Ioo 0 π))
    (hsol : IsMirrorPantographSolOn (Set.Ioo 0 π) 0 R) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    R θ = parabolaRadius (R (π / 2)) θ := by
  obtain ⟨A, hA⟩ := (isMirrorPantographSolOn_zero_iff_parabolaRadius hR).mp hsol
  have hhalf : π / 2 ∈ Set.Ioo (0 : ℝ) π :=
    ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hconst : R (π / 2) = A := by
    rw [hA (π / 2) hhalf, parabolaRadius_apply, Real.sin_pi_div_two, one_pow, div_one]
  rw [hconst]
  exact hA θ hθ

/-- Local auxiliary pantograph series solutions `auxPantographSol k a₀ a₁` yield solutions
`θ ↦ auxPantographSol k a₀ a₁ θ * sin θ` to the mirror pantograph equation on
`(-π / 4, π / 4) \ {0}` with similarity ratio `pantographRatio k`. -/
theorem isMirrorPantographSolOn_auxPantographSol_mul_sin (k : ℤ) (a₀ a₁ : ℝ) :
    IsMirrorPantographSolOn (Set.Ioo (-(π / 4)) (π / 4) \ {0}) (pantographRatio k)
      (fun θ ↦ auxPantographSol k a₀ a₁ θ * Real.sin θ) := by
  have haux := isAuxPantographSolOn_auxPantographSol k a₀ a₁
  have hdiff : ∀ θ ∈ Set.Ioo (-(π / 4)) (π / 4) \ {0},
      DifferentiableAt ℝ (auxPantographSol k a₀ a₁) θ := fun θ hθ ↦
    (analyticOnNhd_auxPantographSol k a₀ a₁ θ
      ⟨⟨by linarith [hθ.1.1, Real.pi_pos], by linarith [hθ.1.2, Real.pi_pos]⟩,
        hθ.2⟩).differentiableAt
  have hsin : ∀ θ ∈ Set.Ioo (-(π / 4)) (π / 4) \ {0}, Real.sin θ ≠ 0 := fun θ hθ ↦ by
    rcases lt_or_gt_of_ne hθ.2 with hneg | hpos
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [hθ.1.1, Real.pi_pos])).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hθ.1.2, Real.pi_pos])).ne'
  have hcos : ∀ θ ∈ Set.Ioo (-(π / 4)) (π / 4) \ {0}, Real.cos θ ≠ 0 := fun θ hθ ↦
    (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1.1, Real.pi_pos], by linarith [hθ.1.2, Real.pi_pos]⟩).ne'
  exact (isMirrorPantographSolOn_sin_mul_iff_on hdiff hsin hcos).mpr haux

end AuxiliaryAndLocalSolutions

/-! ### Section 3: Cycloidal Mirror (`a = 1 / 2`) -/

section CycloidalMirror

/-- The cycloidal inclination equation `R(θ) = A * sin θ` is a global solution to the mirror
pantograph equation with similarity ratio `a = 1 / 2`. -/
theorem cycloid_isMirrorPantographSol (A : ℝ) :
    IsMirrorPantographSol (1 / 2) (fun θ ↦ A * Real.sin θ) := by
  rw [isMirrorPantographSol_iff]
  intro θ
  have hd : HasDerivAt (fun t ↦ A * Real.sin t) (A * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul A
  rw [hd.deriv, Real.sin_two_mul]
  ring

/-- Vertical cycloidal mirror `(sin² θ / 2, (θ - sin θ cos θ) / 2)` with signed radius of
curvature `R(θ) = sin θ` and horizontal cusps at multiples of `π`. -/
noncomputable def cycloidMirrorCurve (θ : ℝ) : ℝ² :=
  WithLp.toLp 2 ![Real.sin θ ^ 2 / 2, (θ - Real.sin θ * Real.cos θ) / 2]

/-- Definitional unfolding of `Papers.arxiv_2206_09510.cycloidMirrorCurve`. -/
theorem cycloidMirrorCurve_def (θ : ℝ) :
    cycloidMirrorCurve θ =
      WithLp.toLp 2 ![Real.sin θ ^ 2 / 2, (θ - Real.sin θ * Real.cos θ) / 2] := by
  rfl

/-- First coordinate (`x`) of `cycloidMirrorCurve`. -/
@[simp, grind =]
theorem cycloidMirrorCurve_apply_zero (θ : ℝ) :
    cycloidMirrorCurve θ 0 = Real.sin θ ^ 2 / 2 := by
  simp [cycloidMirrorCurve_def]

/-- Second coordinate (`y`) of `cycloidMirrorCurve`. -/
@[simp, grind =]
theorem cycloidMirrorCurve_apply_one (θ : ℝ) :
    cycloidMirrorCurve θ 1 = (θ - Real.sin θ * Real.cos θ) / 2 := by
  simp [cycloidMirrorCurve_def]

/-- At `θ = 0`, `cycloidMirrorCurve` starts at the origin. -/
@[simp]
theorem cycloidMirrorCurve_zero : cycloidMirrorCurve 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Advancing the inclination angle by `π` shifts `cycloidMirrorCurve` vertically by
`(0, π / 2)`. -/
theorem cycloidMirrorCurve_add_pi (θ : ℝ) :
    cycloidMirrorCurve (θ + π) = cycloidMirrorCurve θ + WithLp.toLp 2 ![0, π / 2] := by
  ext i; fin_cases i
  · simp [Real.sin_add_pi]
  · simp only [Fin.mk_one, PiLp.add_apply, cycloidMirrorCurve_apply_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Real.sin_add_pi, Real.cos_add_pi]
    ring

private lemma hasDerivAt_toLp_fin2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f s, g s]) (WithLp.toLp 2 ![f', g']) t := by
  have hfun : (fun s ↦ WithLp.toLp 2 ![f s, g s]) =
      fun s ↦ f s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hval : WithLp.toLp 2 ![f', g'] =
      f' • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g' • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun, hval]
  exact (hf.smul_const _).add (hg.smul_const _)

/-- `cycloidMirrorCurve` is globally parametrized by inclination with `R(θ) = sin θ`. -/
theorem isInclinationParam_cycloidMirrorCurve :
    IsInclinationParam cycloidMirrorCurve Real.sin := by
  rw [isInclinationParam_iff]
  intro θ
  have hd0 : HasDerivAt (fun t ↦ Real.sin t ^ 2 / 2) (Real.sin θ * Real.cos θ) θ := by
    have hmul := ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)).div_const 2
    convert hmul using 1
    · ext t; simp [sq]
    · ring
  have hd1 : HasDerivAt (fun t ↦ (t - Real.sin t * Real.cos t) / 2) (Real.sin θ ^ 2) θ := by
    have hprod := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
    have hdiff := ((hasDerivAt_id θ).sub hprod).div_const 2
    convert hdiff using 1
    · ext t; simp
    · linarith [Real.sin_sq_add_cos_sq θ]
  have hfun : cycloidMirrorCurve = fun s ↦
      WithLp.toLp 2 ![Real.sin s ^ 2 / 2, (s - Real.sin s * Real.cos s) / 2] :=
    funext cycloidMirrorCurve_def
  rw [hfun]
  convert hasDerivAt_toLp_fin2 hd0 hd1 using 1
  ext i; fin_cases i <;> simp [sq]

/-- The caustic by reflection of `cycloidMirrorCurve` is globally similar to `cycloidMirrorCurve`
with scale factor `1 / 2`: `reflectionCaustic cycloidMirrorCurve sin θ = (1 / 2) •
cycloidMirrorCurve (2 * θ)`. -/
theorem cycloidMirrorCurve_reflectionCaustic (θ : ℝ) :
    reflectionCaustic cycloidMirrorCurve Real.sin θ =
      (1 / 2 : ℝ) • cycloidMirrorCurve (2 * θ) := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, reflectionCaustic_apply_zero,
      cycloidMirrorCurve_apply_zero, Real.sin_two_mul, Real.cos_two_mul']
    linear_combination -(Real.sin θ ^ 2 / 2) * Real.sin_sq_add_cos_sq θ
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, reflectionCaustic_apply_one,
      cycloidMirrorCurve_apply_one, Real.sin_two_mul, Real.cos_two_mul']
    linear_combination (Real.sin θ * Real.cos θ / 2) * Real.sin_sq_add_cos_sq θ

/-- `cycloidMirrorCurve` is globally similar to its caustic by reflection (`a = 1 / 2`, `β = 0`,
`sgn = 1`). -/
theorem isCausticSimilarOn_cycloidMirrorCurve_reflection :
    IsCausticSimilarOn Set.univ cycloidMirrorCurve Real.sin reflectionTilt (fun _ ↦ -1)
      (1 / 2) 0 1 := by
  refine isCausticSimilarOn_iff.mpr ⟨Or.inl rfl, 0, fun θ _ ↦ ?_⟩
  rw [conormalCaustic_reflectionTilt, cycloidMirrorCurve_reflectionCaustic, zero_add,
    similarityIsometry_one, planarRot_zero, Int.cast_one, one_mul, reflectionCausticAngle_eq,
    sub_zero]
  rfl

/-- `cycloidMirrorCurve` is globally a vertical mirror on `Set.univ`. -/
theorem isVerticalCurveOn_cycloidMirrorCurve :
    IsVerticalCurveOn Set.univ cycloidMirrorCurve := by
  refine isVerticalCurveOn_of_strictMonoOn_y fun x _ y _ hxy ↦ ?_
  have hsm := strictMonoOn_y_of_pos_away_from_mul_pi
    (isInclinationParam_cycloidMirrorCurve.on (Set.Ioo (x - 1) (y + 1)))
    (fun θ _ hs ↦ mul_self_pos.mpr hs)
  exact hsm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hxy

/-- The caustic by reflection of `cycloidMirrorCurve` is globally a vertical curve on
`Set.univ`. -/
theorem isVerticalCurveOn_reflectionCaustic_cycloidMirrorCurve :
    IsVerticalCurveOn Set.univ (reflectionCaustic cycloidMirrorCurve Real.sin) := by
  refine isVerticalCurveOn_of_strictMonoOn_y fun x _ y _ hxy ↦ ?_
  have hsm := strictMonoOn_y_of_pos_away_from_mul_pi
    (isInclinationParam_cycloidMirrorCurve.on (Set.Ioo (2 * x - 1) (2 * y + 1)))
    (fun θ _ hs ↦ mul_self_pos.mpr hs)
  have hlt : cycloidMirrorCurve (2 * x) 1 < cycloidMirrorCurve (2 * y) 1 :=
    hsm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  simp only [cycloidMirrorCurve_reflectionCaustic, PiLp.smul_apply, smul_eq_mul]
  linarith

/-- The caustic radius of `cycloidMirrorCurve` is `(1 / 2) * sin (2 * θ)`, vanishing at every half-
integer multiple of `π`. -/
theorem reflectionCausticRadius_cycloidMirrorCurve (θ : ℝ) :
    reflectionCausticRadius Real.sin Real.cos θ = (1 / 2) * Real.sin (2 * θ) := by
  rw [reflectionCausticRadius_apply, Real.sin_two_mul]
  ring

/-- On the second half `[π / 2, π]` of a single cycloid mirror arc, the caustic traces a second
half-sized cycloid arc shifted vertically by `(0, π / 4)`. -/
theorem cycloidMirrorCurve_reflectionCaustic_second_arc (θ : ℝ) :
    reflectionCaustic cycloidMirrorCurve Real.sin (θ + π / 2) =
      WithLp.toLp 2 ![0, π / 4] + (1 / 2 : ℝ) • cycloidMirrorCurve (2 * θ) := by
  rw [cycloidMirrorCurve_reflectionCaustic,
    show 2 * (θ + π / 2) = 2 * θ + π by ring, cycloidMirrorCurve_add_pi, smul_add]
  ext i; fin_cases i
  · simp
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    ring

/-- On `[0, π]`, the caustic of `cycloidMirrorCurve` has cusps at `θ = 0, π / 2, π` (where its
caustic radius vanishes), with endpoints `c(0) = r(0)` and `c(π) = r(π)` and distinct middle cusp
`c(π / 2)` at the midpoint on the `y`-axis. -/
theorem cycloidMirrorCurve_reflectionCaustic_cusps :
    let r := cycloidMirrorCurve
    let c := reflectionCaustic cycloidMirrorCurve Real.sin
    c 0 = r 0 ∧
      c (π / 2) = (1 / 2 : ℝ) • (r 0 + r π) ∧
      c (π / 2) 0 = 0 ∧
      c π = r π ∧
      reflectionCausticRadius Real.sin Real.cos 0 = 0 ∧
      reflectionCausticRadius Real.sin Real.cos (π / 2) = 0 ∧
      reflectionCausticRadius Real.sin Real.cos π = 0 ∧
      c 0 ≠ c (π / 2) ∧
      c (π / 2) ≠ c π := by
  dsimp only
  have hc0 : reflectionCaustic cycloidMirrorCurve Real.sin 0 = cycloidMirrorCurve 0 :=
    reflectionCaustic_at_zero _ _
  have hc_half : reflectionCaustic cycloidMirrorCurve Real.sin (π / 2) =
      (1 / 2 : ℝ) • (cycloidMirrorCurve 0 + cycloidMirrorCurve π) := by
    rw [cycloidMirrorCurve_reflectionCaustic, cycloidMirrorCurve_zero, zero_add,
      show 2 * (π / 2) = π by ring]
  have hc_half_x : reflectionCaustic cycloidMirrorCurve Real.sin (π / 2) 0 = 0 := by
    rw [cycloidMirrorCurve_reflectionCaustic, show 2 * (π / 2) = π by ring]
    simp
  have hc_pi : reflectionCaustic cycloidMirrorCurve Real.sin π = cycloidMirrorCurve π := by
    simpa using reflectionCaustic_at_mul_pi cycloidMirrorCurve Real.sin 1
  have hr0 : reflectionCausticRadius Real.sin Real.cos 0 = 0 := by
    rw [reflectionCausticRadius_cycloidMirrorCurve]; simp
  have hr_half : reflectionCausticRadius Real.sin Real.cos (π / 2) = 0 := by
    rw [reflectionCausticRadius_cycloidMirrorCurve, show 2 * (π / 2) = π by ring]; simp
  have hr_pi : reflectionCausticRadius Real.sin Real.cos π = 0 := by
    rw [reflectionCausticRadius_cycloidMirrorCurve, Real.sin_two_mul]; simp
  have hne0 : reflectionCaustic cycloidMirrorCurve Real.sin 0 ≠
      reflectionCaustic cycloidMirrorCurve Real.sin (π / 2) := by
    intro h
    have hy := congr_arg (fun p : ℝ² ↦ p 1) h
    rw [hc0, cycloidMirrorCurve_reflectionCaustic, show 2 * (π / 2) = π by ring] at hy
    simp only [cycloidMirrorCurve_apply_one, PiLp.smul_apply, smul_eq_mul, Real.sin_zero,
      Real.cos_zero, Real.sin_pi, Real.cos_pi] at hy
    linarith [Real.pi_pos]
  have hne1 : reflectionCaustic cycloidMirrorCurve Real.sin (π / 2) ≠
      reflectionCaustic cycloidMirrorCurve Real.sin π := by
    intro h
    have hy := congr_arg (fun p : ℝ² ↦ p 1) h
    rw [hc_pi, cycloidMirrorCurve_reflectionCaustic, show 2 * (π / 2) = π by ring] at hy
    simp only [cycloidMirrorCurve_apply_one, PiLp.smul_apply, smul_eq_mul, Real.sin_pi,
      Real.cos_pi, sub_zero, zero_mul] at hy
    linarith [Real.pi_pos]
  exact ⟨hc0, hc_half, hc_half_x, hc_pi, hr0, hr_half, hr_pi, hne0, hne1⟩

end CycloidalMirror

/-! ### Section 4: Collinearity of Caustic Cusps -/

section CuspCollinearity

private lemma tendsto_reflectionCaustic_nhdsGT_zero {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr0 : ContinuousWithinAt r (Set.Ici 0) 0) (hR0 : ContinuousWithinAt R (Set.Ici 0) 0) :
    Tendsto (reflectionCaustic r R) (𝓝[>] 0) (𝓝 (r 0)) := by
  have hr_gt : Tendsto r (𝓝[>] 0) (𝓝 (r 0)) := hr0.mono Set.Ioi_subset_Ici_self
  have hR_gt : Tendsto R (𝓝[>] 0) (𝓝 (R 0)) := hR0.mono Set.Ioi_subset_Ici_self
  have hsin_gt : Tendsto Real.sin (𝓝[>] 0) (𝓝 (Real.sin 0)) :=
    (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds
  have htan_gt : Tendsto (fun θ ↦ unitTangent (2 * θ)) (𝓝[>] 0) (𝓝 (unitTangent (2 * 0))) :=
    (((contDiff_unitTangent (n := 0)).continuous.comp
      (continuous_const.mul continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hsc : Tendsto (fun θ ↦ (1 / 2) * R θ * Real.sin θ) (𝓝[>] 0)
      (𝓝 ((1 / 2) * R 0 * Real.sin 0)) :=
    ((tendsto_const_nhds.mul hR_gt).mul hsin_gt)
  have hfun : reflectionCaustic r R =
      fun θ ↦ r θ + ((1 / 2) * R θ * Real.sin θ) • unitTangent (2 * θ) :=
    funext (reflectionCaustic_apply r R)
  rw [hfun]
  simpa [Real.sin_zero] using hr_gt.add (hsc.smul htan_gt)

/-- Position of a pantograph mirror's caustic by reflection relative to `r 0` on `Set.Ici 0`:
if `r` is inclination-parametrized on `Set.Ici 0` by `R` differentiable on `Set.Ici 0` satisfying
`IsMirrorPantographSolOn (Set.Ici 0) a R`, then
`reflectionCaustic r R θ - r 0 = a • (r (2 * θ) - r 0)` for all `θ ∈ Set.Ici 0`. -/
theorem pantograph_caustic_pos_rel_on_Ici {r : ℝ → ℝ²} {R : ℝ → ℝ} {a : ℝ}
    (hr : IsInclinationParamOn (Set.Ici 0) r R) (hR : DifferentiableOn ℝ R (Set.Ici 0))
    (hsol : IsMirrorPantographSolOn (Set.Ici 0) a R) {θ : ℝ} (hθ : θ ∈ Set.Ici 0) :
    reflectionCaustic r R θ - r 0 = a • (r (2 * θ) - r 0) := by
  have hcaust : IsCausticSimilarOn (Set.Ioi 0) r R reflectionTilt (fun _ ↦ -1) a 0 1 :=
    (isCausticSimilarOn_reflectionCaustic_iff_on isOpen_Ioi isPreconnected_Ioi isOpen_Ioi
      Set.Subset.rfl (fun t ht ↦ mul_pos two_pos ht) (hr.mono Set.Ioi_subset_Ici_self)
      (hR.mono Set.Ioi_subset_Ici_self)).mpr (hsol.mono Set.Ioi_subset_Ici_self)
  rcases isCausticSimilarOn_iff.mp hcaust with ⟨_, v₀, hv₀⟩
  have hval : ∀ t ∈ Set.Ioi (0 : ℝ), reflectionCaustic r R t = v₀ + a • r (2 * t) :=
    fun t ht ↦ by
      simpa [conormalCaustic_reflectionTilt, similarityIsometry_one, planarRot_zero,
        Int.cast_one, one_mul, reflectionCausticAngle_eq, sub_zero] using hv₀ t ht
  have hr0 : ContinuousWithinAt r (Set.Ici 0) 0 :=
    (isInclinationParamOn_iff.mp hr 0 (Set.mem_Ici.mpr le_rfl)).continuousWithinAt
  have hR0 : ContinuousWithinAt R (Set.Ici 0) 0 := hR.continuousOn 0 (Set.mem_Ici.mpr le_rfl)
  have hlim_l : Tendsto (reflectionCaustic r R) (𝓝[>] 0) (𝓝 (r 0)) :=
    tendsto_reflectionCaustic_nhdsGT_zero hr0 hR0
  have h2_nhds : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ (2 : ℝ) * t) := continuous_const.mul continuous_id
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2_nhds
      (by filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos two_pos ht)
  have hr0_gt : Tendsto r (𝓝[>] 0) (𝓝 (r 0)) := hr0.mono Set.Ioi_subset_Ici_self
  have hlim_r : Tendsto (fun t ↦ v₀ + a • r (2 * t)) (𝓝[>] 0) (𝓝 (v₀ + a • r 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.smul (hr0_gt.comp h2))
  have hlim_l' : Tendsto (reflectionCaustic r R) (𝓝[>] 0) (𝓝 (v₀ + a • r 0)) :=
    hlim_r.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (hval t ht).symm)
  have h0 : r 0 = v₀ + a • r 0 :=
    tendsto_nhds_unique (f := reflectionCaustic r R) (l := 𝓝[>] 0) hlim_l hlim_l'
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hθ) with rfl | hpos
  · simp [reflectionCaustic_at_zero]
  · calc reflectionCaustic r R θ - r 0
        = (v₀ + a • r (2 * θ)) - (v₀ + a • r 0) := by rw [hval θ hpos, ← h0]
      _ = a • (r (2 * θ) - r 0) := by rw [add_sub_add_left_eq_sub, ← smul_sub]

/-- Position of a pantograph mirror's caustic by reflection relative to `r 0` on all of `ℝ`:
if `r` is globally inclination-parametrized by differentiable `R` satisfying
`IsMirrorPantographSol a R`, then `reflectionCaustic r R θ - r 0 = a • (r (2 * θ) - r 0)` for all
`θ : ℝ`. -/
theorem pantograph_caustic_pos_rel {r : ℝ → ℝ²} {R : ℝ → ℝ} {a : ℝ}
    (hr : IsInclinationParam r R) (hR : Differentiable ℝ R)
    (hsol : IsMirrorPantographSol a R) (θ : ℝ) :
    reflectionCaustic r R θ - r 0 = a • (r (2 * θ) - r 0) := by
  have hcaust : IsCausticSimilarOn Set.univ r R reflectionTilt (fun _ ↦ -1) a 0 1 :=
    (isCausticSimilarOn_reflectionCaustic_iff_on isOpen_univ isPreconnected_univ isOpen_univ
      Set.Subset.rfl (fun _ _ ↦ Set.mem_univ _) (hr.on Set.univ) hR.differentiableOn).mpr
      (hsol.on Set.univ)
  rcases isCausticSimilarOn_iff.mp hcaust with ⟨_, v₀, hv₀⟩
  have hval : ∀ t : ℝ, reflectionCaustic r R t = v₀ + a • r (2 * t) := fun t ↦ by
    simpa [conormalCaustic_reflectionTilt, similarityIsometry_one, planarRot_zero,
      Int.cast_one, one_mul, reflectionCausticAngle_eq, sub_zero] using hv₀ t (Set.mem_univ t)
  have h0 : r 0 = v₀ + a • r 0 := by
    have h := hval 0
    rwa [reflectionCaustic_at_zero, mul_zero] at h
  calc reflectionCaustic r R θ - r 0
      = (v₀ + a • r (2 * θ)) - (v₀ + a • r 0) := by rw [hval θ, ← h0]
    _ = a • (r (2 * θ) - r 0) := by rw [add_sub_add_left_eq_sub, ← smul_sub]

private lemma pantograph_caustic_cusps_mem_affineSpan_of_pos_rel {r : ℝ → ℝ²} {R : ℝ → ℝ} {a : ℝ}
    (hrel : ∀ θ ∈ Set.Ici (0 : ℝ), reflectionCaustic r R θ - r 0 = a • (r (2 * θ) - r 0))
    (n : ℕ) :
    reflectionCaustic r R ((2 : ℝ) ^ n * π) ∈
      affineSpan ℝ ({r 0, reflectionCaustic r R (π / 2)} : Set ℝ²) := by
  have hO : r 0 ∈ affineSpan ℝ ({r 0, reflectionCaustic r R (π / 2)} : Set ℝ²) :=
    subset_affineSpan ℝ _ (Set.mem_insert _ _)
  have hA : reflectionCaustic r R (π / 2) ∈
      affineSpan ℝ ({r 0, reflectionCaustic r R (π / 2)} : Set ℝ²) :=
    subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hc_pow : ∀ m : ℕ, reflectionCaustic r R ((2 : ℝ) ^ m * π) = r ((2 : ℝ) ^ m * π) :=
    fun m ↦ by simpa [Nat.cast_pow] using reflectionCaustic_at_mul_pi r R ((2 ^ m : ℕ) : ℤ)
  by_cases ha : a = 0
  · have hnn : (2 : ℝ) ^ n * π ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by positivity [Real.pi_pos])
    have h := hrel ((2 : ℝ) ^ n * π) hnn
    rw [ha, zero_smul, sub_eq_zero] at h
    rw [h]
    exact hO
  · have hhalf : reflectionCaustic r R (π / 2) - r 0 = a • (r π - r 0) := by
      have h := hrel (π / 2) (Set.mem_Ici.mpr (by positivity [Real.pi_pos]))
      rwa [show 2 * (π / 2) = π by ring] at h
    have hr_pi : r π - r 0 = a⁻¹ • (reflectionCaustic r R (π / 2) - r 0) := by
      calc r π - r 0
          = a⁻¹ • (a • (r π - r 0)) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        _ = a⁻¹ • (reflectionCaustic r R (π / 2) - r 0) := by rw [← hhalf]
    have hr_pow : ∀ m : ℕ,
        r ((2 : ℝ) ^ m * π) - r 0 = (a⁻¹) ^ (m + 1) • (reflectionCaustic r R (π / 2) - r 0) := by
      intro m
      induction m with
      | zero => simpa using hr_pi
      | succ m ih =>
        have hnn : (2 : ℝ) ^ m * π ∈ Set.Ici (0 : ℝ) :=
          Set.mem_Ici.mpr (by positivity [Real.pi_pos])
        have hm := hrel ((2 : ℝ) ^ m * π) hnn
        rw [hc_pow m, show 2 * ((2 : ℝ) ^ m * π) = (2 : ℝ) ^ (m + 1) * π by
          rw [pow_succ']; ring] at hm
        calc r ((2 : ℝ) ^ (m + 1) * π) - r 0
            = a⁻¹ • (a • (r ((2 : ℝ) ^ (m + 1) * π) - r 0)) := by
                rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
          _ = a⁻¹ • (r ((2 : ℝ) ^ m * π) - r 0) := by rw [← hm]
          _ = a⁻¹ • ((a⁻¹) ^ (m + 1) • (reflectionCaustic r R (π / 2) - r 0)) := by rw [ih]
          _ = (a⁻¹) ^ (m + 2) • (reflectionCaustic r R (π / 2) - r 0) := by
                rw [smul_smul, ← pow_succ']
    have hvec : reflectionCaustic r R (π / 2) -ᵥ r 0 ∈
        (affineSpan ℝ ({r 0, reflectionCaustic r R (π / 2)} : Set ℝ²)).direction :=
      AffineSubspace.vsub_mem_direction hA hO
    have hmem : (a⁻¹) ^ (n + 1) • (reflectionCaustic r R (π / 2) -ᵥ r 0) +ᵥ r 0 ∈
        affineSpan ℝ ({r 0, reflectionCaustic r R (π / 2)} : Set ℝ²) :=
      AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ _ hvec) hO
    have heq : reflectionCaustic r R ((2 : ℝ) ^ n * π) =
        (a⁻¹) ^ (n + 1) • (reflectionCaustic r R (π / 2) -ᵥ r 0) +ᵥ r 0 := by
      rw [hc_pow n, vsub_eq_sub, vadd_eq_add, ← hr_pow n]
      abel
    rwa [heq]

private lemma pantograph_caustic_cusps_collinear_of_pos_rel {r : ℝ → ℝ²} {R : ℝ → ℝ} {a : ℝ}
    (hrel : ∀ θ ∈ Set.Ici (0 : ℝ), reflectionCaustic r R θ - r 0 = a • (r (2 * θ) - r 0)) :
    Collinear ℝ ({reflectionCaustic r R 0, reflectionCaustic r R (π / 2)} ∪
      Set.range (fun n : ℕ ↦ reflectionCaustic r R ((2 : ℝ) ^ n * π))) := by
  have hsub : {reflectionCaustic r R 0, reflectionCaustic r R (π / 2)} ∪
      Set.range (fun n : ℕ ↦ reflectionCaustic r R ((2 : ℝ) ^ n * π)) ⊆
      (affineSpan ℝ ({r 0, reflectionCaustic r R (π / 2)} : Set ℝ²) : Set ℝ²) := by
    intro p hp
    rw [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hp
    rcases hp with (rfl | rfl) | ⟨n, rfl⟩
    · rw [reflectionCaustic_at_zero]
      exact subset_affineSpan ℝ _ (Set.mem_insert _ _)
    · exact subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · exact pantograph_caustic_cusps_mem_affineSpan_of_pos_rel hrel n
  have hcol_span :
      Collinear ℝ (affineSpan ℝ ({r 0, reflectionCaustic r R (π / 2)} : Set ℝ²) : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨r 0, r 0 -ᵥ reflectionCaustic r R (π / 2), fun p hp ↦ ?_⟩
    have hO : r 0 ∈ affineSpan ℝ ({r 0, reflectionCaustic r R (π / 2)} : Set ℝ²) :=
      subset_affineSpan ℝ _ (Set.mem_insert _ _)
    have hdir : p -ᵥ r 0 ∈ Submodule.span ℝ {r 0 -ᵥ reflectionCaustic r R (π / 2)} := by
      have h := AffineSubspace.vsub_mem_direction hp hO
      rwa [direction_affineSpan, vectorSpan_pair] at h
    rcases Submodule.mem_span_singleton.mp hdir with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [vadd_eq_add, ht, vsub_eq_sub]
    abel
  exact hcol_span.subset hsub

/-- On `Set.Ici 0`, every dyadic cusp `reflectionCaustic r R (2 ^ n * π)` lies on the affine line
spanned by `r 0` and `reflectionCaustic r R (π / 2)`. -/
theorem pantograph_caustic_cusp_mem_affineSpan_on_Ici {r : ℝ → ℝ²} {R : ℝ → ℝ} {a : ℝ}
    (hr : IsInclinationParamOn (Set.Ici 0) r R) (hR : DifferentiableOn ℝ R (Set.Ici 0))
    (hsol : IsMirrorPantographSolOn (Set.Ici 0) a R) (n : ℕ) :
    reflectionCaustic r R ((2 : ℝ) ^ n * π) ∈
      affineSpan ℝ ({r 0, reflectionCaustic r R (π / 2)} : Set ℝ²) :=
  pantograph_caustic_cusps_mem_affineSpan_of_pos_rel
    (fun _ hθ ↦ pantograph_caustic_pos_rel_on_Ici hr hR hsol hθ) n

/-- For a global pantograph mirror on `ℝ`, every dyadic cusp `reflectionCaustic r R (2 ^ n * π)`
lies on the affine line spanned by `r 0` and `reflectionCaustic r R (π / 2)`. -/
theorem pantograph_caustic_cusp_mem_affineSpan {r : ℝ → ℝ²} {R : ℝ → ℝ} {a : ℝ}
    (hr : IsInclinationParam r R) (hR : Differentiable ℝ R)
    (hsol : IsMirrorPantographSol a R) (n : ℕ) :
    reflectionCaustic r R ((2 : ℝ) ^ n * π) ∈
      affineSpan ℝ ({r 0, reflectionCaustic r R (π / 2)} : Set ℝ²) :=
  pantograph_caustic_cusp_mem_affineSpan_on_Ici (hr.on (Set.Ici 0)) hR.differentiableOn
    (hsol.on (Set.Ici 0)) n

/-- Collinearity of caustic cusps on `Set.Ici 0`: for any pantograph mirror `(r, R)` on `θ ≥ 0`
satisfying `IsMirrorPantographSolOn (Set.Ici 0) a R`, the caustic points at
`θ = 0, π / 2, π, 2 * π, 4 * π, ...` are collinear. -/
theorem pantograph_caustic_cusps_collinear_on_Ici {r : ℝ → ℝ²} {R : ℝ → ℝ} {a : ℝ}
    (hr : IsInclinationParamOn (Set.Ici 0) r R) (hR : DifferentiableOn ℝ R (Set.Ici 0))
    (hsol : IsMirrorPantographSolOn (Set.Ici 0) a R) :
    Collinear ℝ ({reflectionCaustic r R 0, reflectionCaustic r R (π / 2)} ∪
      Set.range (fun n : ℕ ↦ reflectionCaustic r R ((2 : ℝ) ^ n * π))) :=
  pantograph_caustic_cusps_collinear_of_pos_rel
    (fun _ hθ ↦ pantograph_caustic_pos_rel_on_Ici hr hR hsol hθ)

/-- Collinearity of caustic cusps on `ℝ`: for any global pantograph mirror `(r, R)` satisfying
`IsMirrorPantographSol a R`, the caustic points at `θ = 0, π / 2, π, 2 * π, 4 * π, ...` are
collinear. -/
theorem pantograph_caustic_cusps_collinear {r : ℝ → ℝ²} {R : ℝ → ℝ} {a : ℝ}
    (hr : IsInclinationParam r R) (hR : Differentiable ℝ R)
    (hsol : IsMirrorPantographSol a R) :
    Collinear ℝ ({reflectionCaustic r R 0, reflectionCaustic r R (π / 2)} ∪
      Set.range (fun n : ℕ ↦ reflectionCaustic r R ((2 : ℝ) ^ n * π))) :=
  pantograph_caustic_cusps_collinear_on_Ici (hr.on (Set.Ici 0)) hR.differentiableOn
    (hsol.on (Set.Ici 0))

/-- Concrete non-degenerate witness for cusp collinearity on the cycloidal mirror
`cycloidMirrorCurve`: the cusps at `θ = 0, π / 2, π, 2 * π, 4 * π, ...` are collinear and
the initial cusps at `θ = 0` and `θ = π / 2` are distinct. -/
theorem cycloidMirrorCurve_reflectionCaustic_cusps_collinear :
    Collinear ℝ ({reflectionCaustic cycloidMirrorCurve Real.sin 0,
      reflectionCaustic cycloidMirrorCurve Real.sin (π / 2)} ∪
      Set.range (fun n : ℕ ↦ reflectionCaustic cycloidMirrorCurve Real.sin ((2 : ℝ) ^ n * π))) ∧
      reflectionCaustic cycloidMirrorCurve Real.sin 0 ≠
        reflectionCaustic cycloidMirrorCurve Real.sin (π / 2) :=
  ⟨pantograph_caustic_cusps_collinear isInclinationParam_cycloidMirrorCurve
      Real.differentiable_sin (by simpa using cycloid_isMirrorPantographSol 1),
    cycloidMirrorCurve_reflectionCaustic_cusps.2.2.2.2.2.2.2.1⟩

end CuspCollinearity

end Papers.arxiv_2206_09510
