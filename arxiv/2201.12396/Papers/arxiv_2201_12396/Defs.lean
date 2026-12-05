module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Al-Zoubi, "Tubular Surfaces Whose
   Gauss Map N Satisfies $\Delta^{II}N = \Lambda N$", arXiv:2201.12396 (v1),
   https://arxiv.org/abs/2201.12396. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.SecondFundamentalLaplacian

/-!
# Definitions for Tubular Surfaces and Anchor Rings in $\mathbb{E}^3$

This module defines the canonical tubular surface parametrization around a regular space curve in
`EuclideanSpace ℝ (Fin 3)` using the Frenet--Serret apparatus
(`InnerProductGeometry.curveTangent`, `InnerProductGeometry.principalNormal`,
`InnerProductGeometry.curveBinormal`, `InnerProductGeometry.frenetCurvature`,
`InnerProductGeometry.frenetTorsion`), together with the radius regularity predicate, the
tubular scale factor $\delta = 1 - r\kappa\cos\phi$, the auxiliary function
$\beta = \kappa'\cos\phi + \kappa\tau\sin\phi$, and the standard anchor-ring parametrization.

## Main declarations

- `Papers.arxiv_2201_12396.IsUnitSpeedOn`,
  `Papers.arxiv_2201_12396.IsPositiveCurvatureOn`,
  `Papers.arxiv_2201_12396.IsAdmissibleTubeRadius`: regularity, strict curvature positivity, and
  admissible radius ($0 < r < 1/\kappa$) predicates along an open parameter set.
- `Papers.arxiv_2201_12396.tubeParam`, `Papers.arxiv_2201_12396.tubeDelta`,
  `Papers.arxiv_2201_12396.tubeBeta`: tubular surface parametrization
  $\mathbf{x}(u, \phi) = \mathbf{a}(u) + r\cos\phi\,\mathbf{h}(u) + r\sin\phi\,\mathbf{b}(u)$,
  scale factor $\delta(u, \phi) = 1 - r\kappa(u)\cos\phi$, and
  $\beta(u, \phi) = \kappa'(u)\cos\phi + \kappa(u)\tau(u)\sin\phi$.
- `Papers.arxiv_2201_12396.anchorRingParam`: standard toroidal parametrization of an anchor ring
  of major radius $R$ and minor radius $r$.
- `Papers.arxiv_2201_12396.tubeDelta_pos`: strict positivity $\delta(u, \phi) > 0$ for admissible
  tube radii.

## Source correspondence

Corresponds to Section 3 (`Tubes in \mathbb{E}^3`, lines 254--285 and 321--327) of
`main.tex` (`arXiv:2201.12396v1`):
- Unit-speed, positive-curvature, and radius-regularity conditions ($0 < r < \min 1/|\kappa|$):
  `IsUnitSpeedOn`, `IsPositiveCurvatureOn`, `IsAdmissibleTubeRadius`.
- Tubular surface parametrization $\mathfrak{F} : \mathbf{x}(u, \phi)$: `tubeParam`.
- Scale factor $\delta := 1 - r\kappa\cos\phi$ and auxiliary function
  $\beta := \kappa'\cos\phi + \kappa\tau\sin\phi$: `tubeDelta`, `tubeBeta`, `tubeDelta_pos`.
- Anchor ring parametrization: `anchorRingParam`.

## Formalization Notes

None.
-/

@[expose] public section

open InnerProductGeometry Set WithLp
open scoped RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2201_12396

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ has unit speed on $U \subseteq \mathbb{R}$ if
$\|\gamma'(u)\| = 1$ for all $u \in U$. -/
def IsUnitSpeedOn (γ : ℝ → ℝ³) (U : Set ℝ) : Prop :=
  ∀ u ∈ U, ‖deriv γ u‖ = 1

/-- Definitional unfolding of `IsUnitSpeedOn`. -/
theorem isUnitSpeedOn_def (γ : ℝ → ℝ³) (U : Set ℝ) :
    IsUnitSpeedOn γ U = (∀ u ∈ U, ‖deriv γ u‖ = 1) := rfl

/-- Logical characterization of `IsUnitSpeedOn`. -/
@[simp, grind =]
theorem isUnitSpeedOn_iff (γ : ℝ → ℝ³) (U : Set ℝ) :
    IsUnitSpeedOn γ U ↔ ∀ u ∈ U, ‖deriv γ u‖ = 1 := Iff.rfl

/-- A curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ has strictly positive Frenet curvature on
$U \subseteq \mathbb{R}$ if $\kappa_\gamma(u) > 0$ for all $u \in U$. -/
def IsPositiveCurvatureOn (γ : ℝ → ℝ³) (U : Set ℝ) : Prop :=
  ∀ u ∈ U, 0 < frenetCurvature γ u

/-- Definitional unfolding of `IsPositiveCurvatureOn`. -/
theorem isPositiveCurvatureOn_def (γ : ℝ → ℝ³) (U : Set ℝ) :
    IsPositiveCurvatureOn γ U = (∀ u ∈ U, 0 < frenetCurvature γ u) := rfl

/-- Logical characterization of `IsPositiveCurvatureOn`. -/
@[simp, grind =]
theorem isPositiveCurvatureOn_iff (γ : ℝ → ℝ³) (U : Set ℝ) :
    IsPositiveCurvatureOn γ U ↔ ∀ u ∈ U, 0 < frenetCurvature γ u := Iff.rfl

/-- A radius $r \in \mathbb{R}$ is admissible for a tubular surface around $\gamma$ on
$U \subseteq \mathbb{R}$ if $r > 0$ and $r\,\kappa_\gamma(u) < 1$ for all $u \in U$. -/
def IsAdmissibleTubeRadius (γ : ℝ → ℝ³) (r : ℝ) (U : Set ℝ) : Prop :=
  0 < r ∧ ∀ u ∈ U, r * frenetCurvature γ u < 1

/-- Definitional unfolding of `IsAdmissibleTubeRadius`. -/
theorem isAdmissibleTubeRadius_def (γ : ℝ → ℝ³) (r : ℝ) (U : Set ℝ) :
    IsAdmissibleTubeRadius γ r U = (0 < r ∧ ∀ u ∈ U, r * frenetCurvature γ u < 1) := rfl

/-- Logical characterization of `IsAdmissibleTubeRadius`. -/
@[simp, grind =]
theorem isAdmissibleTubeRadius_iff (γ : ℝ → ℝ³) (r : ℝ) (U : Set ℝ) :
    IsAdmissibleTubeRadius γ r U ↔ 0 < r ∧ ∀ u ∈ U, r * frenetCurvature γ u < 1 := Iff.rfl

/-- Tubular surface parametrization of radius $r$ around a space curve $\gamma : \mathbb{R} \to
\mathbb{R}^3$:
$\mathbf{x}(u, \phi) = \gamma(u) + r\cos\phi\,N_\gamma(u) + r\sin\phi\,B_\gamma(u)$. -/
def tubeParam (γ : ℝ → ℝ³) (r : ℝ) (p : ℝ²) : ℝ³ :=
  γ (p 0) + (r * Real.cos (p 1)) • principalNormal γ (p 0) +
    (r * Real.sin (p 1)) • curveBinormal γ (p 0)

/-- Defining formula for `tubeParam`. -/
theorem tubeParam_def (γ : ℝ → ℝ³) (r : ℝ) (p : ℝ²) :
    tubeParam γ r p =
      γ (p 0) + (r * Real.cos (p 1)) • principalNormal γ (p 0) +
        (r * Real.sin (p 1)) • curveBinormal γ (p 0) := rfl

/-- The tubular scale factor $\delta(u, \phi) = 1 - r\,\kappa_\gamma(u)\cos\phi$. -/
def tubeDelta (γ : ℝ → ℝ³) (r : ℝ) (p : ℝ²) : ℝ :=
  1 - r * frenetCurvature γ (p 0) * Real.cos (p 1)

/-- Defining formula for `tubeDelta`. -/
theorem tubeDelta_def (γ : ℝ → ℝ³) (r : ℝ) (p : ℝ²) :
    tubeDelta γ r p = 1 - r * frenetCurvature γ (p 0) * Real.cos (p 1) := rfl

/-- The auxiliary function
$\beta(u, \phi) = \kappa'_\gamma(u)\cos\phi + \kappa_\gamma(u)\tau_\gamma(u)\sin\phi$. -/
def tubeBeta (γ : ℝ → ℝ³) (p : ℝ²) : ℝ :=
  deriv (frenetCurvature γ) (p 0) * Real.cos (p 1) +
    frenetCurvature γ (p 0) * frenetTorsion γ (p 0) * Real.sin (p 1)

/-- Defining formula for `tubeBeta`. -/
theorem tubeBeta_def (γ : ℝ → ℝ³) (p : ℝ²) :
    tubeBeta γ p =
      deriv (frenetCurvature γ) (p 0) * Real.cos (p 1) +
        frenetCurvature γ (p 0) * frenetTorsion γ (p 0) * Real.sin (p 1) := rfl

/-- Standard toroidal parametrization of an anchor ring of major radius $R$ and minor radius $r$:
$\mathbf{x}(u, \phi) = ((R + r\cos\phi)\cos u, (R + r\cos\phi)\sin u, r\sin\phi)$. -/
def anchorRingParam (R r : ℝ) (p : ℝ²) : ℝ³ :=
  toLp 2 ![(R + r * Real.cos (p 1)) * Real.cos (p 0),
    (R + r * Real.cos (p 1)) * Real.sin (p 0), r * Real.sin (p 1)]

/-- Defining formula for `anchorRingParam`. -/
theorem anchorRingParam_def (R r : ℝ) (p : ℝ²) :
    anchorRingParam R r p =
      toLp 2 ![(R + r * Real.cos (p 1)) * Real.cos (p 0),
        (R + r * Real.cos (p 1)) * Real.sin (p 0), r * Real.sin (p 1)] := rfl

/-- For an admissible tube radius $r$ along a positive-curvature curve $\gamma$ on $U$, the
scale factor $\delta(u, \phi) = 1 - r\kappa_\gamma(u)\cos\phi$ is strictly positive whenever
$u \in U$. -/
theorem tubeDelta_pos {γ : ℝ → ℝ³} {r : ℝ} {U : Set ℝ}
    (hκ : IsPositiveCurvatureOn γ U) (hr : IsAdmissibleTubeRadius γ r U)
    {p : ℝ²} (hp0 : p 0 ∈ U) :
    0 < tubeDelta γ r p := by
  have hκp : 0 < frenetCurvature γ (p 0) := hκ (p 0) hp0
  have hrκ : r * frenetCurvature γ (p 0) < 1 := hr.2 (p 0) hp0
  have hnonneg : 0 ≤ r * frenetCurvature γ (p 0) := mul_nonneg hr.1.le hκp.le
  have hcos : Real.cos (p 1) ≤ 1 := Real.cos_le_one (p 1)
  have hmul : r * frenetCurvature γ (p 0) * Real.cos (p 1) ≤
      r * frenetCurvature γ (p 0) * 1 :=
    mul_le_mul_of_nonneg_left hcos hnonneg
  rw [tubeDelta_def]
  linarith

end Papers.arxiv_2201_12396
