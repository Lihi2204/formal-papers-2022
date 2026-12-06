module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Arun, Phoolan Prasad, "System of
   kinematical conservation laws (KCL) a review article", arXiv:2203.06857,
   https://arxiv.org/abs/2203.06857. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_06857.PlanarKCL
public import Papers.arxiv_2203_06857.SpatialKCL

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Concave-Wedge Linear Caustics and Periodic Initial Shock Fronts

Formalizes Section 9 of K. R. Arun and Phoolan Prasad, *System of Kinematical Conservation Laws
(KCL): A Review Article* (`arXiv:2203.06857v1`), under standard Lean axioms:

1. **Concave-wedge caustic formation in linear constant-speed ray theory (Section 9.1,
   Figures 1 and 4)**: linear constant-speed normal propagation of a concave wedge
   $x = |\xi| \tan\alpha$ ($0 < \alpha < \pi / 2$) produces immediate ray crossing ($y = 0$
   caustic overlap) for every $t > 0$.
2. **Two-dimensional periodic sinusoidal initial shock front (Section 9.2, Eq. (9.1))**:
   $x_0(y) = 0.2 - 0.2 \cos(\pi y / 2)$ with uniform initial shock Mach number $M_0 = 1.2$,
   period $4$, even symmetry, smoothness, and exact bounds $0 \le x_0(y) \le 0.4$.
3. **Three-dimensional periodic smooth-pulse initial shock front (Section 9.3, Eq. (9.2))**:
   $x_{3,0}(x_1, x_2) = \kappa \bigl(2 - \cos(\pi x_1 / a) - \cos(\pi x_2 / b)\bigr)$ with
   $\kappa = 0.1$, $a = b = 2$, uniform initial Mach number $M_0 = 1.2$, double period $(4, 4)$,
   reflection symmetries, smoothness, and exact bounds $0 \le x_{3,0}(x_1, x_2) \le 0.4$.

## Main declarations

- **Section 9.1 (Concave wedge linear ray caustic)**: `concaveWedgeInitialCurve`,
  `concaveWedgeLinearRayMap`, `concaveWedgeLinearRayMap_caustic_overlap`.
- **Section 9.2 (2-D periodic sinusoidal shock front, Eq. (9.1))**: `planarPeriodicShockMach`,
  `planarPeriodicShockInitial`, `planarPeriodicShockInitialCurve`,
  `planarPeriodicShockInitial_periodic`, `planarPeriodicShockInitial_neg`,
  `planarPeriodicShockInitial_bounds`, `contDiff_planarPeriodicShockInitial`.
- **Section 9.3 (3-D periodic pulse shock front, Eq. (9.2))**: `spatialPeriodicShockKappa`,
  `spatialPeriodicShockHalfPeriod`, `spatialPeriodicShockMach`, `spatialPeriodicShockInitial`,
  `spatialPeriodicShockInitialSurface`, `spatialPeriodicShockInitial_periodic_fst`,
  `spatialPeriodicShockInitial_periodic_snd`, `spatialPeriodicShockInitial_bounds`,
  `contDiff_spatialPeriodicShockInitial`.

## Source correspondence

- `KCL_review_article.tex` (`arXiv:2203.06857v1`), Section 9:
  - Subsection 9.1 (Figures 1 and 4): `concaveWedgeInitialCurve`, `concaveWedgeLinearRayMap`,
    `concaveWedgeLinearRayMap_caustic_overlap`.
  - Subsection 9.2, Eq. (9.1): `planarPeriodicShockMach`, `planarPeriodicShockInitial`,
    `planarPeriodicShockInitialCurve`, `planarPeriodicShockInitial_periodic`,
    `planarPeriodicShockInitial_neg`, `planarPeriodicShockInitial_bounds`,
    `contDiff_planarPeriodicShockInitial`.
  - Subsection 9.3, Eq. (9.2): `spatialPeriodicShockKappa`,
    `spatialPeriodicShockHalfPeriod`, `spatialPeriodicShockMach`, `spatialPeriodicShockInitial`,
    `spatialPeriodicShockInitialSurface`, `spatialPeriodicShockInitial_periodic_fst`,
    `spatialPeriodicShockInitial_periodic_snd`, `spatialPeriodicShockInitial_bounds`,
    `contDiff_spatialPeriodicShockInitial`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_06857

open Real (cos sin tan)
open scoped ContDiff

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 9.1: Concave-Wedge Wavefront and Caustic Formation in Linear Ray Theory -/

/-- Concave-wedge initial wavefront in $\mathbb{R}^2$ parameterized by arclength
$\xi \in \mathbb{R}$ with half-angle $\alpha$: $(|\xi|\sin\alpha, \xi\cos\alpha)$
(tangents $(\pm\sin\alpha, \cos\alpha)$, inward normals $(\cos\alpha, \mp\sin\alpha)$
for $\pm\xi > 0$). -/
@[expose]
def concaveWedgeInitialCurve (α ξ : ℝ) : E2 :=
  vec2 (|ξ| * sin α) (ξ * cos α)

theorem concaveWedgeInitialCurve_def (α ξ : ℝ) :
    concaveWedgeInitialCurve α ξ = vec2 (|ξ| * sin α) (ξ * cos α) := rfl

@[simp, grind =] theorem concaveWedgeInitialCurve_zero (α : ℝ) :
    concaveWedgeInitialCurve α 0 = 0 := by
  simp [concaveWedgeInitialCurve]

/-- Linear constant-speed normal ray evolution of the concave wedge at speed $m_0 > 0$:
for $\xi > 0$ the normal angle is $-\alpha$, and for $\xi < 0$ the normal angle is $+\alpha$. -/
@[expose]
def concaveWedgeLinearRayMap (α m₀ : ℝ) (p : ℝ × ℝ) : E2 :=
  if 0 ≤ p.1 then
    concaveWedgeInitialCurve α p.1 + (m₀ * p.2) • planarUnitNormal (-α)
  else
    concaveWedgeInitialCurve α p.1 + (m₀ * p.2) • planarUnitNormal α

theorem concaveWedgeLinearRayMap_def (α m₀ : ℝ) (p : ℝ × ℝ) :
    concaveWedgeLinearRayMap α m₀ p =
      if 0 ≤ p.1 then
        concaveWedgeInitialCurve α p.1 + (m₀ * p.2) • planarUnitNormal (-α)
      else
        concaveWedgeInitialCurve α p.1 + (m₀ * p.2) • planarUnitNormal α := rfl

/-- **Caustic Overlap in Linear Ray Theory (Section 9.1, Figure 1)**: for any concave wedge
half-angle $\alpha \in (0, \pi / 2)$, constant ray speed $m_0 > 0$, and time $t > 0$, the symmetric
rays $\xi_+ = m_0 t \tan\alpha > 0$ and $\xi_- = -m_0 t \tan\alpha < 0$ cross at the exact same
point on the symmetry axis $y = 0$, so `concaveWedgeLinearRayMap α m₀ (·, t)` fails to be
injective for every $t > 0$. -/
theorem concaveWedgeLinearRayMap_caustic_overlap {α m₀ t : ℝ}
    (hα0 : 0 < α) (hαpi : α < Real.pi / 2) (hm₀ : 0 < m₀) (ht : 0 < t) :
    let ξ₀ := m₀ * t * tan α
    0 < ξ₀ ∧
      concaveWedgeLinearRayMap α m₀ (ξ₀, t) = concaveWedgeLinearRayMap α m₀ (-ξ₀, t) := by
  intro ξ₀
  have htan_pos : 0 < tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα0 hαpi
  have hcos_ne : cos α ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩).ne'
  have hξ₀ : 0 < ξ₀ := mul_pos (mul_pos hm₀ ht) htan_pos
  refine ⟨hξ₀, ?_⟩
  have hnonneg : (0 : ℝ) ≤ ξ₀ := hξ₀.le
  have hnot_nonneg : ¬ (0 : ℝ) ≤ -ξ₀ := not_le.mpr (neg_lt_zero.mpr hξ₀)
  simp only [concaveWedgeLinearRayMap, hnonneg, hnot_nonneg, ↓reduceIte,
    concaveWedgeInitialCurve, planarUnitNormal_def, Real.cos_neg, Real.sin_neg, vec2_smul, vec2_add,
    abs_of_pos hξ₀, abs_of_neg (neg_lt_zero.mpr hξ₀), vec2_ext_iff]
  refine ⟨by ring, ?_⟩
  have htan_eq : tan α * cos α = sin α := Real.tan_mul_cos hcos_ne
  have h1 : ξ₀ * cos α = m₀ * t * sin α := by
    calc ξ₀ * cos α = m₀ * t * (tan α * cos α) := by dsimp [ξ₀]; ring
      _ = m₀ * t * sin α := by rw [htan_eq]
  linarith

/-! ### Section 9.2: Two-Dimensional Periodic Sinusoidal Shock Front (Equation (9.1)) -/

/-- Uniform initial shock Mach number $M_0 = 1.2$ in Section 9.2 (`arXiv:2203.06857v1`). -/
@[expose]
def planarPeriodicShockMach : ℝ := 1.2

theorem planarPeriodicShockMach_def : planarPeriodicShockMach = 1.2 := rfl

/-- Initial two-dimensional periodic sinusoidal shock profile
$x_0(y) = 0.2 - 0.2 \cos(\pi y / 2)$ (Equation (9.1) of `arXiv:2203.06857v1`). -/
@[expose]
def planarPeriodicShockInitial (y : ℝ) : ℝ :=
  0.2 - 0.2 * cos (Real.pi * y / 2)

theorem planarPeriodicShockInitial_def (y : ℝ) :
    planarPeriodicShockInitial y = 0.2 - 0.2 * cos (Real.pi * y / 2) := rfl

/-- Parametric curve $\Omega_0(y) = (0.2 - 0.2\cos(\pi y / 2), y) \in \mathbb{R}^2$ of the
initial 2-D sinusoidal shock front (Equation (9.1)). -/
@[expose]
def planarPeriodicShockInitialCurve (y : ℝ) : E2 :=
  vec2 (planarPeriodicShockInitial y) y

theorem planarPeriodicShockInitialCurve_def (y : ℝ) :
    planarPeriodicShockInitialCurve y = vec2 (planarPeriodicShockInitial y) y := rfl

/-- Spatial period $4$ of the 2-D sinusoidal shock front `planarPeriodicShockInitial`. -/
@[simp] theorem planarPeriodicShockInitial_periodic (y : ℝ) :
    planarPeriodicShockInitial (y + 4) = planarPeriodicShockInitial y := by
  have harg : Real.pi * (y + 4) / 2 = Real.pi * y / 2 + 2 * Real.pi := by ring
  rw [planarPeriodicShockInitial, planarPeriodicShockInitial, harg, Real.cos_add_two_pi]

/-- Even reflection symmetry $x_0(-y) = x_0(y)$ of `planarPeriodicShockInitial`. -/
@[simp] theorem planarPeriodicShockInitial_neg (y : ℝ) :
    planarPeriodicShockInitial (-y) = planarPeriodicShockInitial y := by
  have harg : Real.pi * (-y) / 2 = -(Real.pi * y / 2) := by ring
  rw [planarPeriodicShockInitial, planarPeriodicShockInitial, harg, Real.cos_neg]

/-- Amplitude bounds $0 \le x_0(y) \le 0.4$ for `planarPeriodicShockInitial`. -/
theorem planarPeriodicShockInitial_bounds (y : ℝ) :
    0 ≤ planarPeriodicShockInitial y ∧ planarPeriodicShockInitial y ≤ 0.4 := by
  have hcos1 : -1 ≤ cos (Real.pi * y / 2) := Real.neg_one_le_cos _
  have hcos2 : cos (Real.pi * y / 2) ≤ 1 := Real.cos_le_one _
  rw [planarPeriodicShockInitial]
  exact ⟨by linarith, by linarith⟩

/-- Smoothness of `planarPeriodicShockInitial` on $\mathbb{R}$. -/
theorem contDiff_planarPeriodicShockInitial : ContDiff ℝ ∞ planarPeriodicShockInitial := by
  unfold planarPeriodicShockInitial
  fun_prop

/-! ### Section 9.3: Three-Dimensional Periodic Smooth-Pulse Shock Front (Equation (9.2)) -/

/-- Amplitude constant $\kappa = 0.1$ in Equation (9.2) of `arXiv:2203.06857v1`. -/
@[expose]
def spatialPeriodicShockKappa : ℝ := 0.1

theorem spatialPeriodicShockKappa_def : spatialPeriodicShockKappa = 0.1 := rfl

/-- Half-period constant $a = b = 2$ in Equation (9.2) of `arXiv:2203.06857v1`. -/
@[expose]
def spatialPeriodicShockHalfPeriod : ℝ := 2

theorem spatialPeriodicShockHalfPeriod_def : spatialPeriodicShockHalfPeriod = 2 := rfl

/-- Uniform initial shock Mach number $M_0 = 1.2$ in Section 9.3 (`arXiv:2203.06857v1`). -/
@[expose]
def spatialPeriodicShockMach : ℝ := 1.2

theorem spatialPeriodicShockMach_def : spatialPeriodicShockMach = 1.2 := rfl

/-- Initial three-dimensional periodic smooth-pulse shock profile
$x_{3,0}(x_1, x_2) = \kappa \bigl(2 - \cos(\pi x_1 / a) - \cos(\pi x_2 / b)\bigr)$ with
$\kappa = 0.1$ and $a = b = 2$ (Equation (9.2) of `arXiv:2203.06857v1`). -/
@[expose]
def spatialPeriodicShockInitial (x₁ x₂ : ℝ) : ℝ :=
  spatialPeriodicShockKappa *
    (2 - cos (Real.pi * x₁ / spatialPeriodicShockHalfPeriod) -
      cos (Real.pi * x₂ / spatialPeriodicShockHalfPeriod))

theorem spatialPeriodicShockInitial_def (x₁ x₂ : ℝ) :
    spatialPeriodicShockInitial x₁ x₂ =
      spatialPeriodicShockKappa *
        (2 - cos (Real.pi * x₁ / spatialPeriodicShockHalfPeriod) -
          cos (Real.pi * x₂ / spatialPeriodicShockHalfPeriod)) := rfl

/-- Parametric initial shock surface $\Omega_0(x_1, x_2) = (x_1, x_2, x_{3,0}(x_1, x_2))
\in \mathbb{R}^3$ (Equation (9.2)). -/
@[expose]
def spatialPeriodicShockInitialSurface (x₁ x₂ : ℝ) : E3 :=
  vec3 x₁ x₂ (spatialPeriodicShockInitial x₁ x₂)

theorem spatialPeriodicShockInitialSurface_def (x₁ x₂ : ℝ) :
    spatialPeriodicShockInitialSurface x₁ x₂ =
      vec3 x₁ x₂ (spatialPeriodicShockInitial x₁ x₂) := rfl

/-- Periodicity with period $4 = 2a$ in the first coordinate $x_1$. -/
@[simp] theorem spatialPeriodicShockInitial_periodic_fst (x₁ x₂ : ℝ) :
    spatialPeriodicShockInitial (x₁ + 4) x₂ = spatialPeriodicShockInitial x₁ x₂ := by
  have harg : Real.pi * (x₁ + 4) / spatialPeriodicShockHalfPeriod =
      Real.pi * x₁ / spatialPeriodicShockHalfPeriod + 2 * Real.pi := by
    rw [spatialPeriodicShockHalfPeriod]; ring
  rw [spatialPeriodicShockInitial, spatialPeriodicShockInitial, harg, Real.cos_add_two_pi]

/-- Periodicity with period $4 = 2b$ in the second coordinate $x_2$. -/
@[simp] theorem spatialPeriodicShockInitial_periodic_snd (x₁ x₂ : ℝ) :
    spatialPeriodicShockInitial x₁ (x₂ + 4) = spatialPeriodicShockInitial x₁ x₂ := by
  have harg : Real.pi * (x₂ + 4) / spatialPeriodicShockHalfPeriod =
      Real.pi * x₂ / spatialPeriodicShockHalfPeriod + 2 * Real.pi := by
    rw [spatialPeriodicShockHalfPeriod]; ring
  rw [spatialPeriodicShockInitial, spatialPeriodicShockInitial, harg, Real.cos_add_two_pi]

/-- Even reflection symmetry in $x_1$ and $x_2$ of `spatialPeriodicShockInitial`. -/
@[simp] theorem spatialPeriodicShockInitial_neg_fst (x₁ x₂ : ℝ) :
    spatialPeriodicShockInitial (-x₁) x₂ = spatialPeriodicShockInitial x₁ x₂ := by
  have harg : Real.pi * (-x₁) / spatialPeriodicShockHalfPeriod =
      -(Real.pi * x₁ / spatialPeriodicShockHalfPeriod) := by ring
  rw [spatialPeriodicShockInitial, spatialPeriodicShockInitial, harg, Real.cos_neg]

@[simp] theorem spatialPeriodicShockInitial_neg_snd (x₁ x₂ : ℝ) :
    spatialPeriodicShockInitial x₁ (-x₂) = spatialPeriodicShockInitial x₁ x₂ := by
  have harg : Real.pi * (-x₂) / spatialPeriodicShockHalfPeriod =
      -(Real.pi * x₂ / spatialPeriodicShockHalfPeriod) := by ring
  rw [spatialPeriodicShockInitial, spatialPeriodicShockInitial, harg, Real.cos_neg]

/-- Amplitude bounds $0 \le x_{3,0}(x_1, x_2) \le 0.4$ for `spatialPeriodicShockInitial`. -/
theorem spatialPeriodicShockInitial_bounds (x₁ x₂ : ℝ) :
    0 ≤ spatialPeriodicShockInitial x₁ x₂ ∧ spatialPeriodicShockInitial x₁ x₂ ≤ 0.4 := by
  have hc1a : -1 ≤ cos (Real.pi * x₁ / spatialPeriodicShockHalfPeriod) := Real.neg_one_le_cos _
  have hc1b : cos (Real.pi * x₁ / spatialPeriodicShockHalfPeriod) ≤ 1 := Real.cos_le_one _
  have hc2a : -1 ≤ cos (Real.pi * x₂ / spatialPeriodicShockHalfPeriod) := Real.neg_one_le_cos _
  have hc2b : cos (Real.pi * x₂ / spatialPeriodicShockHalfPeriod) ≤ 1 := Real.cos_le_one _
  rw [spatialPeriodicShockInitial, spatialPeriodicShockKappa]
  exact ⟨by linarith, by linarith⟩

/-- Smoothness of `Function.uncurry spatialPeriodicShockInitial` on
$\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_spatialPeriodicShockInitial :
    ContDiff ℝ ∞ (Function.uncurry spatialPeriodicShockInitial) := by
  change ContDiff ℝ ∞ fun p : ℝ × ℝ ↦
    spatialPeriodicShockKappa *
      (2 - cos (Real.pi * p.1 / spatialPeriodicShockHalfPeriod) -
        cos (Real.pi * p.2 / spatialPeriodicShockHalfPeriod))
  fun_prop

end Papers.arxiv_2203_06857
