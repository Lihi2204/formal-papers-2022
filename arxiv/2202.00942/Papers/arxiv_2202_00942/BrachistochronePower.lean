module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kwok-Kun Kwong and Hojoo Lee,
"Length-minimizing level curves via calibrations", arXiv:2202.00942 (v2),
https://arxiv.org/abs/2202.00942. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2202_00942.CalibrationCriterion

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Astroid, Power-Metric, and Brachistochrone Calibrations

This module formalizes the astroid, power-metric, brachistochrone cycloid, and generalized
translation-invariant brachistochrone calibrations of Kwong and Lee (`arXiv:2202.00942v2`):

1. **Astroid length density in the open first quadrant**: on `firstQuadrant = (0, ∞) × (0, ∞)`,
   the level function `astroidLevelFn (x, y) = x^(2/3) + y^(2/3)` and calibration function
   `astroidCalibFn (x, y) = (3/4) (x^(4/3) - y^(4/3))` are smooth with orthogonal, nonvanishing
   gradients satisfying `‖∇ astroidCalibFn‖ = √(x^(2/3) + y^(2/3))`. Every regular (or simple)
   `C¹` astroid arc minimizes `astroidDensity`-weighted length, concretely witnessed by the
   parameterized astroid `astroidArc λ t = (λ^(3/2) cos³ t, λ^(3/2) sin³ t)` on `(0, π/2)`.
2. **Power-metric generalization**: using the auxiliary primitive `powerAux λ t = Ψ_λ(t)` on
   `(0, ∞)` (`ln t` for `λ = 1`, `(1 - λ)⁻¹ t^(1 - λ)` for `λ ≠ 1`), for all `r, q : ℝ` the pair
   `powerLevelFn r q (x, y) = Ψ_r(x) + Ψ_q(y)` and `powerCalibFn r q (x, y) = Ψ_{-r}(x) - Ψ_{-q}(y)`
   calibrates the conformal metric `(x^(2r) + y^(2q)) (dx² + dy²)` on `firstQuadrant`.
3. **Generalized brachistochrone calibration**: on any simply connected open planar domain `Ω`
   carrying a positive `C¹` speed profile `v(y)` with `1 - c² v(y)² > 0`, both exact differential
   equations `dg = dx + (c v(y) / √(1 - c² v(y)²)) dy` and
   `df = -c dx + (√(1 - c² v(y)²) / v(y)) dy` admit `C¹` potentials on `Ω`, and every regular (or
   simple) `C¹` level curve in `{g = 0}` minimizes `(1 / v(y))`-weighted arc length.
4. **Brachistochrone cycloid and vertical ray**: on the lower half-plane `{y < 0}` (vertical ray
   `x = x₀` when `c = 0`) and the strip `ℝ × (-2ρ, 0)` for `ρ > 0` (inverted cycloid when `c ≠ 0`),
   explicit `arccos`/`arcsin` potentials calibrate the density `1 / √(-y)`, witnessed by the
   regular half-cycloid `cycloidCurve ρ t = (ρ (t - sin t), -ρ (1 - cos t))` on `(0, π)` as both a
   weighted length minimizer and a parameterized Levi-Civita geodesic.

## Main declarations

* `firstQuadrant`, `astroidLevelFn`, `astroidCalibFn`, `astroidDensity`,
  `gradient_astroidLevelFn`, `gradient_astroidCalibFn`,
  `inner_gradient_astroidCalibFn_astroidLevelFn`, `norm_gradient_astroidCalibFn`,
  `weightedLength_astroid_le`, `astroidArc`, `isRegularC1CurveOn_astroidArc`,
  `astroidLevelFn_astroidArc`, `weightedLength_astroidArc_le`:
  astroid calibration and parameterized astroid minimizer on `(0, ∞) × (0, ∞)`.
* `powerAux`, `hasDerivAt_powerAux`, `contDiffOn_powerAux`, `powerLevelFn`, `powerCalibFn`,
  `powerDensity`, `gradient_powerLevelFn`, `gradient_powerCalibFn`,
  `inner_gradient_powerCalibFn_powerLevelFn`, `norm_gradient_powerCalibFn`,
  `weightedLength_powerMetric_le`:
  two-parameter power-metric calibration `(x^(2r) + y^(2q)) (dx² + dy²)`.
* `exists_generalizedBrachistochrone_solution`, `exists_generalizedBrachistochrone_calibration`,
  `weightedLength_le_of_generalizedBrachistochrone`,
  `weightedLength_le_of_generalizedBrachistochrone_injOn`,
  `pathELength_eq_riemannianEDist_of_generalizedBrachistochrone`:
  solvability and weighted length minimization for generalized brachistochrone densities `1 / v(y)`.
* `brachistochroneDensity`, `brachistochroneLowerHalfPlane`, `brachistochroneVerticalLevelFn`,
  `brachistochroneVerticalCalibFn`, `weightedLength_brachistochroneVertical_le`,
  `brachistochroneVerticalRay`, `brachistochroneStrip`, `brachistochroneLevelFn`,
  `brachistochroneCalibFn`, `weightedLength_brachistochrone_le`, `cycloidCurve`,
  `isRegularC1CurveOn_cycloidCurve`, `brachistochroneLevelFn_cycloidCurve`,
  `weightedLength_cycloidCurve_le`, `isGeodesicCurveOn_cycloidCurve`:
  classical brachistochrone vertical-ray and half-cycloid calibrations.

## Source correspondence

* `arXiv:2202.00942v2`, `\label{astroid}` (lines 131–154 of `main.tex`):
  `astroidLevelFn`, `astroidCalibFn`, `astroidDensity`, `weightedLength_astroid_le`,
  `weightedLength_astroidArc_le`.
* `arXiv:2202.00942v2`, power-metric generalization (lines 156–164 of `main.tex`):
  `powerAux`, `powerLevelFn`, `powerCalibFn`, `powerDensity`, `weightedLength_powerMetric_le`.
* `arXiv:2202.00942v2`, `\label{brachistochrone density}` (lines 166–216 of `main.tex`):
  `brachistochroneDensity`, `weightedLength_brachistochroneVertical_le`, `brachistochroneLevelFn`,
  `brachistochroneCalibFn`, `weightedLength_brachistochrone_le`, `weightedLength_cycloidCurve_le`,
  `isGeodesicCurveOn_cycloidCurve`.
* `arXiv:2202.00942v2`, `\label{symmetry}` (lines 220–260 of `main.tex`):
  `exists_generalizedBrachistochrone_solution`, `exists_generalizedBrachistochrone_calibration`,
  `weightedLength_le_of_generalizedBrachistochrone`.

-/

@[expose] public section

open Bundle Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2202_00942

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

private theorem hasDerivAt_congr_deriv {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x)
    (hab : a = b) : HasDerivAt f b x :=
  hab ▸ h

private theorem weightedLength_congr_mapsTo {Ω : Set E2} {w₁ w₂ : E2 → ℝ}
    (hw : ∀ p ∈ Ω, w₁ p = w₂ p) {X : ℝ → E2} {a b : ℝ} (hab : a ≤ b)
    (hmaps : MapsTo X (Icc a b) Ω) :
    weightedLength w₁ X a b = weightedLength w₂ X a b := by
  rw [weightedLength_def, weightedLength_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  rw [hw (X t) (hmaps ht)]

private theorem weightedLength_le_of_density_calibration {Ω : Set E2} (hΩ : IsOpen Ω)
    {w f g : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (horth : ∀ p ∈ Ω, inner ℝ (gradient f p) (gradient g p) = 0)
    (hnorm : ∀ p ∈ Ω, ‖gradient f p‖ = w p)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) (hg_pos : ∀ p ∈ Ω, 0 < ‖gradient g p‖)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn Ω Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = g (Xstar a))
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn Ω X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength w Xstar a b ≤ weightedLength w X c d := by
  have hXstar_c1 := isRegularC1CurveOn_iff.mp hXstar
  have hX_c1 := isC1CurveOn_iff.mp hX
  rw [weightedLength_congr_mapsTo (fun p hp ↦ (hnorm p hp).symm) hXstar_c1.1.le hXstar_c1.2.2.1,
    weightedLength_congr_mapsTo (fun p hp ↦ (hnorm p hp).symm) hX_c1.1 hX_c1.2.2]
  exact weightedLength_le_of_orthogonal_gradient hΩ hf hg horth hf_pos hg_pos hXstar hlevel
    hX hXc hXd

private theorem weightedLength_le_of_density_calibration_injOn {Ω : Set E2} (hΩ : IsOpen Ω)
    {w f g : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (horth : ∀ p ∈ Ω, inner ℝ (gradient f p) (gradient g p) = 0)
    (hnorm : ∀ p ∈ Ω, ‖gradient f p‖ = w p)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) (hg_pos : ∀ p ∈ Ω, 0 < ‖gradient g p‖)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsC1CurveOn Ω Xstar a b)
    (hinj : InjOn Xstar (Icc a b))
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = g (Xstar a))
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn Ω X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength w Xstar a b ≤ weightedLength w X c d := by
  have hXstar_c1 := isC1CurveOn_iff.mp hXstar
  have hX_c1 := isC1CurveOn_iff.mp hX
  rw [weightedLength_congr_mapsTo (fun p hp ↦ (hnorm p hp).symm) hXstar_c1.1 hXstar_c1.2.2,
    weightedLength_congr_mapsTo (fun p hp ↦ (hnorm p hp).symm) hX_c1.1 hX_c1.2.2]
  exact weightedLength_le_of_orthogonal_gradient_injOn hΩ hf hg horth hf_pos hg_pos hXstar hinj
    hlevel hX hXc hXd

private theorem rpow_two_eq_sq_of_pos {x r : ℝ} (hx : 0 < x) :
    (x ^ r) ^ 2 = x ^ (2 * r) := by
  rw [← Real.rpow_natCast (x ^ r) 2, ← Real.rpow_mul hx.le]
  congr 1; ring

/-! ### Part 1: Astroid Calibration in the First Quadrant -/

section Astroid

/-- The open first quadrant `(0, ∞) × (0, ∞)` in `EuclideanSpace ℝ (Fin 2)`. -/
def firstQuadrant : Set E2 := {p | 0 < p 0 ∧ 0 < p 1}

/-- Unfolding identity for `firstQuadrant`. -/
theorem firstQuadrant_def : firstQuadrant = {p : E2 | 0 < p 0 ∧ 0 < p 1} := rfl

@[simp, grind =] theorem mem_firstQuadrant {p : E2} :
    p ∈ firstQuadrant ↔ 0 < p 0 ∧ 0 < p 1 := Iff.rfl

/-- The open first quadrant `firstQuadrant` is an open subset of `ℝ²`. -/
theorem isOpen_firstQuadrant : IsOpen firstQuadrant :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

/-- Level-set function `g(x, y) = x^(2/3) + y^(2/3)` defining the astroid family in the first
quadrant. -/
def astroidLevelFn (p : E2) : ℝ := p 0 ^ ((2 : ℝ) / 3) + p 1 ^ ((2 : ℝ) / 3)

/-- Unfolding identity for `astroidLevelFn`. -/
theorem astroidLevelFn_def (p : E2) :
    astroidLevelFn p = p 0 ^ ((2 : ℝ) / 3) + p 1 ^ ((2 : ℝ) / 3) := rfl

@[simp, grind =] theorem astroidLevelFn_apply (p : E2) :
    astroidLevelFn p = p 0 ^ ((2 : ℝ) / 3) + p 1 ^ ((2 : ℝ) / 3) := rfl

/-- Calibration function `f(x, y) = (3/4) (x^(4/3) - y^(4/3))` orthogonal to `astroidLevelFn` on
the first quadrant. -/
def astroidCalibFn (p : E2) : ℝ :=
  (3 / 4 : ℝ) * (p 0 ^ ((4 : ℝ) / 3) - p 1 ^ ((4 : ℝ) / 3))

/-- Unfolding identity for `astroidCalibFn`. -/
theorem astroidCalibFn_def (p : E2) :
    astroidCalibFn p = (3 / 4 : ℝ) * (p 0 ^ ((4 : ℝ) / 3) - p 1 ^ ((4 : ℝ) / 3)) := rfl

@[simp, grind =] theorem astroidCalibFn_apply (p : E2) :
    astroidCalibFn p = (3 / 4 : ℝ) * (p 0 ^ ((4 : ℝ) / 3) - p 1 ^ ((4 : ℝ) / 3)) := rfl

/-- Astroid length density `√(x^(2/3) + y^(2/3))` on `ℝ²`. -/
def astroidDensity (p : E2) : ℝ := Real.sqrt (p 0 ^ ((2 : ℝ) / 3) + p 1 ^ ((2 : ℝ) / 3))

/-- Unfolding identity for `astroidDensity`. -/
theorem astroidDensity_def (p : E2) :
    astroidDensity p = Real.sqrt (p 0 ^ ((2 : ℝ) / 3) + p 1 ^ ((2 : ℝ) / 3)) := rfl

@[simp, grind =] theorem astroidDensity_apply (p : E2) :
    astroidDensity p = Real.sqrt (p 0 ^ ((2 : ℝ) / 3) + p 1 ^ ((2 : ℝ) / 3)) := rfl

/-- The astroid length density equals `√(astroidLevelFn p)`. -/
theorem astroidDensity_eq_sqrt_astroidLevelFn (p : E2) :
    astroidDensity p = Real.sqrt (astroidLevelFn p) := rfl

/-- Smoothness (`C^n` for every `n`, in particular `C¹`) of `astroidLevelFn` on `firstQuadrant`. -/
theorem contDiffOn_astroidLevelFn {n : ℕ∞ω} : ContDiffOn ℝ n astroidLevelFn firstQuadrant :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn (s := firstQuadrant))
    |>.rpow_const_of_ne fun _ hp ↦ hp.1.ne').add
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn (s := firstQuadrant))
      |>.rpow_const_of_ne fun _ hp ↦ hp.2.ne')

/-- Smoothness (`C^n` for every `n`, in particular `C¹`) of `astroidCalibFn` on `firstQuadrant`. -/
theorem contDiffOn_astroidCalibFn {n : ℕ∞ω} : ContDiffOn ℝ n astroidCalibFn firstQuadrant :=
  contDiffOn_const.mul
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn (s := firstQuadrant))
      |>.rpow_const_of_ne fun _ hp ↦ hp.1.ne').sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn (s := firstQuadrant))
        |>.rpow_const_of_ne fun _ hp ↦ hp.2.ne'))

/-- Exact Euclidean gradient of `astroidLevelFn` on `firstQuadrant`. -/
theorem gradient_astroidLevelFn {p : E2} (hp : p ∈ firstQuadrant) :
    gradient astroidLevelFn p =
      euclid2 ((2 / 3 : ℝ) * p 0 ^ (-(1 : ℝ) / 3)) ((2 / 3 : ℝ) * p 1 ^ (-(1 : ℝ) / 3)) := by
  have hexp : (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 := by ring
  have hx : HasDerivAt (fun x : ℝ ↦ x ^ ((2 : ℝ) / 3))
      ((2 / 3 : ℝ) * p 0 ^ (-(1 : ℝ) / 3)) (p 0) :=
    hasDerivAt_congr_deriv (Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl hp.1.ne'))
      (by rw [hexp])
  have hy : HasDerivAt (fun y : ℝ ↦ y ^ ((2 : ℝ) / 3))
      ((2 / 3 : ℝ) * p 1 ^ (-(1 : ℝ) / 3)) (p 1) :=
    hasDerivAt_congr_deriv (Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl hp.2.ne'))
      (by rw [hexp])
  exact gradient_add_sep hx hy

/-- Exact Euclidean gradient of `astroidCalibFn` on `firstQuadrant`. -/
theorem gradient_astroidCalibFn {p : E2} (hp : p ∈ firstQuadrant) :
    gradient astroidCalibFn p = euclid2 (p 0 ^ ((1 : ℝ) / 3)) (-(p 1 ^ ((1 : ℝ) / 3))) := by
  have heq : astroidCalibFn =
      fun q : E2 ↦ (3 / 4 : ℝ) * q 0 ^ ((4 : ℝ) / 3) + (-(3 / 4 : ℝ) * q 1 ^ ((4 : ℝ) / 3)) := by
    ext q; simp; ring
  have hexp : (4 : ℝ) / 3 - 1 = (1 : ℝ) / 3 := by ring
  have hx : HasDerivAt (fun x : ℝ ↦ (3 / 4 : ℝ) * x ^ ((4 : ℝ) / 3))
      (p 0 ^ ((1 : ℝ) / 3)) (p 0) :=
    hasDerivAt_congr_deriv
      ((Real.hasDerivAt_rpow_const (p := (4 : ℝ) / 3) (Or.inl hp.1.ne')).const_mul (3 / 4 : ℝ))
      (by rw [hexp]; ring)
  have hy : HasDerivAt (fun y : ℝ ↦ -(3 / 4 : ℝ) * y ^ ((4 : ℝ) / 3))
      (-(p 1 ^ ((1 : ℝ) / 3))) (p 1) :=
    hasDerivAt_congr_deriv
      ((Real.hasDerivAt_rpow_const (p := (4 : ℝ) / 3) (Or.inl hp.2.ne')).const_mul (-(3 / 4 : ℝ)))
      (by rw [hexp]; ring)
  rw [heq]; exact gradient_add_sep hx hy

/-- Orthogonality `⟪∇ astroidCalibFn, ∇ astroidLevelFn⟫ = 0` on `firstQuadrant`. -/
theorem inner_gradient_astroidCalibFn_astroidLevelFn {p : E2} (hp : p ∈ firstQuadrant) :
    inner ℝ (gradient astroidCalibFn p) (gradient astroidLevelFn p) = 0 := by
  rw [gradient_astroidCalibFn hp, gradient_astroidLevelFn hp, inner_euclid2]
  have hx : p 0 ^ ((1 : ℝ) / 3) * p 0 ^ (-(1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hp.1]; norm_num
  have hy : p 1 ^ ((1 : ℝ) / 3) * p 1 ^ (-(1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hp.2]; norm_num
  linear_combination (2 / 3 : ℝ) * hx - (2 / 3 : ℝ) * hy

/-- Norm identity `‖∇ astroidCalibFn (p)‖ = astroidDensity p` on `firstQuadrant`. -/
theorem norm_gradient_astroidCalibFn {p : E2} (hp : p ∈ firstQuadrant) :
    ‖gradient astroidCalibFn p‖ = astroidDensity p := by
  rw [gradient_astroidCalibFn hp, norm_euclid2, neg_sq, rpow_two_eq_sq_of_pos hp.1,
    rpow_two_eq_sq_of_pos hp.2, astroidDensity_def]
  norm_num

/-- Strict positivity of `astroidDensity` on `firstQuadrant`. -/
theorem astroidDensity_pos {p : E2} (hp : p ∈ firstQuadrant) : 0 < astroidDensity p :=
  Real.sqrt_pos.mpr (add_pos (Real.rpow_pos_of_pos hp.1 _) (Real.rpow_pos_of_pos hp.2 _))

/-- Strict positivity of `‖∇ astroidCalibFn‖` on `firstQuadrant`. -/
theorem norm_gradient_astroidCalibFn_pos {p : E2} (hp : p ∈ firstQuadrant) :
    0 < ‖gradient astroidCalibFn p‖ := by
  rw [norm_gradient_astroidCalibFn hp]; exact astroidDensity_pos hp

/-- Strict positivity of `‖∇ astroidLevelFn‖` on `firstQuadrant`. -/
theorem norm_gradient_astroidLevelFn_pos {p : E2} (hp : p ∈ firstQuadrant) :
    0 < ‖gradient astroidLevelFn p‖ := by
  rw [gradient_astroidLevelFn hp, norm_euclid2]
  have hx : 0 < (2 / 3 : ℝ) * p 0 ^ (-(1 : ℝ) / 3) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hp.1 _)
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (pow_pos hx 2) (sq_nonneg _))

/-- **Weighted length minimization for astroid level curves**: any regular `C¹` curve `Xstar` in
`firstQuadrant` lying in a level set `astroidLevelFn = lam` minimizes `astroidDensity`-weighted arc
length among all fixed-endpoint `C¹` curves in `firstQuadrant`. -/
theorem weightedLength_astroid_le {Xstar : ℝ → E2} {a b lam : ℝ}
    (hXstar : IsRegularC1CurveOn firstQuadrant Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, astroidLevelFn (Xstar t) = lam)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn firstQuadrant X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength astroidDensity Xstar a b ≤ weightedLength astroidDensity X c d :=
  weightedLength_le_of_density_calibration isOpen_firstQuadrant
    contDiffOn_astroidCalibFn contDiffOn_astroidLevelFn
    (fun _ hp ↦ inner_gradient_astroidCalibFn_astroidLevelFn hp)
    (fun _ hp ↦ norm_gradient_astroidCalibFn hp)
    (fun _ hp ↦ norm_gradient_astroidCalibFn_pos hp)
    (fun _ hp ↦ norm_gradient_astroidLevelFn_pos hp) hXstar
    (fun t ht ↦ (hlevel t ht).trans
      (hlevel a (left_mem_Icc.mpr (isRegularC1CurveOn_iff.mp hXstar).1.le)).symm)
    hX hXc hXd

/-- **Weighted length minimization for simple (injective) astroid level curves** in
`firstQuadrant`. -/
theorem weightedLength_astroid_le_injOn {Xstar : ℝ → E2} {a b lam : ℝ}
    (hXstar : IsC1CurveOn firstQuadrant Xstar a b) (hinj : InjOn Xstar (Icc a b))
    (hlevel : ∀ t ∈ Icc a b, astroidLevelFn (Xstar t) = lam)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn firstQuadrant X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength astroidDensity Xstar a b ≤ weightedLength astroidDensity X c d :=
  weightedLength_le_of_density_calibration_injOn isOpen_firstQuadrant
    contDiffOn_astroidCalibFn contDiffOn_astroidLevelFn
    (fun _ hp ↦ inner_gradient_astroidCalibFn_astroidLevelFn hp)
    (fun _ hp ↦ norm_gradient_astroidCalibFn hp)
    (fun _ hp ↦ norm_gradient_astroidCalibFn_pos hp)
    (fun _ hp ↦ norm_gradient_astroidLevelFn_pos hp) hXstar hinj
    (fun t ht ↦ (hlevel t ht).trans
      (hlevel a (left_mem_Icc.mpr (isC1CurveOn_iff.mp hXstar).1)).symm)
    hX hXc hXd

/-- **Intrinsic `riemannianEDist` realization for astroid level curves**: lifting a regular `C¹`
astroid level curve to the conformal Riemannian manifold associated with `astroidCalibFn` realizes
`Manifold.riemannianEDist` between its endpoints. -/
theorem pathELength_astroid_eq_riemannianEDist {Xstar : ℝ → E2} {a b lam : ℝ}
    (hXstar : IsRegularC1CurveOn firstQuadrant Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, astroidLevelFn (Xstar t) = lam) :
    let γ := liftToWithMetric
      (conformalGradMetric₀ isOpen_firstQuadrant contDiffOn_astroidCalibFn
        fun _ hp ↦ norm_gradient_astroidCalibFn_pos hp)
      Xstar (isRegularC1CurveOn_iff.mp hXstar).1.le (isRegularC1CurveOn_iff.mp hXstar).2.2.1
    Manifold.pathELength I2 γ a b = Manifold.riemannianEDist I2 (γ a) (γ b) :=
  pathELength_eq_riemannianEDist_conformalGradMetric₀ isOpen_firstQuadrant
    contDiffOn_astroidCalibFn contDiffOn_astroidLevelFn
    (fun _ hp ↦ inner_gradient_astroidCalibFn_astroidLevelFn hp)
    (fun _ hp ↦ norm_gradient_astroidCalibFn_pos hp)
    (fun _ hp ↦ norm_gradient_astroidLevelFn_pos hp) hXstar
    (fun t ht ↦ (hlevel t ht).trans
      (hlevel a (left_mem_Icc.mpr (isRegularC1CurveOn_iff.mp hXstar).1.le)).symm)

/-- Standard parameterization `(λ^(3/2) cos³ t, λ^(3/2) sin³ t)` of the astroid `x^(2/3) + y^(2/3) =
λ` in the first quadrant for `t ∈ (0, π/2)`. -/
def astroidArc (lam t : ℝ) : E2 :=
  euclid2 (lam ^ ((3 : ℝ) / 2) * Real.cos t ^ 3) (lam ^ ((3 : ℝ) / 2) * Real.sin t ^ 3)

/-- Unfolding identity for `astroidArc`. -/
theorem astroidArc_def (lam t : ℝ) :
    astroidArc lam t =
      euclid2 (lam ^ ((3 : ℝ) / 2) * Real.cos t ^ 3) (lam ^ ((3 : ℝ) / 2) * Real.sin t ^ 3) := rfl

@[simp, grind =] theorem astroidArc_zero (lam t : ℝ) :
    astroidArc lam t 0 = lam ^ ((3 : ℝ) / 2) * Real.cos t ^ 3 := rfl

@[simp, grind =] theorem astroidArc_one (lam t : ℝ) :
    astroidArc lam t 1 = lam ^ ((3 : ℝ) / 2) * Real.sin t ^ 3 := rfl

/-- For `0 ≤ lam` and `t ∈ [0, π/2]`, `astroidArc lam t` lies on the level curve
`astroidLevelFn = lam`. -/
theorem astroidLevelFn_astroidArc {lam t : ℝ} (hlam : 0 ≤ lam)
    (ht : t ∈ Icc 0 (Real.pi / 2)) :
    astroidLevelFn (astroidArc lam t) = lam := by
  have hcos : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
  have hsin : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [Real.pi_pos, ht.2])
  have hpow_lam : (lam ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = lam := by
    rw [← Real.rpow_mul hlam]; norm_num
  have hpow_three : ∀ {u : ℝ}, 0 ≤ u → (u ^ 3) ^ ((2 : ℝ) / 3) = u ^ 2 := fun {u} hu ↦ by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu, ← Real.rpow_natCast u 2]; norm_num
  rw [astroidLevelFn_def, astroidArc_zero, astroidArc_one,
    Real.mul_rpow (Real.rpow_nonneg hlam _) (pow_nonneg hcos 3),
    Real.mul_rpow (Real.rpow_nonneg hlam _) (pow_nonneg hsin 3),
    hpow_lam, hpow_three hcos, hpow_three hsin, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

/-- For `0 < lam` and `0 < a < b < π/2`, `astroidArc lam` is a regular `C¹` curve in
`firstQuadrant` on `[a, b]`. -/
theorem isRegularC1CurveOn_astroidArc {lam a b : ℝ} (hlam : 0 < lam)
    (ha : 0 < a) (hab : a < b) (hb : b < Real.pi / 2) :
    IsRegularC1CurveOn firstQuadrant (astroidArc lam) a b := by
  let c : ℝ := lam ^ ((3 : ℝ) / 2)
  have hc : 0 < c := Real.rpow_pos_of_pos hlam _
  let X' : ℝ → E2 := fun t ↦
    euclid2 (c * (3 * Real.cos t ^ 2 * (-Real.sin t))) (c * (3 * Real.sin t ^ 2 * Real.cos t))
  have hderiv : ∀ t : ℝ, HasDerivAt (astroidArc lam) (X' t) t := fun t ↦ by
    have hx : HasDerivAt (fun s ↦ c * Real.cos s ^ 3)
        (c * (3 * Real.cos t ^ 2 * (-Real.sin t))) t :=
      hasDerivAt_congr_deriv (((Real.hasDerivAt_cos t).pow 3).const_mul c) (by ring)
    have hy : HasDerivAt (fun s ↦ c * Real.sin s ^ 3)
        (c * (3 * Real.sin t ^ 2 * Real.cos t)) t :=
      hasDerivAt_congr_deriv (((Real.hasDerivAt_sin t).pow 3).const_mul c) (by ring)
    exact hasDerivAt_euclid2 hx hy
  have hcont : ContinuousOn X' (Icc a b) :=
    (contDiff_euclid2 (n := 1)
      (contDiff_const.mul ((contDiff_const.mul (Real.contDiff_cos.pow 2)).mul
        Real.contDiff_sin.neg))
      (contDiff_const.mul ((contDiff_const.mul (Real.contDiff_sin.pow 2)).mul
        Real.contDiff_cos))).continuous.continuousOn
  have hsc : ∀ t ∈ Icc a b, 0 < Real.cos t ∧ 0 < Real.sin t := fun t ht ↦
    ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ha, ht.1], ht.2.trans_lt hb⟩,
      Real.sin_pos_of_pos_of_lt_pi (ha.trans_le ht.1) (by linarith [Real.pi_pos, hb, ht.2])⟩
  have hmaps : MapsTo (astroidArc lam) (Icc a b) firstQuadrant := fun t ht ↦
    ⟨mul_pos hc (pow_pos (hsc t ht).1 3), mul_pos hc (pow_pos (hsc t ht).2 3)⟩
  refine isRegularC1CurveOn_of_hasDerivAt hab (fun t _ ↦ hderiv t) hcont hmaps fun t ht hzero ↦ ?_
  have hy_pos : 0 < c * (3 * Real.sin t ^ 2 * Real.cos t) :=
    mul_pos hc (mul_pos (mul_pos (by norm_num) (pow_pos (hsc t ht).2 2)) (hsc t ht).1)
  have hy_zero : c * (3 * Real.sin t ^ 2 * Real.cos t) = 0 := by
    simpa [X'] using congrArg (fun p : E2 ↦ p 1) hzero
  exact hy_pos.ne' hy_zero

/-- **Concrete astroid minimality**: for `0 < lam` and `0 < a < b < π/2`, the parameterized astroid
arc `astroidArc lam` on `[a, b]` minimizes `astroidDensity`-weighted arc length among all `C¹`
curves in `firstQuadrant` sharing its endpoints. -/
theorem weightedLength_astroidArc_le {lam a b : ℝ} (hlam : 0 < lam)
    (ha : 0 < a) (hab : a < b) (hb : b < Real.pi / 2)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn firstQuadrant X c d)
    (hXc : X c = astroidArc lam a) (hXd : X d = astroidArc lam b) :
    weightedLength astroidDensity (astroidArc lam) a b ≤
      weightedLength astroidDensity X c d :=
  weightedLength_astroid_le (isRegularC1CurveOn_astroidArc hlam ha hab hb)
    (fun _ ht ↦ astroidLevelFn_astroidArc hlam.le ⟨(ha.trans_le ht.1).le, (ht.2.trans_lt hb).le⟩)
    hX hXc hXd

end Astroid

/-! ### Part 2: Power-Metric Generalization in the First Quadrant -/

section PowerMetric

/-- Auxiliary primitive `Ψ_λ(t)` of `t^(-λ)` on `(0, ∞)`, equal to `ln t` when `λ = 1` and
`(1 - λ)⁻¹ t^(1 - λ)` when `λ ≠ 1`. -/
def powerAux (lam t : ℝ) : ℝ :=
  if lam = 1 then Real.log t else (1 - lam)⁻¹ * t ^ (1 - lam)

/-- Unfolding identity for `powerAux`. -/
theorem powerAux_def (lam t : ℝ) :
    powerAux lam t = if lam = 1 then Real.log t else (1 - lam)⁻¹ * t ^ (1 - lam) := rfl

@[simp, grind =] theorem powerAux_one (t : ℝ) : powerAux 1 t = Real.log t := by simp [powerAux_def]

/-- Evaluation of `powerAux lam t` when `lam ≠ 1`. -/
theorem powerAux_of_ne_one {lam : ℝ} (hlam : lam ≠ 1) (t : ℝ) :
    powerAux lam t = (1 - lam)⁻¹ * t ^ (1 - lam) := by simp [powerAux_def, hlam]

/-- For every `lam : ℝ` and `0 < t`, `powerAux lam` has derivative `t ^ (-lam)` at `t`. -/
theorem hasDerivAt_powerAux (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (powerAux lam) (t ^ (-lam)) t := by
  by_cases hlam : lam = 1
  · subst hlam
    have heq : powerAux 1 = Real.log := funext powerAux_one
    rw [heq, Real.rpow_neg_one]
    exact Real.hasDerivAt_log ht.ne'
  · have heq : powerAux lam = fun s ↦ (1 - lam)⁻¹ * s ^ (1 - lam) :=
      funext (powerAux_of_ne_one hlam)
    have hne : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
    rw [heq]
    refine hasDerivAt_congr_deriv
      ((Real.hasDerivAt_rpow_const (p := 1 - lam) (Or.inl ht.ne')).const_mul (1 - lam)⁻¹) ?_
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, sub_sub_cancel_left]

/-- Smoothness (`C^n` for every `n`, including `C^∞` and `C¹`) of `powerAux lam` on `(0, ∞)`. -/
theorem contDiffOn_powerAux (lam : ℝ) {n : ℕ∞ω} : ContDiffOn ℝ n (powerAux lam) (Ioi 0) := by
  by_cases hlam : lam = 1
  · subst hlam
    have heq : powerAux 1 = Real.log := funext powerAux_one
    rw [heq]
    exact contDiffOn_id.log fun _ ht ↦ (mem_Ioi.mp ht).ne'
  · have heq : powerAux lam = fun s ↦ (1 - lam)⁻¹ * s ^ (1 - lam) :=
      funext (powerAux_of_ne_one hlam)
    rw [heq]
    exact contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun _ ht ↦ (mem_Ioi.mp ht).ne')

/-- Separable level function `g(x, y) = Ψ_r(x) + Ψ_q(y)` for the power metric
`(x^(2r) + y^(2q)) (dx² + dy²)` on `firstQuadrant`. -/
def powerLevelFn (r q : ℝ) (z : E2) : ℝ := powerAux r (z 0) + powerAux q (z 1)

/-- Unfolding identity for `powerLevelFn`. -/
theorem powerLevelFn_def (r q : ℝ) (z : E2) :
    powerLevelFn r q z = powerAux r (z 0) + powerAux q (z 1) := rfl

@[simp, grind =] theorem powerLevelFn_apply (r q : ℝ) (z : E2) :
    powerLevelFn r q z = powerAux r (z 0) + powerAux q (z 1) := rfl

/-- Calibration function `f(x, y) = Ψ_{-r}(x) - Ψ_{-q}(y)` orthogonal to `powerLevelFn r q` on
`firstQuadrant`. -/
def powerCalibFn (r q : ℝ) (z : E2) : ℝ := powerAux (-r) (z 0) - powerAux (-q) (z 1)

/-- Unfolding identity for `powerCalibFn`. -/
theorem powerCalibFn_def (r q : ℝ) (z : E2) :
    powerCalibFn r q z = powerAux (-r) (z 0) - powerAux (-q) (z 1) := rfl

@[simp, grind =] theorem powerCalibFn_apply (r q : ℝ) (z : E2) :
    powerCalibFn r q z = powerAux (-r) (z 0) - powerAux (-q) (z 1) := rfl

/-- Power-metric length density `√(x^(2r) + y^(2q))` on `ℝ²`. -/
def powerDensity (r q : ℝ) (z : E2) : ℝ := Real.sqrt (z 0 ^ (2 * r) + z 1 ^ (2 * q))

/-- Unfolding identity for `powerDensity`. -/
theorem powerDensity_def (r q : ℝ) (z : E2) :
    powerDensity r q z = Real.sqrt (z 0 ^ (2 * r) + z 1 ^ (2 * q)) := rfl

@[simp, grind =] theorem powerDensity_apply (r q : ℝ) (z : E2) :
    powerDensity r q z = Real.sqrt (z 0 ^ (2 * r) + z 1 ^ (2 * q)) := rfl

/-- Smoothness (`C^n` for every `n`, in particular `C¹`) of `powerLevelFn r q` on
`firstQuadrant`. -/
theorem contDiffOn_powerLevelFn (r q : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (powerLevelFn r q) firstQuadrant :=
  ((contDiffOn_powerAux r).comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn (s := firstQuadrant))
    fun _ hz ↦ hz.1).add
    ((contDiffOn_powerAux q).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn (s := firstQuadrant))
      fun _ hz ↦ hz.2)

/-- Smoothness (`C^n` for every `n`, in particular `C¹`) of `powerCalibFn r q` on
`firstQuadrant`. -/
theorem contDiffOn_powerCalibFn (r q : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (powerCalibFn r q) firstQuadrant :=
  ((contDiffOn_powerAux (-r)).comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn (s := firstQuadrant))
    fun _ hz ↦ hz.1).sub
    ((contDiffOn_powerAux (-q)).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn (s := firstQuadrant))
      fun _ hz ↦ hz.2)

/-- Exact Euclidean gradient of `powerLevelFn r q` on `firstQuadrant`. -/
theorem gradient_powerLevelFn (r q : ℝ) {z : E2} (hz : z ∈ firstQuadrant) :
    gradient (powerLevelFn r q) z = euclid2 (z 0 ^ (-r)) (z 1 ^ (-q)) :=
  gradient_add_sep (hasDerivAt_powerAux r hz.1) (hasDerivAt_powerAux q hz.2)

/-- Exact Euclidean gradient of `powerCalibFn r q` on `firstQuadrant`. -/
theorem gradient_powerCalibFn (r q : ℝ) {z : E2} (hz : z ∈ firstQuadrant) :
    gradient (powerCalibFn r q) z = euclid2 (z 0 ^ r) (-(z 1 ^ q)) := by
  have heq : powerCalibFn r q = fun w : E2 ↦ powerAux (-r) (w 0) + (-1) * powerAux (-q) (w 1) := by
    ext w; simp; ring
  have hx := hasDerivAt_congr_deriv (hasDerivAt_powerAux (-r) hz.1) (by rw [neg_neg])
  have hy := hasDerivAt_congr_deriv ((hasDerivAt_powerAux (-q) hz.2).const_mul (-1))
    (by rw [neg_neg, neg_one_mul])
  rw [heq]; exact gradient_add_sep hx hy

/-- Orthogonality `⟪∇(powerCalibFn r q), ∇(powerLevelFn r q)⟫ = 0` on `firstQuadrant`. -/
theorem inner_gradient_powerCalibFn_powerLevelFn (r q : ℝ) {z : E2} (hz : z ∈ firstQuadrant) :
    inner ℝ (gradient (powerCalibFn r q) z) (gradient (powerLevelFn r q) z) = 0 := by
  rw [gradient_powerCalibFn r q hz, gradient_powerLevelFn r q hz, inner_euclid2]
  have hx : z 0 ^ r * z 0 ^ (-r) = 1 := by
    rw [← Real.rpow_add hz.1, add_neg_cancel, Real.rpow_zero]
  have hy : z 1 ^ q * z 1 ^ (-q) = 1 := by
    rw [← Real.rpow_add hz.2, add_neg_cancel, Real.rpow_zero]
  linear_combination hx - hy

/-- Norm identity `‖∇(powerCalibFn r q) z‖ = powerDensity r q z` on `firstQuadrant`. -/
theorem norm_gradient_powerCalibFn (r q : ℝ) {z : E2} (hz : z ∈ firstQuadrant) :
    ‖gradient (powerCalibFn r q) z‖ = powerDensity r q z := by
  rw [gradient_powerCalibFn r q hz, norm_euclid2, neg_sq, rpow_two_eq_sq_of_pos hz.1,
    rpow_two_eq_sq_of_pos hz.2, powerDensity_def]

/-- Strict positivity of `powerDensity r q` on `firstQuadrant`. -/
theorem powerDensity_pos (r q : ℝ) {z : E2} (hz : z ∈ firstQuadrant) :
    0 < powerDensity r q z :=
  Real.sqrt_pos.mpr (add_pos (Real.rpow_pos_of_pos hz.1 _) (Real.rpow_pos_of_pos hz.2 _))

/-- Strict positivity of `‖∇(powerCalibFn r q)‖` on `firstQuadrant`. -/
theorem norm_gradient_powerCalibFn_pos (r q : ℝ) {z : E2} (hz : z ∈ firstQuadrant) :
    0 < ‖gradient (powerCalibFn r q) z‖ := by
  rw [norm_gradient_powerCalibFn r q hz]; exact powerDensity_pos r q hz

/-- Strict positivity of `‖∇(powerLevelFn r q)‖` on `firstQuadrant`. -/
theorem norm_gradient_powerLevelFn_pos (r q : ℝ) {z : E2} (hz : z ∈ firstQuadrant) :
    0 < ‖gradient (powerLevelFn r q) z‖ := by
  rw [gradient_powerLevelFn r q hz, norm_euclid2]
  exact Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (pow_pos (Real.rpow_pos_of_pos hz.1 _) 2) (sq_nonneg _))

/-- **Weighted length minimization for power-metric level curves**: for all `r, q : ℝ`, any regular
`C¹` curve `Xstar` in `firstQuadrant` lying in a level set of `powerLevelFn r q` minimizes
`powerDensity r q`-weighted arc length among all fixed-endpoint `C¹` competitors in
`firstQuadrant`. -/
theorem weightedLength_powerMetric_le (r q : ℝ) {Xstar : ℝ → E2} {a b : ℝ}
    (hXstar : IsRegularC1CurveOn firstQuadrant Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, powerLevelFn r q (Xstar t) = powerLevelFn r q (Xstar a))
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn firstQuadrant X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength (powerDensity r q) Xstar a b ≤ weightedLength (powerDensity r q) X c d :=
  weightedLength_le_of_density_calibration isOpen_firstQuadrant
    (contDiffOn_powerCalibFn r q) (contDiffOn_powerLevelFn r q)
    (fun _ hz ↦ inner_gradient_powerCalibFn_powerLevelFn r q hz)
    (fun _ hz ↦ norm_gradient_powerCalibFn r q hz)
    (fun _ hz ↦ norm_gradient_powerCalibFn_pos r q hz)
    (fun _ hz ↦ norm_gradient_powerLevelFn_pos r q hz) hXstar hlevel hX hXc hXd

/-- **Weighted length minimization for simple (injective) power-metric level curves** in
`firstQuadrant`. -/
theorem weightedLength_powerMetric_le_injOn (r q : ℝ) {Xstar : ℝ → E2} {a b : ℝ}
    (hXstar : IsC1CurveOn firstQuadrant Xstar a b) (hinj : InjOn Xstar (Icc a b))
    (hlevel : ∀ t ∈ Icc a b, powerLevelFn r q (Xstar t) = powerLevelFn r q (Xstar a))
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn firstQuadrant X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength (powerDensity r q) Xstar a b ≤ weightedLength (powerDensity r q) X c d :=
  weightedLength_le_of_density_calibration_injOn isOpen_firstQuadrant
    (contDiffOn_powerCalibFn r q) (contDiffOn_powerLevelFn r q)
    (fun _ hz ↦ inner_gradient_powerCalibFn_powerLevelFn r q hz)
    (fun _ hz ↦ norm_gradient_powerCalibFn r q hz)
    (fun _ hz ↦ norm_gradient_powerCalibFn_pos r q hz)
    (fun _ hz ↦ norm_gradient_powerLevelFn_pos r q hz) hXstar hinj hlevel hX hXc hXd

/-- **Intrinsic `riemannianEDist` realization for power-metric level curves**: lifting a regular
`C¹` level curve of `powerLevelFn r q` to the conformal Riemannian manifold associated with
`powerCalibFn r q` realizes `Manifold.riemannianEDist` between its endpoints. -/
theorem pathELength_powerMetric_eq_riemannianEDist (r q : ℝ) {Xstar : ℝ → E2} {a b : ℝ}
    (hXstar : IsRegularC1CurveOn firstQuadrant Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, powerLevelFn r q (Xstar t) = powerLevelFn r q (Xstar a)) :
    let γ := liftToWithMetric
      (conformalGradMetric₀ isOpen_firstQuadrant (contDiffOn_powerCalibFn r q)
        fun _ hz ↦ norm_gradient_powerCalibFn_pos r q hz)
      Xstar (isRegularC1CurveOn_iff.mp hXstar).1.le (isRegularC1CurveOn_iff.mp hXstar).2.2.1
    Manifold.pathELength I2 γ a b = Manifold.riemannianEDist I2 (γ a) (γ b) :=
  pathELength_eq_riemannianEDist_conformalGradMetric₀ isOpen_firstQuadrant
    (contDiffOn_powerCalibFn r q) (contDiffOn_powerLevelFn r q)
    (fun _ hz ↦ inner_gradient_powerCalibFn_powerLevelFn r q hz)
    (fun _ hz ↦ norm_gradient_powerCalibFn_pos r q hz)
    (fun _ hz ↦ norm_gradient_powerLevelFn_pos r q hz) hXstar hlevel

end PowerMetric

/-! ### Part 3: Generalized Brachistochrone Calibration via Translation Symmetry -/

section GeneralizedBrachistochrone

private theorem isOpen_image_proj1 {Ω : Set E2} (hΩ : IsOpen Ω) :
    IsOpen ((fun p : E2 ↦ p 1) '' Ω) := by
  rw [Metric.isOpen_iff]
  rintro y ⟨p, hp, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ p hp
  refine ⟨r, hr, fun z hz ↦ ⟨euclid2 (p 0) z, hball ?_, euclid2_one (p 0) z⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hnorm : ‖euclid2 (p 0) z - p‖ = |z - p 1| := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_coords]
    have h0 : (euclid2 (p 0) z - p) 0 = 0 := sub_self (p 0)
    have h1 : (euclid2 (p 0) z - p) 1 = z - p 1 := rfl
    rw [h0, h1, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  rwa [hnorm, ← Real.dist_eq]

private theorem exists_c2_potential_const_sep {Ω : Set E2} (hΩ : IsOpen Ω)
    [SimplyConnectedSpace Ω] (a : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ ((fun p : E2 ↦ p 1) '' Ω)) :
    ∃ G : E2 → ℝ, ContDiffOn ℝ 2 G Ω ∧ ∀ p ∈ Ω, gradient G p = euclid2 a (ψ (p 1)) := by
  let J : Set ℝ := (fun p : E2 ↦ p 1) '' Ω
  have hconn : IsConnected Ω := isConnected_iff_connectedSpace.mpr inferInstance
  have hJ_open : IsOpen J := isOpen_image_proj1 hΩ
  have hJ_ord : OrdConnected J :=
    (hconn.2.image _
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousOn).ordConnected
  obtain ⟨y₀, hy₀⟩ := hconn.1.image (fun p : E2 ↦ p 1)
  let F : ℝ → ℝ := fun y ↦ ∫ t in y₀..y, ψ t
  have hψ_cont : ContinuousOn ψ J := hψ.continuousOn
  have hF_deriv : ∀ y ∈ J, HasDerivAt F (ψ y) y := fun y hy ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hψ_cont.mono (hJ_ord.uIcc_subset hy₀ hy)).intervalIntegrable)
      (hψ_cont.stronglyMeasurableAtFilter hJ_open y hy)
      ((hψ_cont y hy).continuousAt (hJ_open.mem_nhds hy))
  have hF_c2 : ContDiffOn ℝ 2 F J := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hJ_open]
    exact ⟨fun y hy ↦ (hF_deriv y hy).differentiableAt.differentiableWithinAt,
      by simp, hψ.congr fun y hy ↦ (hF_deriv y hy).deriv⟩
  refine ⟨fun p ↦ a * p 0 + F (p 1), ?_, fun p hp ↦ ?_⟩
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).contDiffOn.add
      (hF_c2.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
        (mapsTo_image _ Ω))
  · exact gradient_add_sep
      (hasDerivAt_congr_deriv ((hasDerivAt_id (p 0)).const_mul a) (mul_one a))
      (hF_deriv (p 1) ⟨p, hp, rfl⟩)

private theorem hc_bound_of_mem_image {Ω : Set E2} {v : ℝ → ℝ} {c : ℝ}
    (hc_bound : ∀ p ∈ Ω, 0 < 1 - c ^ 2 * v (p 1) ^ 2) {y : ℝ}
    (hy : y ∈ (fun p : E2 ↦ p 1) '' Ω) : 0 < 1 - c ^ 2 * v y ^ 2 := by
  obtain ⟨p, hp, rfl⟩ := hy; exact hc_bound p hp

private theorem hv_pos_of_mem_image {Ω : Set E2} {v : ℝ → ℝ}
    (hv_pos : ∀ p ∈ Ω, 0 < v (p 1)) {y : ℝ}
    (hy : y ∈ (fun p : E2 ↦ p 1) '' Ω) : 0 < v y := by
  obtain ⟨p, hp, rfl⟩ := hy; exact hv_pos p hp

/-- **Solvability of the generalized brachistochrone first-integral equation**: on any simply
connected open planar domain `Ω` with a `C¹` function `v` on the `y`-projection of `Ω` satisfying
`1 - c² v(y)² > 0`, the exact differential equation `dg = dx + (c v(y) / √(1 - c² v(y)²)) dy`
admits a `C¹` solution `g : ℝ² → ℝ` on `Ω`. -/
theorem exists_generalizedBrachistochrone_solution {Ω : Set E2} (hΩ : IsOpen Ω)
    [SimplyConnectedSpace Ω] {v : ℝ → ℝ} (c : ℝ)
    (hv : ContDiffOn ℝ 1 v ((fun p : E2 ↦ p 1) '' Ω))
    (hc_bound : ∀ p ∈ Ω, 0 < 1 - c ^ 2 * v (p 1) ^ 2) :
    ∃ g : E2 → ℝ, ContDiffOn ℝ 1 g Ω ∧
      ∀ p ∈ Ω,
        gradient g p = euclid2 1 (c * v (p 1) / Real.sqrt (1 - c ^ 2 * v (p 1) ^ 2)) := by
  have hrad : ContDiffOn ℝ 1 (fun y ↦ Real.sqrt (1 - c ^ 2 * v y ^ 2))
      ((fun p : E2 ↦ p 1) '' Ω) :=
    (contDiffOn_const.sub (contDiffOn_const.mul (hv.pow 2))).sqrt
      fun _ hy ↦ (hc_bound_of_mem_image hc_bound hy).ne'
  have hψ : ContDiffOn ℝ 1 (fun y ↦ c * v y / Real.sqrt (1 - c ^ 2 * v y ^ 2))
      ((fun p : E2 ↦ p 1) '' Ω) :=
    (contDiffOn_const.mul hv).div hrad
      fun _ hy ↦ (Real.sqrt_pos.mpr (hc_bound_of_mem_image hc_bound hy)).ne'
  obtain ⟨g, hg2, hgrad⟩ := exists_c2_potential_const_sep hΩ 1 hψ
  exact ⟨g, hg2.of_le one_le_two, hgrad⟩

/-- **Solvability of the generalized brachistochrone calibration equation**: on any simply
connected open planar domain `Ω` with a positive `C¹` speed profile `v(y)` satisfying
`1 - c² v(y)² > 0`, the exact differential equation `df = -c dx + (√(1 - c² v(y)²) / v(y)) dy`
admits a `C¹` calibration solution `f : ℝ² → ℝ` on `Ω`. -/
theorem exists_generalizedBrachistochrone_calibration {Ω : Set E2} (hΩ : IsOpen Ω)
    [SimplyConnectedSpace Ω] {v : ℝ → ℝ} (c : ℝ)
    (hv : ContDiffOn ℝ 1 v ((fun p : E2 ↦ p 1) '' Ω))
    (hv_pos : ∀ p ∈ Ω, 0 < v (p 1))
    (hc_bound : ∀ p ∈ Ω, 0 < 1 - c ^ 2 * v (p 1) ^ 2) :
    ∃ f : E2 → ℝ, ContDiffOn ℝ 1 f Ω ∧
      ∀ p ∈ Ω,
        gradient f p = euclid2 (-c) (Real.sqrt (1 - c ^ 2 * v (p 1) ^ 2) / v (p 1)) := by
  have hrad : ContDiffOn ℝ 1 (fun y ↦ Real.sqrt (1 - c ^ 2 * v y ^ 2))
      ((fun p : E2 ↦ p 1) '' Ω) :=
    (contDiffOn_const.sub (contDiffOn_const.mul (hv.pow 2))).sqrt
      fun _ hy ↦ (hc_bound_of_mem_image hc_bound hy).ne'
  have hψ : ContDiffOn ℝ 1 (fun y ↦ Real.sqrt (1 - c ^ 2 * v y ^ 2) / v y)
      ((fun p : E2 ↦ p 1) '' Ω) :=
    hrad.div hv fun _ hy ↦ (hv_pos_of_mem_image hv_pos hy).ne'
  obtain ⟨f, hf2, hgrad⟩ := exists_c2_potential_const_sep hΩ (-c) hψ
  exact ⟨f, hf2.of_le one_le_two, hgrad⟩

/-- Any generalized brachistochrone calibration `f` solving
`∇f = (-c, √(1 - c² v(y)²) / v(y))` has gradient norm `1 / v(y)` on `Ω`. -/
theorem norm_gradient_of_generalizedBrachistochrone_calibration {Ω : Set E2}
    {v : ℝ → ℝ} {c : ℝ} {f : E2 → ℝ}
    (hv_pos : ∀ p ∈ Ω, 0 < v (p 1))
    (hc_bound : ∀ p ∈ Ω, 0 < 1 - c ^ 2 * v (p 1) ^ 2)
    (hf_grad : ∀ p ∈ Ω,
      gradient f p = euclid2 (-c) (Real.sqrt (1 - c ^ 2 * v (p 1) ^ 2) / v (p 1)))
    {p : E2} (hp : p ∈ Ω) :
    ‖gradient f p‖ = 1 / v (p 1) := by
  have hv_p : 0 < v (p 1) := hv_pos p hp
  have hv_ne : v (p 1) ≠ 0 := hv_p.ne'
  have hsq : (-c) ^ 2 + (Real.sqrt (1 - c ^ 2 * v (p 1) ^ 2) / v (p 1)) ^ 2 =
      (1 / v (p 1)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (hc_bound p hp).le]; field_simp [hv_ne]; ring
  rw [hf_grad p hp, norm_euclid2, hsq, Real.sqrt_sq (one_div_pos.mpr hv_p).le]

/-- Strict positivity of `‖∇f‖` for any generalized brachistochrone calibration `f` on `Ω`. -/
theorem norm_gradient_pos_of_generalizedBrachistochrone_calibration {Ω : Set E2}
    {v : ℝ → ℝ} {c : ℝ} {f : E2 → ℝ}
    (hv_pos : ∀ p ∈ Ω, 0 < v (p 1))
    (hc_bound : ∀ p ∈ Ω, 0 < 1 - c ^ 2 * v (p 1) ^ 2)
    (hf_grad : ∀ p ∈ Ω,
      gradient f p = euclid2 (-c) (Real.sqrt (1 - c ^ 2 * v (p 1) ^ 2) / v (p 1)))
    {p : E2} (hp : p ∈ Ω) :
    0 < ‖gradient f p‖ := by
  rw [norm_gradient_of_generalizedBrachistochrone_calibration hv_pos hc_bound hf_grad hp]
  exact one_div_pos.mpr (hv_pos p hp)

private theorem generalizedBrachistochrone_orth_and_pos {Ω : Set E2}
    {v : ℝ → ℝ} {c : ℝ} {f g : E2 → ℝ}
    (hv_pos : ∀ p ∈ Ω, 0 < v (p 1))
    (hc_bound : ∀ p ∈ Ω, 0 < 1 - c ^ 2 * v (p 1) ^ 2)
    (hf_grad : ∀ p ∈ Ω,
      gradient f p = euclid2 (-c) (Real.sqrt (1 - c ^ 2 * v (p 1) ^ 2) / v (p 1)))
    (hg_grad : ∀ p ∈ Ω,
      gradient g p = euclid2 1 (c * v (p 1) / Real.sqrt (1 - c ^ 2 * v (p 1) ^ 2))) :
    (∀ p ∈ Ω, inner ℝ (gradient f p) (gradient g p) = 0) ∧
      (∀ p ∈ Ω, 0 < ‖gradient g p‖) := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hv_ne : v (p 1) ≠ 0 := (hv_pos p hp).ne'
    have hs_ne : Real.sqrt (1 - c ^ 2 * v (p 1) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (hc_bound p hp)).ne'
    rw [hf_grad p hp, hg_grad p hp, inner_euclid2]; field_simp [hv_ne, hs_ne]; ring
  · rw [hg_grad p hp, norm_euclid2]; exact Real.sqrt_pos.mpr (by positivity)

/-- **Generalized brachistochrone weighted length minimization**: on a simply connected open planar
domain `Ω` with a positive `C¹` speed profile `v(y)` satisfying `1 - c² v(y)² > 0`, if `g` is a `C¹`
solution of `∇g(x, y) = (1, c v(y) / √(1 - c² v(y)²))` on `Ω`, then every regular `C¹` curve
`Xstar` in `{p ∈ Ω | g p = 0}` minimizes `(1 / v(y))`-weighted arc length among all fixed-endpoint
`C¹` competitors in `Ω`. -/
theorem weightedLength_le_of_generalizedBrachistochrone {Ω : Set E2} (hΩ : IsOpen Ω)
    [SimplyConnectedSpace Ω] {v : ℝ → ℝ} {c : ℝ}
    (hv : ContDiffOn ℝ 1 v ((fun p : E2 ↦ p 1) '' Ω))
    (hv_pos : ∀ p ∈ Ω, 0 < v (p 1))
    (hc_bound : ∀ p ∈ Ω, 0 < 1 - c ^ 2 * v (p 1) ^ 2)
    {g : E2 → ℝ} (hg : ContDiffOn ℝ 1 g Ω)
    (hg_grad : ∀ p ∈ Ω,
      gradient g p = euclid2 1 (c * v (p 1) / Real.sqrt (1 - c ^ 2 * v (p 1) ^ 2)))
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn Ω Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = 0)
    {X : ℝ → E2} {c₁ d₁ : ℝ} (hX : IsC1CurveOn Ω X c₁ d₁)
    (hXc : X c₁ = Xstar a) (hXd : X d₁ = Xstar b) :
    weightedLength (fun p ↦ 1 / v (p 1)) Xstar a b ≤
      weightedLength (fun p ↦ 1 / v (p 1)) X c₁ d₁ := by
  obtain ⟨f, hf, hf_grad⟩ := exists_generalizedBrachistochrone_calibration hΩ c hv hv_pos hc_bound
  obtain ⟨horth, hg_pos⟩ :=
    generalizedBrachistochrone_orth_and_pos hv_pos hc_bound hf_grad hg_grad
  exact weightedLength_le_of_density_calibration hΩ hf hg horth
    (fun _ hp ↦ norm_gradient_of_generalizedBrachistochrone_calibration hv_pos hc_bound hf_grad hp)
    (fun _ hp ↦
      norm_gradient_pos_of_generalizedBrachistochrone_calibration hv_pos hc_bound hf_grad hp)
    hg_pos hXstar
    (fun t ht ↦ (hlevel t ht).trans
      (hlevel a (left_mem_Icc.mpr (isRegularC1CurveOn_iff.mp hXstar).1.le)).symm)
    hX hXc hXd

/-- **Generalized brachistochrone weighted length minimization for simple (injective) `C¹` level
curves** in `{p ∈ Ω | g p = 0}`. -/
theorem weightedLength_le_of_generalizedBrachistochrone_injOn {Ω : Set E2} (hΩ : IsOpen Ω)
    [SimplyConnectedSpace Ω] {v : ℝ → ℝ} {c : ℝ}
    (hv : ContDiffOn ℝ 1 v ((fun p : E2 ↦ p 1) '' Ω))
    (hv_pos : ∀ p ∈ Ω, 0 < v (p 1))
    (hc_bound : ∀ p ∈ Ω, 0 < 1 - c ^ 2 * v (p 1) ^ 2)
    {g : E2 → ℝ} (hg : ContDiffOn ℝ 1 g Ω)
    (hg_grad : ∀ p ∈ Ω,
      gradient g p = euclid2 1 (c * v (p 1) / Real.sqrt (1 - c ^ 2 * v (p 1) ^ 2)))
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsC1CurveOn Ω Xstar a b)
    (hinj : InjOn Xstar (Icc a b))
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = 0)
    {X : ℝ → E2} {c₁ d₁ : ℝ} (hX : IsC1CurveOn Ω X c₁ d₁)
    (hXc : X c₁ = Xstar a) (hXd : X d₁ = Xstar b) :
    weightedLength (fun p ↦ 1 / v (p 1)) Xstar a b ≤
      weightedLength (fun p ↦ 1 / v (p 1)) X c₁ d₁ := by
  obtain ⟨f, hf, hf_grad⟩ := exists_generalizedBrachistochrone_calibration hΩ c hv hv_pos hc_bound
  obtain ⟨horth, hg_pos⟩ :=
    generalizedBrachistochrone_orth_and_pos hv_pos hc_bound hf_grad hg_grad
  exact weightedLength_le_of_density_calibration_injOn hΩ hf hg horth
    (fun _ hp ↦ norm_gradient_of_generalizedBrachistochrone_calibration hv_pos hc_bound hf_grad hp)
    (fun _ hp ↦
      norm_gradient_pos_of_generalizedBrachistochrone_calibration hv_pos hc_bound hf_grad hp)
    hg_pos hXstar hinj
    (fun t ht ↦ (hlevel t ht).trans
      (hlevel a (left_mem_Icc.mpr (isC1CurveOn_iff.mp hXstar).1)).symm)
    hX hXc hXd

/-- **Conformal `riemannianEDist` realization for generalized brachistochrone level curves**: for
any calibration potential `f` solving `∇f = (-c, √(1 - c² v(y)²) / v(y))` (guaranteed to exist by
`exists_generalizedBrachistochrone_calibration`), every regular `C¹` curve in `{p ∈ Ω | g p = 0}`
realizes `Manifold.riemannianEDist` in the conformal metric `(1 / v(y)²) (dx² + dy²)`. -/
theorem pathELength_eq_riemannianEDist_of_generalizedBrachistochrone {Ω : Set E2} (hΩ : IsOpen Ω)
    {v : ℝ → ℝ} {c : ℝ}
    (hv_pos : ∀ p ∈ Ω, 0 < v (p 1))
    (hc_bound : ∀ p ∈ Ω, 0 < 1 - c ^ 2 * v (p 1) ^ 2)
    {f g : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (hf_grad : ∀ p ∈ Ω,
      gradient f p = euclid2 (-c) (Real.sqrt (1 - c ^ 2 * v (p 1) ^ 2) / v (p 1)))
    (hg_grad : ∀ p ∈ Ω,
      gradient g p = euclid2 1 (c * v (p 1) / Real.sqrt (1 - c ^ 2 * v (p 1) ^ 2)))
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn Ω Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = 0) :
    let γ := liftToWithMetric
      (conformalGradMetric₀ hΩ hf fun _ hp ↦
        norm_gradient_pos_of_generalizedBrachistochrone_calibration hv_pos hc_bound hf_grad hp)
      Xstar (isRegularC1CurveOn_iff.mp hXstar).1.le (isRegularC1CurveOn_iff.mp hXstar).2.2.1
    Manifold.pathELength I2 γ a b = Manifold.riemannianEDist I2 (γ a) (γ b) := by
  obtain ⟨horth, hg_pos⟩ :=
    generalizedBrachistochrone_orth_and_pos hv_pos hc_bound hf_grad hg_grad
  exact pathELength_eq_riemannianEDist_conformalGradMetric₀ hΩ hf hg horth
    (fun _ hp ↦
      norm_gradient_pos_of_generalizedBrachistochrone_calibration hv_pos hc_bound hf_grad hp)
    hg_pos hXstar fun t ht ↦ (hlevel t ht).trans
      (hlevel a (left_mem_Icc.mpr (isRegularC1CurveOn_iff.mp hXstar).1.le)).symm

end GeneralizedBrachistochrone

/-! ### Part 4: Brachistochrone Vertical Ray and Half-Cycloid Calibrations -/

section Brachistochrone

/-- Classical brachistochrone length density `1 / √(-y)` on the lower half-plane `{y < 0}`. -/
def brachistochroneDensity (p : E2) : ℝ := 1 / Real.sqrt (-p 1)

/-- Unfolding identity for `brachistochroneDensity`. -/
theorem brachistochroneDensity_def (p : E2) : brachistochroneDensity p = 1 / Real.sqrt (-p 1) := rfl

@[simp, grind =] theorem brachistochroneDensity_apply (p : E2) :
    brachistochroneDensity p = 1 / Real.sqrt (-p 1) := rfl

/-- Strict positivity of `brachistochroneDensity p` whenever `p 1 < 0`. -/
theorem brachistochroneDensity_pos_of_neg {p : E2} (hp : p 1 < 0) :
    0 < brachistochroneDensity p :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hp))

/-- The open lower half-plane `{p ∈ ℝ² | p 1 < 0}` where the brachistochrone density `1 / √(-y)`
is smooth and positive. -/
def brachistochroneLowerHalfPlane : Set E2 := {p | p 1 < 0}

/-- Unfolding identity for `brachistochroneLowerHalfPlane`. -/
theorem brachistochroneLowerHalfPlane_def :
    brachistochroneLowerHalfPlane = {p : E2 | p 1 < 0} := rfl

@[simp, grind =] theorem mem_brachistochroneLowerHalfPlane {p : E2} :
    p ∈ brachistochroneLowerHalfPlane ↔ p 1 < 0 := Iff.rfl

/-- Openness of `brachistochroneLowerHalfPlane`. -/
theorem isOpen_brachistochroneLowerHalfPlane : IsOpen brachistochroneLowerHalfPlane :=
  isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const

/-- Vertical-line level function `g(x, y) = x - x₀` for the `c = 0` brachistochrone ray. -/
def brachistochroneVerticalLevelFn (x₀ : ℝ) (p : E2) : ℝ := p 0 - x₀

/-- Unfolding identity for `brachistochroneVerticalLevelFn`. -/
theorem brachistochroneVerticalLevelFn_def (x₀ : ℝ) (p : E2) :
    brachistochroneVerticalLevelFn x₀ p = p 0 - x₀ := rfl

@[simp, grind =] theorem brachistochroneVerticalLevelFn_apply (x₀ : ℝ) (p : E2) :
    brachistochroneVerticalLevelFn x₀ p = p 0 - x₀ := rfl

/-- Calibration function `f(x, y) = -2 √(-y)` for vertical brachistochrone rays in `{y < 0}`. -/
def brachistochroneVerticalCalibFn (p : E2) : ℝ := -2 * Real.sqrt (-p 1)

/-- Unfolding identity for `brachistochroneVerticalCalibFn`. -/
theorem brachistochroneVerticalCalibFn_def (p : E2) :
    brachistochroneVerticalCalibFn p = -2 * Real.sqrt (-p 1) := rfl

@[simp, grind =] theorem brachistochroneVerticalCalibFn_apply (p : E2) :
    brachistochroneVerticalCalibFn p = -2 * Real.sqrt (-p 1) := rfl

/-- Smoothness (`C^n` for every `n`) of `brachistochroneVerticalLevelFn x₀` on
`brachistochroneLowerHalfPlane`. -/
theorem contDiffOn_brachistochroneVerticalLevelFn (x₀ : ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (brachistochroneVerticalLevelFn x₀) brachistochroneLowerHalfPlane :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.sub contDiffOn_const

/-- Smoothness (`C^n` for every `n`) of `brachistochroneVerticalCalibFn` on
`brachistochroneLowerHalfPlane`. -/
theorem contDiffOn_brachistochroneVerticalCalibFn {n : ℕ∞ω} :
    ContDiffOn ℝ n brachistochroneVerticalCalibFn brachistochroneLowerHalfPlane :=
  contDiffOn_const.mul
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg.contDiffOn
      (s := brachistochroneLowerHalfPlane)).sqrt fun _ hp ↦ (neg_pos.mpr hp).ne')

/-- Exact gradient `(1, 0)` of `brachistochroneVerticalLevelFn x₀`. -/
theorem gradient_brachistochroneVerticalLevelFn (x₀ : ℝ) (p : E2) :
    gradient (brachistochroneVerticalLevelFn x₀) p = euclid2 1 0 := by
  have heq : brachistochroneVerticalLevelFn x₀ = fun q : E2 ↦ (q 0 - x₀) + 0 := by ext q; simp
  rw [heq]; exact gradient_add_sep ((hasDerivAt_id (p 0)).sub_const x₀) (hasDerivAt_const (p 1) 0)

/-- Exact gradient `(0, 1 / √(-y))` of `brachistochroneVerticalCalibFn` on `{y < 0}`. -/
theorem gradient_brachistochroneVerticalCalibFn {p : E2} (hp : p ∈ brachistochroneLowerHalfPlane) :
    gradient brachistochroneVerticalCalibFn p = euclid2 0 (brachistochroneDensity p) := by
  have heq : brachistochroneVerticalCalibFn = fun q : E2 ↦ 0 + (-2 * Real.sqrt (-q 1)) := by
    ext q; simp
  have hs_ne : Real.sqrt (-p 1) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hp)).ne'
  have hy : HasDerivAt (fun y : ℝ ↦ -2 * Real.sqrt (-y)) (1 / Real.sqrt (-p 1)) (p 1) :=
    hasDerivAt_congr_deriv
      ((((hasDerivAt_id (p 1)).fun_neg).sqrt (neg_pos.mpr hp).ne').const_mul (-2)) (by
        change (-2) * (-1 / (2 * Real.sqrt (-p 1))) = 1 / Real.sqrt (-p 1)
        field_simp [hs_ne])
  rw [heq, brachistochroneDensity_def]; exact gradient_add_sep (hasDerivAt_const (p 0) 0) hy

/-- Orthogonality of `∇ brachistochroneVerticalCalibFn` and `∇(brachistochroneVerticalLevelFn x₀)`
on `brachistochroneLowerHalfPlane`. -/
theorem inner_gradient_brachistochroneVerticalCalibFn_levelFn (x₀ : ℝ) {p : E2}
    (hp : p ∈ brachistochroneLowerHalfPlane) :
    inner ℝ (gradient brachistochroneVerticalCalibFn p)
      (gradient (brachistochroneVerticalLevelFn x₀) p) = 0 := by
  rw [gradient_brachistochroneVerticalCalibFn hp, gradient_brachistochroneVerticalLevelFn,
    inner_euclid2]
  ring

/-- Norm identity `‖∇ brachistochroneVerticalCalibFn (p)‖ = brachistochroneDensity p` on
`brachistochroneLowerHalfPlane`. -/
theorem norm_gradient_brachistochroneVerticalCalibFn {p : E2}
    (hp : p ∈ brachistochroneLowerHalfPlane) :
    ‖gradient brachistochroneVerticalCalibFn p‖ = brachistochroneDensity p := by
  rw [gradient_brachistochroneVerticalCalibFn hp, norm_euclid2, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq (brachistochroneDensity_pos_of_neg hp).le]

/-- **Vertical-ray (`c = 0`) brachistochrone length minimization**: any regular `C¹` curve `Xstar`
in `brachistochroneLowerHalfPlane` lying on the vertical line `x = x₀` minimizes
`brachistochroneDensity`-weighted arc length among all fixed-endpoint `C¹` curves in `{y < 0}`. -/
theorem weightedLength_brachistochroneVertical_le (x₀ : ℝ) {Xstar : ℝ → E2} {a b : ℝ}
    (hXstar : IsRegularC1CurveOn brachistochroneLowerHalfPlane Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, brachistochroneVerticalLevelFn x₀ (Xstar t) = 0)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn brachistochroneLowerHalfPlane X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength brachistochroneDensity Xstar a b ≤
      weightedLength brachistochroneDensity X c d :=
  weightedLength_le_of_density_calibration isOpen_brachistochroneLowerHalfPlane
    contDiffOn_brachistochroneVerticalCalibFn (contDiffOn_brachistochroneVerticalLevelFn x₀)
    (fun _ hp ↦ inner_gradient_brachistochroneVerticalCalibFn_levelFn x₀ hp)
    (fun _ hp ↦ norm_gradient_brachistochroneVerticalCalibFn hp)
    (fun _ hp ↦ by
      rw [norm_gradient_brachistochroneVerticalCalibFn hp]
      exact brachistochroneDensity_pos_of_neg hp)
    (fun _ _ ↦ by rw [gradient_brachistochroneVerticalLevelFn, norm_euclid2]; norm_num)
    hXstar (fun t ht ↦ (hlevel t ht).trans
      (hlevel a (left_mem_Icc.mpr (isRegularC1CurveOn_iff.mp hXstar).1.le)).symm)
    hX hXc hXd

/-- **Vertical-ray (`c = 0`) brachistochrone length minimization for simple (injective) `C¹`
curves** in `brachistochroneLowerHalfPlane`. -/
theorem weightedLength_brachistochroneVertical_le_injOn (x₀ : ℝ) {Xstar : ℝ → E2} {a b : ℝ}
    (hXstar : IsC1CurveOn brachistochroneLowerHalfPlane Xstar a b)
    (hinj : InjOn Xstar (Icc a b))
    (hlevel : ∀ t ∈ Icc a b, brachistochroneVerticalLevelFn x₀ (Xstar t) = 0)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn brachistochroneLowerHalfPlane X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength brachistochroneDensity Xstar a b ≤
      weightedLength brachistochroneDensity X c d :=
  weightedLength_le_of_density_calibration_injOn isOpen_brachistochroneLowerHalfPlane
    contDiffOn_brachistochroneVerticalCalibFn (contDiffOn_brachistochroneVerticalLevelFn x₀)
    (fun _ hp ↦ inner_gradient_brachistochroneVerticalCalibFn_levelFn x₀ hp)
    (fun _ hp ↦ norm_gradient_brachistochroneVerticalCalibFn hp)
    (fun _ hp ↦ by
      rw [norm_gradient_brachistochroneVerticalCalibFn hp]
      exact brachistochroneDensity_pos_of_neg hp)
    (fun _ _ ↦ by rw [gradient_brachistochroneVerticalLevelFn, norm_euclid2]; norm_num)
    hXstar hinj (fun t ht ↦ (hlevel t ht).trans
      (hlevel a (left_mem_Icc.mpr (isC1CurveOn_iff.mp hXstar).1)).symm)
    hX hXc hXd

/-- Parameterized vertical downward ray `t ↦ (x₀, -t)` in the lower half-plane for `t > 0`. -/
def brachistochroneVerticalRay (x₀ t : ℝ) : E2 := euclid2 x₀ (-t)

/-- Unfolding identity for `brachistochroneVerticalRay`. -/
theorem brachistochroneVerticalRay_def (x₀ t : ℝ) :
    brachistochroneVerticalRay x₀ t = euclid2 x₀ (-t) := rfl

@[simp, grind =] theorem brachistochroneVerticalRay_zero (x₀ t : ℝ) :
    brachistochroneVerticalRay x₀ t 0 = x₀ := rfl

@[simp, grind =] theorem brachistochroneVerticalRay_one (x₀ t : ℝ) :
    brachistochroneVerticalRay x₀ t 1 = -t := rfl

/-- For `0 < a < b`, `brachistochroneVerticalRay x₀` is a regular `C¹` curve in `{y < 0}` that
minimizes `brachistochroneDensity`-weighted arc length among fixed-endpoint `C¹` competitors. -/
theorem weightedLength_brachistochroneVerticalRay_le (x₀ : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn brachistochroneLowerHalfPlane X c d)
    (hXc : X c = brachistochroneVerticalRay x₀ a) (hXd : X d = brachistochroneVerticalRay x₀ b) :
    weightedLength brachistochroneDensity (brachistochroneVerticalRay x₀) a b ≤
      weightedLength brachistochroneDensity X c d := by
  have hreg : IsRegularC1CurveOn brachistochroneLowerHalfPlane
      (brachistochroneVerticalRay x₀) a b := by
    refine isRegularC1CurveOn_of_hasDerivAt hab
      (fun t _ ↦ hasDerivAt_euclid2 (hasDerivAt_const t x₀) (hasDerivAt_id t).fun_neg)
      continuousOn_const (fun t ht ↦ neg_lt_zero.mpr (ha.trans_le ht.1)) fun _ _ h0 ↦ ?_
    have h := congrArg (fun p : E2 ↦ p 1) h0; norm_num at h
  exact weightedLength_brachistochroneVertical_le x₀ hreg (fun _ _ ↦ by simp) hX hXc hXd

/-- The open horizontal strip `ℝ × (-2ρ, 0)` containing the inverted half-cycloid of radius
parameter `ρ / 2` (`y ∈ (-2ρ, 0)`). -/
def brachistochroneStrip (ρ : ℝ) : Set E2 := {p | -2 * ρ < p 1 ∧ p 1 < 0}

/-- Unfolding identity for `brachistochroneStrip`. -/
theorem brachistochroneStrip_def (ρ : ℝ) :
    brachistochroneStrip ρ = {p : E2 | -2 * ρ < p 1 ∧ p 1 < 0} := rfl

@[simp, grind =] theorem mem_brachistochroneStrip {ρ : ℝ} {p : E2} :
    p ∈ brachistochroneStrip ρ ↔ -2 * ρ < p 1 ∧ p 1 < 0 := Iff.rfl

/-- Openness of `brachistochroneStrip ρ`. -/
theorem isOpen_brachistochroneStrip (ρ : ℝ) : IsOpen (brachistochroneStrip ρ) :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const)

/-- For `0 < ρ`, the strip `brachistochroneStrip ρ` is convex and nonempty, hence simply
connected. -/
theorem simplyConnectedSpace_brachistochroneStrip {ρ : ℝ} (hρ : 0 < ρ) :
    SimplyConnectedSpace (brachistochroneStrip ρ) := by
  have hconv : Convex ℝ (brachistochroneStrip ρ) := by
    have heq : brachistochroneStrip ρ =
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ⁻¹' Ioo (-2 * ρ) 0 := rfl
    rw [heq]
    exact (convex_Ioo (-2 * ρ) 0).linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
  have hne : (brachistochroneStrip ρ).Nonempty :=
    ⟨euclid2 0 (-ρ), by
      rw [mem_brachistochroneStrip, euclid2_one]; exact ⟨by linarith, by linarith⟩⟩
  let _ : ContractibleSpace (brachistochroneStrip ρ) := hconv.contractibleSpace hne
  exact SimplyConnectedSpace.ofContractible (brachistochroneStrip ρ)

/-- Level function `g(x, y) = x - ρ arccos(1 + y/ρ) + ρ √(1 - (1 + y/ρ)²)` whose zero locus in
`brachistochroneStrip ρ` is the inverted half-cycloid. -/
def brachistochroneLevelFn (ρ : ℝ) (p : E2) : ℝ :=
  p 0 - ρ * Real.arccos (1 + p 1 / ρ) + ρ * Real.sqrt (1 - (1 + p 1 / ρ) ^ 2)

/-- Unfolding identity for `brachistochroneLevelFn`. -/
theorem brachistochroneLevelFn_def (ρ : ℝ) (p : E2) :
    brachistochroneLevelFn ρ p =
      p 0 - ρ * Real.arccos (1 + p 1 / ρ) + ρ * Real.sqrt (1 - (1 + p 1 / ρ) ^ 2) := rfl

@[simp, grind =] theorem brachistochroneLevelFn_apply (ρ : ℝ) (p : E2) :
    brachistochroneLevelFn ρ p =
      p 0 - ρ * Real.arccos (1 + p 1 / ρ) + ρ * Real.sqrt (1 - (1 + p 1 / ρ) ^ 2) := rfl

/-- Calibration function
`f(x, y) = (1 / √(2ρ)) (-x + ρ arcsin(1 + y/ρ) - ρ √(1 - (1 + y/ρ)²))` orthogonal to
`brachistochroneLevelFn ρ` on `brachistochroneStrip ρ`. -/
def brachistochroneCalibFn (ρ : ℝ) (p : E2) : ℝ :=
  (1 / Real.sqrt (2 * ρ)) *
    (-p 0 + ρ * Real.arcsin (1 + p 1 / ρ) - ρ * Real.sqrt (1 - (1 + p 1 / ρ) ^ 2))

/-- Unfolding identity for `brachistochroneCalibFn`. -/
theorem brachistochroneCalibFn_def (ρ : ℝ) (p : E2) :
    brachistochroneCalibFn ρ p =
      (1 / Real.sqrt (2 * ρ)) *
        (-p 0 + ρ * Real.arcsin (1 + p 1 / ρ) - ρ * Real.sqrt (1 - (1 + p 1 / ρ) ^ 2)) := rfl

@[simp, grind =] theorem brachistochroneCalibFn_apply (ρ : ℝ) (p : E2) :
    brachistochroneCalibFn ρ p =
      (1 / Real.sqrt (2 * ρ)) *
        (-p 0 + ρ * Real.arcsin (1 + p 1 / ρ) - ρ * Real.sqrt (1 - (1 + p 1 / ρ) ^ 2)) := rfl

private theorem strip_coord_bounds {ρ y : ℝ} (hρ : 0 < ρ) (hy1 : -2 * ρ < y) (hy2 : y < 0) :
    -1 < 1 + y / ρ ∧ 1 + y / ρ < 1 ∧ 0 < 1 - (1 + y / ρ) ^ 2 ∧
      Real.sqrt (1 - (1 + y / ρ) ^ 2) = Real.sqrt ((-y) * (2 * ρ + y)) / ρ := by
  have hdiv_lt : y / ρ < 0 := div_neg_of_neg_of_pos hy2 hρ
  have hdiv_gt : -2 < y / ρ := (lt_div_iff₀ hρ).mpr (by linarith)
  have hid : 1 - (1 + y / ρ) ^ 2 = (-y) * (2 * ρ + y) / ρ ^ 2 := by field_simp [hρ.ne']; ring
  have hpos : 0 < 1 - (1 + y / ρ) ^ 2 := by
    rw [hid]; exact div_pos (mul_pos (by linarith) (by linarith)) (pow_pos hρ 2)
  have hsqrt : Real.sqrt (1 - (1 + y / ρ) ^ 2) = Real.sqrt ((-y) * (2 * ρ + y)) / ρ := by
    rw [hid, Real.sqrt_div (mul_nonneg (by linarith) (by linarith)), Real.sqrt_sq hρ.le]
  exact ⟨by linarith, by linarith, hpos, hsqrt⟩

private theorem strip_mapsTo_compl_pm_one {ρ : ℝ} (hρ : 0 < ρ) :
    MapsTo (fun p : E2 ↦ 1 + p 1 / ρ) (brachistochroneStrip ρ) ({-1, 1}ᶜ : Set ℝ) := fun p hp ↦ by
  obtain ⟨hu1, hu2, _, _⟩ := strip_coord_bounds hρ hp.1 hp.2
  simp [hu1.ne', hu2.ne]

private theorem contDiffOn_strip_rad {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun p : E2 ↦ Real.sqrt (1 - (1 + p 1 / ρ) ^ 2)) (brachistochroneStrip ρ) := by
  have hu : ContDiff ℝ n (fun p : E2 ↦ 1 + p 1 / ρ) :=
    contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const ρ)
  exact ((contDiff_const.sub (hu.pow 2)).contDiffOn (s := brachistochroneStrip ρ)).sqrt
    fun p hp ↦ (strip_coord_bounds hρ hp.1 hp.2).2.2.1.ne'

/-- Smoothness (`C^n` for every `n`, including `C¹` and `C²`) of `brachistochroneLevelFn ρ` on
`brachistochroneStrip ρ` for `0 < ρ`. -/
theorem contDiffOn_brachistochroneLevelFn {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (brachistochroneLevelFn ρ) (brachistochroneStrip ρ) := by
  have hu : ContDiffOn ℝ n (fun p : E2 ↦ 1 + p 1 / ρ) (brachistochroneStrip ρ) :=
    (contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const ρ))
      |>.contDiffOn
  have harccos : ContDiffOn ℝ n (fun p : E2 ↦ Real.arccos (1 + p 1 / ρ))
      (brachistochroneStrip ρ) :=
    Real.contDiffOn_arccos.comp hu (strip_mapsTo_compl_pm_one hρ)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn.sub
    (contDiffOn_const.mul harccos)).add (contDiffOn_const.mul (contDiffOn_strip_rad hρ))

/-- Smoothness (`C^n` for every `n`, including `C¹` and `C²`) of `brachistochroneCalibFn ρ` on
`brachistochroneStrip ρ` for `0 < ρ`. -/
theorem contDiffOn_brachistochroneCalibFn {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (brachistochroneCalibFn ρ) (brachistochroneStrip ρ) := by
  have hu : ContDiffOn ℝ n (fun p : E2 ↦ 1 + p 1 / ρ) (brachistochroneStrip ρ) :=
    (contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const ρ))
      |>.contDiffOn
  have harcsin : ContDiffOn ℝ n (fun p : E2 ↦ Real.arcsin (1 + p 1 / ρ))
      (brachistochroneStrip ρ) :=
    Real.contDiffOn_arcsin.comp hu (strip_mapsTo_compl_pm_one hρ)
  exact contDiffOn_const.mul
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.neg.contDiffOn.add
      (contDiffOn_const.mul harcsin)).sub (contDiffOn_const.mul (contDiffOn_strip_rad hρ)))

private theorem hasDerivAt_strip_rad {ρ y : ℝ} (hρ : 0 < ρ) (hy1 : -2 * ρ < y) (hy2 : y < 0) :
    HasDerivAt (fun s : ℝ ↦ ρ * Real.sqrt (1 - (1 + s / ρ) ^ 2))
      (-(1 + y / ρ) / Real.sqrt (1 - (1 + y / ρ) ^ 2)) y := by
  obtain ⟨_, _, hpos, _⟩ := strip_coord_bounds hρ hy1 hy2
  have hu_d : HasDerivAt (fun s : ℝ ↦ 1 + s / ρ) (1 / ρ) y :=
    ((hasDerivAt_id y).div_const ρ).const_add 1
  have hd_in : HasDerivAt (fun s : ℝ ↦ 1 - (1 + s / ρ) ^ 2)
      (-(2 * (1 + y / ρ) * (1 / ρ))) y :=
    hasDerivAt_congr_deriv ((hu_d.pow 2).const_sub 1) (by ring)
  have hs_ne : Real.sqrt (1 - (1 + y / ρ) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine hasDerivAt_congr_deriv ((hd_in.sqrt hpos.ne').const_mul ρ) ?_
  generalize hs : Real.sqrt (1 - (1 + y / ρ) ^ 2) = s at hs_ne ⊢
  field_simp [hρ.ne', hs_ne]

/-- Exact Euclidean gradient of `brachistochroneLevelFn ρ` on `brachistochroneStrip ρ`. -/
theorem gradient_brachistochroneLevelFn {ρ : ℝ} (hρ : 0 < ρ) {p : E2}
    (hp : p ∈ brachistochroneStrip ρ) :
    gradient (brachistochroneLevelFn ρ) p =
      euclid2 1 (Real.sqrt (-p 1 / (2 * ρ + p 1))) := by
  obtain ⟨hu1, hu2, hpos, hsqrt⟩ := strip_coord_bounds hρ hp.1 hp.2
  have heq : brachistochroneLevelFn ρ = fun q : E2 ↦
      q 0 + ((-ρ) * Real.arccos (1 + q 1 / ρ) + ρ * Real.sqrt (1 - (1 + q 1 / ρ) ^ 2)) := by
    ext q; simp; ring
  have hu_d : HasDerivAt (fun y : ℝ ↦ 1 + y / ρ) (1 / ρ) (p 1) :=
    ((hasDerivAt_id (p 1)).div_const ρ).const_add 1
  have hd_comp := HasDerivAt.comp (p 1) (Real.hasDerivAt_arccos hu1.ne' hu2.ne) hu_d
  have hs_ne : Real.sqrt (1 - (1 + p 1 / ρ) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hd_arccos : HasDerivAt (fun y : ℝ ↦ (-ρ) * Real.arccos (1 + y / ρ))
      (1 / Real.sqrt (1 - (1 + p 1 / ρ) ^ 2)) (p 1) :=
    hasDerivAt_congr_deriv (hd_comp.const_mul (-ρ)) (by
      generalize hs : Real.sqrt (1 - (1 + p 1 / ρ) ^ 2) = s at hs_ne ⊢
      field_simp [hρ.ne', hs_ne])
  have hd_rad := hasDerivAt_strip_rad hρ hp.1 hp.2
  have hy_eq : 1 / Real.sqrt (1 - (1 + p 1 / ρ) ^ 2) +
      (-(1 + p 1 / ρ) / Real.sqrt (1 - (1 + p 1 / ρ) ^ 2)) =
      Real.sqrt (-p 1 / (2 * ρ + p 1)) := by
    have hny : 0 < -p 1 := by linarith [hp.2]
    have h2ρy : 0 < 2 * ρ + p 1 := by linarith [hp.1]
    have hs1 : Real.sqrt (-p 1) ≠ 0 := (Real.sqrt_pos.mpr hny).ne'
    have hs2 : Real.sqrt (2 * ρ + p 1) ≠ 0 := (Real.sqrt_pos.mpr h2ρy).ne'
    rw [← add_div, hsqrt, Real.sqrt_mul hny.le, Real.sqrt_div hny.le]
    have h1u : 1 + -(1 + p 1 / ρ) = -p 1 / ρ := by ring
    rw [h1u]; nth_rw 1 [← Real.mul_self_sqrt hny.le]
    field_simp [hρ.ne', hs1, hs2]
  rw [heq]
  exact gradient_add_sep (hasDerivAt_id (p 0)) (hasDerivAt_congr_deriv (hd_arccos.add hd_rad) hy_eq)

/-- Exact Euclidean gradient of `brachistochroneCalibFn ρ` on `brachistochroneStrip ρ`. -/
theorem gradient_brachistochroneCalibFn {ρ : ℝ} (hρ : 0 < ρ) {p : E2}
    (hp : p ∈ brachistochroneStrip ρ) :
    gradient (brachistochroneCalibFn ρ) p =
      euclid2 (-1 / Real.sqrt (2 * ρ))
        ((1 / Real.sqrt (2 * ρ)) * Real.sqrt ((2 * ρ + p 1) / (-p 1))) := by
  obtain ⟨hu1, hu2, hpos, hsqrt⟩ := strip_coord_bounds hρ hp.1 hp.2
  have heq : brachistochroneCalibFn ρ = fun q : E2 ↦
      (-1 / Real.sqrt (2 * ρ)) * q 0 +
        (1 / Real.sqrt (2 * ρ)) *
          (ρ * Real.arcsin (1 + q 1 / ρ) - ρ * Real.sqrt (1 - (1 + q 1 / ρ) ^ 2)) := by
    ext q; simp; ring
  have hu_d : HasDerivAt (fun y : ℝ ↦ 1 + y / ρ) (1 / ρ) (p 1) :=
    ((hasDerivAt_id (p 1)).div_const ρ).const_add 1
  have hd_comp := HasDerivAt.comp (p 1) (Real.hasDerivAt_arcsin hu1.ne' hu2.ne) hu_d
  have hs_ne : Real.sqrt (1 - (1 + p 1 / ρ) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hd_arcsin : HasDerivAt (fun y : ℝ ↦ ρ * Real.arcsin (1 + y / ρ))
      (1 / Real.sqrt (1 - (1 + p 1 / ρ) ^ 2)) (p 1) :=
    hasDerivAt_congr_deriv (hd_comp.const_mul ρ) (by
      generalize hs : Real.sqrt (1 - (1 + p 1 / ρ) ^ 2) = s at hs_ne ⊢
      field_simp [hρ.ne', hs_ne])
  have hd_rad := hasDerivAt_strip_rad hρ hp.1 hp.2
  have hy_eq : 1 / Real.sqrt (1 - (1 + p 1 / ρ) ^ 2) -
      (-(1 + p 1 / ρ) / Real.sqrt (1 - (1 + p 1 / ρ) ^ 2)) =
      Real.sqrt ((2 * ρ + p 1) / (-p 1)) := by
    have hny : 0 < -p 1 := by linarith [hp.2]
    have h2ρy : 0 < 2 * ρ + p 1 := by linarith [hp.1]
    have hs1 : Real.sqrt (-p 1) ≠ 0 := (Real.sqrt_pos.mpr hny).ne'
    have hs2 : Real.sqrt (2 * ρ + p 1) ≠ 0 := (Real.sqrt_pos.mpr h2ρy).ne'
    rw [← sub_div, sub_neg_eq_add, hsqrt, Real.sqrt_mul hny.le, Real.sqrt_div h2ρy.le]
    have h1u : 1 + (1 + p 1 / ρ) = (2 * ρ + p 1) / ρ := by field_simp [hρ.ne']; ring
    rw [h1u]; nth_rw 1 [← Real.mul_self_sqrt h2ρy.le]
    field_simp [hρ.ne', hs1, hs2]
  rw [heq]
  exact gradient_add_sep
    (hasDerivAt_congr_deriv ((hasDerivAt_id (p 0)).const_mul (-1 / Real.sqrt (2 * ρ))) (mul_one _))
    (hasDerivAt_congr_deriv ((hd_arcsin.sub hd_rad).const_mul (1 / Real.sqrt (2 * ρ)))
      (congrArg _ hy_eq))

/-- Orthogonality `⟪∇(brachistochroneCalibFn ρ), ∇(brachistochroneLevelFn ρ)⟫ = 0` on
`brachistochroneStrip ρ`. -/
theorem inner_gradient_brachistochroneCalibFn_levelFn {ρ : ℝ} (hρ : 0 < ρ) {p : E2}
    (hp : p ∈ brachistochroneStrip ρ) :
    inner ℝ (gradient (brachistochroneCalibFn ρ) p)
      (gradient (brachistochroneLevelFn ρ) p) = 0 := by
  rw [gradient_brachistochroneCalibFn hρ hp, gradient_brachistochroneLevelFn hρ hp, inner_euclid2]
  have hny : 0 < -p 1 := by linarith [hp.2]
  have h2ρy : 0 < 2 * ρ + p 1 := by linarith [hp.1]
  have hmul : Real.sqrt ((2 * ρ + p 1) / (-p 1)) * Real.sqrt (-p 1 / (2 * ρ + p 1)) = 1 := by
    rw [← Real.sqrt_mul (div_pos h2ρy hny).le]
    have h1 : (2 * ρ + p 1) / -p 1 * (-p 1 / (2 * ρ + p 1)) = 1 := by
      field_simp [hp.2.ne, h2ρy.ne']
    rw [h1, Real.sqrt_one]
  rw [mul_assoc, hmul]; ring

/-- Norm identity `‖∇(brachistochroneCalibFn ρ) p‖ = brachistochroneDensity p` on
`brachistochroneStrip ρ`. -/
theorem norm_gradient_brachistochroneCalibFn {ρ : ℝ} (hρ : 0 < ρ) {p : E2}
    (hp : p ∈ brachistochroneStrip ρ) :
    ‖gradient (brachistochroneCalibFn ρ) p‖ = brachistochroneDensity p := by
  rw [gradient_brachistochroneCalibFn hρ hp, norm_euclid2, brachistochroneDensity_def]
  have hny : 0 < -p 1 := by linarith [hp.2]
  have h2ρy : 0 < 2 * ρ + p 1 := by linarith [hp.1]
  have h2ρ : 0 < 2 * ρ := by positivity
  have hsq : (-1 / Real.sqrt (2 * ρ)) ^ 2 +
      (1 / Real.sqrt (2 * ρ) * Real.sqrt ((2 * ρ + p 1) / -p 1)) ^ 2 =
      (1 / Real.sqrt (-p 1)) ^ 2 := by
    rw [mul_pow, div_pow, div_pow, div_pow, Real.sq_sqrt h2ρ.le,
      Real.sq_sqrt (div_pos h2ρy hny).le, Real.sq_sqrt hny.le]
    field_simp [hρ.ne', hp.2.ne]; ring
  rw [hsq, Real.sqrt_sq (one_div_pos.mpr (Real.sqrt_pos.mpr hny)).le]

/-- Strict positivity of `‖∇(brachistochroneCalibFn ρ)‖` on `brachistochroneStrip ρ`. -/
theorem norm_gradient_brachistochroneCalibFn_pos {ρ : ℝ} (hρ : 0 < ρ) {p : E2}
    (hp : p ∈ brachistochroneStrip ρ) :
    0 < ‖gradient (brachistochroneCalibFn ρ) p‖ := by
  rw [norm_gradient_brachistochroneCalibFn hρ hp]; exact brachistochroneDensity_pos_of_neg hp.2

/-- Strict positivity of `‖∇(brachistochroneLevelFn ρ)‖` on `brachistochroneStrip ρ`. -/
theorem norm_gradient_brachistochroneLevelFn_pos {ρ : ℝ} (hρ : 0 < ρ) {p : E2}
    (hp : p ∈ brachistochroneStrip ρ) :
    0 < ‖gradient (brachistochroneLevelFn ρ) p‖ := by
  rw [gradient_brachistochroneLevelFn hρ hp, norm_euclid2]
  exact Real.sqrt_pos.mpr (by positivity)

/-- **Weighted length minimization for brachistochrone level curves**: for `0 < ρ`, any regular
`C¹` curve `Xstar` in `brachistochroneStrip ρ` lying in `{brachistochroneLevelFn ρ = 0}` minimizes
`brachistochroneDensity`-weighted arc length among all fixed-endpoint `C¹` competitors in
`brachistochroneStrip ρ`. -/
theorem weightedLength_brachistochrone_le {ρ : ℝ} (hρ : 0 < ρ)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn (brachistochroneStrip ρ) Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, brachistochroneLevelFn ρ (Xstar t) = 0)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn (brachistochroneStrip ρ) X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength brachistochroneDensity Xstar a b ≤
      weightedLength brachistochroneDensity X c d :=
  weightedLength_le_of_density_calibration (isOpen_brachistochroneStrip ρ)
    (contDiffOn_brachistochroneCalibFn hρ) (contDiffOn_brachistochroneLevelFn hρ)
    (fun _ hp ↦ inner_gradient_brachistochroneCalibFn_levelFn hρ hp)
    (fun _ hp ↦ norm_gradient_brachistochroneCalibFn hρ hp)
    (fun _ hp ↦ norm_gradient_brachistochroneCalibFn_pos hρ hp)
    (fun _ hp ↦ norm_gradient_brachistochroneLevelFn_pos hρ hp) hXstar
    (fun t ht ↦ (hlevel t ht).trans
      (hlevel a (left_mem_Icc.mpr (isRegularC1CurveOn_iff.mp hXstar).1.le)).symm)
    hX hXc hXd

/-- **Weighted length minimization for simple (injective) `C¹` brachistochrone level curves** in
`brachistochroneStrip ρ`. -/
theorem weightedLength_brachistochrone_le_injOn {ρ : ℝ} (hρ : 0 < ρ)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsC1CurveOn (brachistochroneStrip ρ) Xstar a b)
    (hinj : InjOn Xstar (Icc a b))
    (hlevel : ∀ t ∈ Icc a b, brachistochroneLevelFn ρ (Xstar t) = 0)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn (brachistochroneStrip ρ) X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength brachistochroneDensity Xstar a b ≤
      weightedLength brachistochroneDensity X c d :=
  weightedLength_le_of_density_calibration_injOn (isOpen_brachistochroneStrip ρ)
    (contDiffOn_brachistochroneCalibFn hρ) (contDiffOn_brachistochroneLevelFn hρ)
    (fun _ hp ↦ inner_gradient_brachistochroneCalibFn_levelFn hρ hp)
    (fun _ hp ↦ norm_gradient_brachistochroneCalibFn hρ hp)
    (fun _ hp ↦ norm_gradient_brachistochroneCalibFn_pos hρ hp)
    (fun _ hp ↦ norm_gradient_brachistochroneLevelFn_pos hρ hp) hXstar hinj
    (fun t ht ↦ (hlevel t ht).trans
      (hlevel a (left_mem_Icc.mpr (isC1CurveOn_iff.mp hXstar).1)).symm)
    hX hXc hXd

/-- Parameterized inverted cycloid `(ρ (t - sin t), -ρ (1 - cos t))` solving Johann Bernoulli's
brachistochrone problem. -/
def cycloidCurve (ρ t : ℝ) : E2 :=
  euclid2 (ρ * (t - Real.sin t)) (-ρ * (1 - Real.cos t))

/-- Unfolding identity for `cycloidCurve`. -/
theorem cycloidCurve_def (ρ t : ℝ) :
    cycloidCurve ρ t = euclid2 (ρ * (t - Real.sin t)) (-ρ * (1 - Real.cos t)) := rfl

@[simp, grind =] theorem cycloidCurve_zero (ρ t : ℝ) :
    cycloidCurve ρ t 0 = ρ * (t - Real.sin t) := rfl

@[simp, grind =] theorem cycloidCurve_one (ρ t : ℝ) :
    cycloidCurve ρ t 1 = -ρ * (1 - Real.cos t) := rfl

/-- For `0 < ρ` and `t ∈ [0, π]`, the cycloid point `cycloidCurve ρ t` lies in the zero level set
`brachistochroneLevelFn ρ = 0`. -/
theorem brachistochroneLevelFn_cycloidCurve {ρ t : ℝ} (hρ : 0 < ρ)
    (ht : t ∈ Icc 0 Real.pi) :
    brachistochroneLevelFn ρ (cycloidCurve ρ t) = 0 := by
  have hu : 1 + cycloidCurve ρ t 1 / ρ = Real.cos t := by
    rw [cycloidCurve_one]; field_simp [hρ.ne']; ring
  have hsin_sq : 1 - Real.cos t ^ 2 = Real.sin t ^ 2 := by
    linear_combination -Real.sin_sq_add_cos_sq t
  rw [brachistochroneLevelFn_def, cycloidCurve_zero, hu, Real.arccos_cos ht.1 ht.2, hsin_sq,
    Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)]
  ring

private theorem hasDerivAt_cycloidCurve (ρ t : ℝ) :
    HasDerivAt (cycloidCurve ρ) (euclid2 (ρ * (1 - Real.cos t)) (-ρ * Real.sin t)) t := by
  have hx : HasDerivAt (fun s ↦ ρ * (s - Real.sin s)) (ρ * (1 - Real.cos t)) t :=
    ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).const_mul ρ
  have hy : HasDerivAt (fun s ↦ -ρ * (1 - Real.cos s)) (-ρ * Real.sin t) t :=
    hasDerivAt_congr_deriv (((Real.hasDerivAt_cos t).const_sub 1).const_mul (-ρ)) (by ring)
  exact hasDerivAt_euclid2 hx hy

private theorem cos_bounds_of_mem_Ioo_zero_pi {t : ℝ} (ht1 : 0 < t) (ht2 : t < Real.pi) :
    -1 < Real.cos t ∧ Real.cos t < 1 := by
  have h1 : Real.cos Real.pi < Real.cos t :=
    Real.strictAntiOn_cos ⟨ht1.le, ht2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ ht2
  have h2 : Real.cos t < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht1.le, ht2.le⟩ ht1
  rw [Real.cos_pi] at h1; rw [Real.cos_zero] at h2
  exact ⟨h1, h2⟩

/-- For `0 < ρ` and `0 < a < b < π`, the half-cycloid arc `cycloidCurve ρ` is a regular `C¹` curve
mapping `[a, b]` into `brachistochroneStrip ρ`. -/
theorem isRegularC1CurveOn_cycloidCurve {ρ a b : ℝ} (hρ : 0 < ρ)
    (ha : 0 < a) (hab : a < b) (hb : b < Real.pi) :
    IsRegularC1CurveOn (brachistochroneStrip ρ) (cycloidCurve ρ) a b := by
  let X' : ℝ → E2 := fun t ↦ euclid2 (ρ * (1 - Real.cos t)) (-ρ * Real.sin t)
  have hcont : ContinuousOn X' (Icc a b) :=
    (contDiff_euclid2 (n := 1) (contDiff_const.mul (contDiff_const.sub Real.contDiff_cos))
      (contDiff_const.mul Real.contDiff_sin)).continuous.continuousOn
  have hmaps : MapsTo (cycloidCurve ρ) (Icc a b) (brachistochroneStrip ρ) := fun t ht ↦ by
    obtain ⟨hc1, hc2⟩ := cos_bounds_of_mem_Ioo_zero_pi (ha.trans_le ht.1) (ht.2.trans_lt hb)
    rw [mem_brachistochroneStrip, cycloidCurve_one]
    exact ⟨by nlinarith, by nlinarith⟩
  refine isRegularC1CurveOn_of_hasDerivAt hab (fun t _ ↦ hasDerivAt_cycloidCurve ρ t)
    hcont hmaps fun t ht hzero ↦ ?_
  obtain ⟨_, hc2⟩ := cos_bounds_of_mem_Ioo_zero_pi (ha.trans_le ht.1) (ht.2.trans_lt hb)
  have hx_pos : 0 < ρ * (1 - Real.cos t) := mul_pos hρ (by linarith)
  have hx_zero : ρ * (1 - Real.cos t) = 0 := by
    simpa [X'] using congrArg (fun p : E2 ↦ p 0) hzero
  exact hx_pos.ne' hx_zero

/-- **Half-cycloid brachistochrone minimality**: for `0 < ρ` and `0 < a < b < π`, the half-cycloid
arc `cycloidCurve ρ` on `[a, b]` minimizes `brachistochroneDensity`-weighted arc length among all
`C¹` curves in `brachistochroneStrip ρ` sharing its endpoints. -/
theorem weightedLength_cycloidCurve_le {ρ a b : ℝ} (hρ : 0 < ρ)
    (ha : 0 < a) (hab : a < b) (hb : b < Real.pi)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn (brachistochroneStrip ρ) X c d)
    (hXc : X c = cycloidCurve ρ a) (hXd : X d = cycloidCurve ρ b) :
    weightedLength brachistochroneDensity (cycloidCurve ρ) a b ≤
      weightedLength brachistochroneDensity X c d :=
  weightedLength_brachistochrone_le hρ (isRegularC1CurveOn_cycloidCurve hρ ha hab hb)
    (fun _ ht ↦
      brachistochroneLevelFn_cycloidCurve hρ ⟨(ha.trans_le ht.1).le, (ht.2.trans_lt hb).le⟩)
    hX hXc hXd

/-- **Parameterized Levi-Civita geodesic property of the half-cycloid**: for `0 < ρ` and
`0 < a < b < π`, `cycloidCurve ρ` has constant conformal speed `√(2ρ)` with respect to
`brachistochroneDensity`, so its lift to the conformal Riemannian manifold
`TauCeti.WithMetric (conformalGradMetric₁ ...)` satisfies `TauCeti.Manifold.IsGeodesicCurveOn` on
`[a, b]`. -/
theorem isGeodesicCurveOn_cycloidCurve {ρ a b : ℝ} (hρ : 0 < ρ)
    (ha : 0 < a) (hab : a < b) (hb : b < Real.pi) :
    TauCeti.Manifold.IsGeodesicCurveOn I2
      (liftToWithMetric
        (conformalGradMetric₁ (isOpen_brachistochroneStrip ρ)
          (contDiffOn_brachistochroneCalibFn hρ)
          fun _ hp ↦ norm_gradient_brachistochroneCalibFn_pos hρ hp)
        (cycloidCurve ρ) hab.le
        (isRegularC1CurveOn_iff.mp (isRegularC1CurveOn_cycloidCurve hρ ha hab hb)).2.2.1)
      (Icc a b) := by
  have hreg := isRegularC1CurveOn_iff.mp (isRegularC1CurveOn_cycloidCurve hρ ha hab hb)
  have hX2 : ContDiffOn ℝ 2 (cycloidCurve ρ) (Icc a b) :=
    (contDiff_euclid2 (contDiff_const.mul (contDiff_id.sub Real.contDiff_sin))
      (contDiff_const.mul (contDiff_const.sub Real.contDiff_cos))).contDiffOn
  refine isGeodesicCurveOn_conformalGradMetric₁ (c := Real.sqrt (2 * ρ))
    (isOpen_brachistochroneStrip ρ)
    (contDiffOn_brachistochroneCalibFn hρ) (contDiffOn_brachistochroneLevelFn hρ)
    (fun _ hp ↦ inner_gradient_brachistochroneCalibFn_levelFn hρ hp)
    (fun _ hp ↦ norm_gradient_brachistochroneCalibFn_pos hρ hp)
    (fun _ hp ↦ norm_gradient_brachistochroneLevelFn_pos hρ hp)
    hab hX2 hreg.2.2.1
    (fun t ht ↦ (brachistochroneLevelFn_cycloidCurve hρ
      ⟨(ha.trans_le ht.1).le, (ht.2.trans_lt hb).le⟩).trans
      (brachistochroneLevelFn_cycloidCurve hρ ⟨ha.le, (hab.trans hb).le⟩).symm)
    fun t ht ↦ ?_
  rw [norm_gradient_brachistochroneCalibFn hρ (hreg.2.2.1 ht),
    ((hasDerivAt_cycloidCurve ρ t).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab t ht),
    norm_euclid2, brachistochroneDensity_def, cycloidCurve_one]
  obtain ⟨_, hc2⟩ := cos_bounds_of_mem_Ioo_zero_pi (ha.trans_le ht.1) (ht.2.trans_lt hb)
  have h1c : 0 < 1 - Real.cos t := by linarith
  have hny : -(-ρ * (1 - Real.cos t)) = ρ * (1 - Real.cos t) := by ring
  have hvel : Real.sqrt ((ρ * (1 - Real.cos t)) ^ 2 + (-ρ * Real.sin t) ^ 2) =
      Real.sqrt (2 * ρ) * Real.sqrt (ρ * (1 - Real.cos t)) := by
    have hvel_sq : (ρ * (1 - Real.cos t)) ^ 2 + (-ρ * Real.sin t) ^ 2 =
        (2 * ρ) * (ρ * (1 - Real.cos t)) := by
      linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq t
    rw [hvel_sq, Real.sqrt_mul (by positivity)]
  have hs_ne : Real.sqrt (ρ * (1 - Real.cos t)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hρ h1c)).ne'
  rw [hny, hvel]
  field_simp [hs_ne]

end Brachistochrone

end Papers.arxiv_2202_00942

end
