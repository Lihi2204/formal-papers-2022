module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kwok-Kun Kwong and Hojoo Lee,
"Length-minimizing level curves via calibrations", arXiv:2202.00942 (v1),
https://arxiv.org/abs/2202.00942. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Geometry.Riemannian.IsothermalEikonal
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Eikonal

/-!
# First-Order Calibration Criterion for Length-Minimizing Level Curves

Let `Ω ⊆ ℝ²` be an open planar domain (`EuclideanSpace ℝ (Fin 2)`) carrying two `C¹` functions
`f, g : ℝ² → ℝ` whose Euclidean gradients are everywhere orthogonal (`⟪∇f, ∇g⟫ = 0`) and
everywhere nonvanishing (`0 < ‖∇f‖` and `0 < ‖∇g‖` on `Ω`). This module formalizes the first-order
calibration criterion of Kwong and Lee (`arXiv:2202.00942v1`, `\label{minimizers}`):

1. **Planar coordinates and gradient calculus**: the coordinate constructor `euclid2`, inner
   product and norm formulas on `EuclideanSpace ℝ (Fin 2)`, smoothness and derivative rules for
   planar curves, and partial-derivative formulas for `gradient`.
2. **Weighted arc length and curve predicates**: the Euclidean density integral `weightedLength`,
   `IsC1CurveOn`, and `IsRegularC1CurveOn`, together with derivative constructors.
3. **Calibration lower bound and level-curve optimality**: for every `C¹` curve `X` in `Ω` on
   `[c, d]`, `|f (X d) - f (X c)| ≤ weightedLength (fun p ↦ ‖gradient f p‖) X c d`. Along any
   regular `C¹` curve (or any injective `C¹` curve) `Xstar` lying in a level set of `g`, equality
   holds, so `Xstar` minimizes weighted arc length among all fixed-endpoint `C¹` competitors in `Ω`.
4. **Conformal Riemannian metric and geodesic properties**: equipping `⟨Ω, hΩ⟩` with the genuine
   conformal Riemannian metric `conformalGradMetric₀` (`‖∇f‖² (dx² + dy²)` on `TauCeti.WithMetric`),
   the lifted curve `liftToWithMetric` is a `TauCeti.Manifold.IsLengthMinimizer` and realizes the
   intrinsic distance `Manifold.riemannianEDist` on `[a, b]` and on every subinterval `[u, v]`.
   When `f` and `Xstar` are `C²`, `conformalGradMetric₁` is a `C¹` Riemannian metric and the lifted
   level curve satisfies `TauCeti.Manifold.IsGeodesicCurveOn` on `[a, b]` if and only if its
   conformal speed `‖∇f(Xstar t)‖ * ‖Xstar'(t)‖` is constant.
5. **Sharpness counterexamples**: a polynomial `C¹` level curve with distinct endpoints whose
   parameterization backtracks has strictly larger weighted length than a regular competitor, and a
   regular `C²` level curve with nonconstant conformal speed fails the Levi-Civita geodesic ODE.

## Main declarations

* `euclid2`, `inner_eq_coords`, `inner_euclid2`, `norm_sq_eq_coords`, `norm_sq_euclid2`,
  `norm_euclid2`, `contDiff_euclid2`, `hasDerivAt_euclid2`, `gradient_eq_coords`,
  `hasGradientAt_of_hasFDerivAt`, `hasGradientAt_of_partials`, `gradient_eq_euclid2`,
  `hasGradientAt_add_sep`, `gradient_add_sep`: planar coordinate and gradient API on
  `EuclideanSpace ℝ (Fin 2)`.
* `weightedLength`, `IsC1CurveOn`, `IsRegularC1CurveOn`, `isC1CurveOn_of_hasDerivAt`,
  `isRegularC1CurveOn_of_hasDerivAt`: weighted arc length and `C¹` curve predicates.
* `abs_sub_le_weightedLength_norm_gradient`, `weightedLength_eq_abs_sub_of_orthogonal_gradient`,
  `weightedLength_le_of_orthogonal_gradient`,
  `weightedLength_eq_abs_sub_of_orthogonal_gradient_injOn`,
  `weightedLength_le_of_orthogonal_gradient_injOn`: calibration lower bound and weighted
  length-minimization for regular and injective level curves.
* `conformalGradMetric₀`, `conformalGradMetric₁`, `liftToWithMetric`,
  `pathELength_conformalGradMetric₀_eq_ofReal_weightedLength`,
  `pathELength_liftToWithMetric_conformalGradMetric₀`,
  `ofReal_abs_sub_le_riemannianEDist_conformalGradMetric₀`,
  `isLengthMinimizer_conformalGradMetric₀`,
  `pathELength_eq_riemannianEDist_conformalGradMetric₀`,
  `pathELength_subinterval_eq_riemannianEDist_conformalGradMetric₀`,
  `isGeodesicCurveOn_conformalGradMetric₁`, `isGeodesicCurveOn_conformalGradMetric₁_iff`:
  conformal Riemannian metric bridge, `IsLengthMinimizer`, `riemannianEDist`, and Levi-Civita
  geodesic characterization.
* `exists_backtracking_levelCurve_weightedLength_gt`,
  `exists_nonconst_speed_regular_levelCurve_not_isGeodesicCurveOn`: sharpness counterexamples for
  non-backtracking and constant conformal speed.

## Source correspondence

* `arXiv:2202.00942v1`, `\label{minimizers}` (lines 68–127 of `main.tex`):
  `abs_sub_le_weightedLength_norm_gradient`, `weightedLength_eq_abs_sub_of_orthogonal_gradient`,
  `weightedLength_le_of_orthogonal_gradient`,
  `weightedLength_eq_abs_sub_of_orthogonal_gradient_injOn`,
  `weightedLength_le_of_orthogonal_gradient_injOn`, `isLengthMinimizer_conformalGradMetric₀`,
  `pathELength_eq_riemannianEDist_conformalGradMetric₀`, `isGeodesicCurveOn_conformalGradMetric₁`.

-/

@[expose] public section

open Bundle CovariantDerivative Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2202_00942

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/-! ### Part 1: Planar Coordinates and Gradient Calculus -/

section PlanarCoords

/-- Construct a point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def euclid2 (x y : ℝ) : E2 :=
  WithLp.toLp 2 ![x, y]

/-- Unfolding identity for `euclid2`. -/
theorem euclid2_def (x y : ℝ) : euclid2 x y = WithLp.toLp 2 ![x, y] :=
  rfl

@[simp, grind =]
theorem euclid2_zero (x y : ℝ) : euclid2 x y 0 = x :=
  rfl

@[simp, grind =]
theorem euclid2_one (x y : ℝ) : euclid2 x y 1 = y :=
  rfl

@[simp] theorem euclid2_eta (p : E2) : euclid2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> simp

/-- Coordinate formula for the Euclidean inner product on `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_eq_coords (p q : E2) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Euclidean inner product of two vectors constructed via `euclid2`. -/
@[simp, grind =] theorem inner_euclid2 (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (euclid2 x₁ y₁) (euclid2 x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  rw [inner_eq_coords]; simp

/-- Coordinate formula for the squared Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sq_eq_coords (p : E2) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coords]; ring

/-- Squared Euclidean norm of `euclid2 x y`. -/
theorem norm_sq_euclid2 (x y : ℝ) : ‖euclid2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_eq_coords]; simp

/-- Euclidean norm of `euclid2 x y`. -/
theorem norm_euclid2 (x y : ℝ) : ‖euclid2 x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_euclid2]

private def euclid2CLM : ℝ × ℝ →L[ℝ] E2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (euclid2 1 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (euclid2 0 1)

private theorem euclid2CLM_apply (z : ℝ × ℝ) : euclid2CLM z = euclid2 z.1 z.2 := by
  ext i; fin_cases i <;> simp [euclid2CLM]

/-- `C^n` smoothness of planar curves `(x s, y s)` built with `euclid2`. -/
theorem contDiff_euclid2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {x y : E → ℝ} (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun s ↦ euclid2 (x s) (y s)) := by
  have heq : (fun s ↦ euclid2 (x s) (y s)) = fun s ↦ euclid2CLM (x s, y s) :=
    funext fun s ↦ (euclid2CLM_apply (x s, y s)).symm
  rw [heq]; exact euclid2CLM.contDiff.comp (hx.prodMk hy)

/-- `ContDiffAt` smoothness of planar maps `(x s, y s)` built with `euclid2`. -/
theorem contDiffAt_euclid2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {x y : E → ℝ} {p : E} (hx : ContDiffAt ℝ n x p) (hy : ContDiffAt ℝ n y p) :
    ContDiffAt ℝ n (fun t ↦ euclid2 (x t) (y t)) p := by
  have heq : (fun t ↦ euclid2 (x t) (y t)) = fun t ↦ euclid2CLM (x t, y t) :=
    funext fun t ↦ (euclid2CLM_apply (x t, y t)).symm
  rw [heq]; exact euclid2CLM.contDiff.contDiffAt.comp p (hx.prodMk hy)

/-- Componentwise derivative rule for a planar curve `s ↦ euclid2 (x s) (y s)`. -/
theorem hasDerivAt_euclid2 {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ euclid2 (x s) (y s)) (euclid2 x' y') t := by
  have heq : (fun s ↦ euclid2 (x s) (y s)) = fun s ↦ euclid2CLM (x s, y s) :=
    funext fun s ↦ (euclid2CLM_apply (x s, y s)).symm
  rw [heq, ← euclid2CLM_apply (x', y')]
  exact euclid2CLM.hasFDerivAt.comp_hasDerivAt t (hx.prodMk hy)

/-- Coordinate representation of `gradient f p` on `EuclideanSpace ℝ (Fin 2)` in terms of
directional Fréchet derivatives along `euclid2 1 0` and `euclid2 0 1`. -/
theorem gradient_eq_coords (f : E2 → ℝ) (p : E2) :
    gradient f p = euclid2 (fderiv ℝ f p (euclid2 1 0)) (fderiv ℝ f p (euclid2 0 1)) := by
  apply ext_inner_right ℝ; intro v; rw [inner_gradient_left, inner_eq_coords]
  have hv : v = v 0 • euclid2 1 0 + v 1 • euclid2 0 1 := by ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, euclid2_zero, euclid2_one]; ring

/-- Compute `HasGradientAt f (euclid2 gx gy) p` from a Fréchet derivative expressed in the
coordinate projections `EuclideanSpace.proj 0` and `EuclideanSpace.proj 1`. -/
theorem hasGradientAt_of_hasFDerivAt {f : E2 → ℝ} {p : E2} {gx gy : ℝ}
    (hf : HasFDerivAt f
      (gx • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        gy • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p) :
    HasGradientAt f (euclid2 gx gy) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_; ext v; simp [InnerProductSpace.toDual_apply_apply, inner_eq_coords]

/-- Compute `HasGradientAt f (euclid2 gx gy) p` for a differentiable function `f` from its partial
derivatives along the first and second planar coordinates. -/
theorem hasGradientAt_of_partials {f : E2 → ℝ} {p : E2} {gx gy : ℝ}
    (hf : DifferentiableAt ℝ f p)
    (hx : HasDerivAt (fun x ↦ f (euclid2 x (p 1))) gx (p 0))
    (hy : HasDerivAt (fun y ↦ f (euclid2 (p 0) y)) gy (p 1)) :
    HasGradientAt f (euclid2 gx gy) p := by
  have hx' : HasDerivAt (fun x ↦ f (euclid2 x (p 1))) (fderiv ℝ f p (euclid2 1 0)) (p 0) := by
    have hfp : HasFDerivAt f (fderiv ℝ f p) (euclid2 (p 0) (p 1)) := by
      rw [euclid2_eta]; exact hf.hasFDerivAt
    exact hfp.comp_hasDerivAt (p 0)
      (hasDerivAt_euclid2 (hasDerivAt_id (p 0)) (hasDerivAt_const (p 0) (p 1)))
  have hy' : HasDerivAt (fun y ↦ f (euclid2 (p 0) y)) (fderiv ℝ f p (euclid2 0 1)) (p 1) := by
    have hfp : HasFDerivAt f (fderiv ℝ f p) (euclid2 (p 0) (p 1)) := by
      rw [euclid2_eta]; exact hf.hasFDerivAt
    exact hfp.comp_hasDerivAt (p 1)
      (hasDerivAt_euclid2 (hasDerivAt_const (p 1) (p 0)) (hasDerivAt_id (p 1)))
  rw [← hx'.unique hx, ← hy'.unique hy, ← gradient_eq_coords f p]; exact hf.hasGradientAt

/-- Compute `gradient f p = euclid2 gx gy` for a differentiable function `f` from its partial
derivatives along the first and second planar coordinates. -/
theorem gradient_eq_euclid2 {f : E2 → ℝ} {p : E2} {gx gy : ℝ}
    (hf : DifferentiableAt ℝ f p)
    (hx : HasDerivAt (fun x ↦ f (euclid2 x (p 1))) gx (p 0))
    (hy : HasDerivAt (fun y ↦ f (euclid2 (p 0) y)) gy (p 1)) :
    gradient f p = euclid2 gx gy :=
  (hasGradientAt_of_partials hf hx hy).gradient

/-- Gradient rule for a separable planar function `q ↦ F (q 0) + G (q 1)`. -/
theorem hasGradientAt_add_sep {F G : ℝ → ℝ} {p : E2} {gx gy : ℝ}
    (hF : HasDerivAt F gx (p 0)) (hG : HasDerivAt G gy (p 1)) :
    HasGradientAt (fun q : E2 ↦ F (q 0) + G (q 1)) (euclid2 gx gy) p :=
  hasGradientAt_of_hasFDerivAt
    ((hF.comp_hasFDerivAt p (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).add
      (hG.comp_hasFDerivAt p (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt))

/-- Evaluate `gradient` of a separable planar function `q ↦ F (q 0) + G (q 1)`. -/
theorem gradient_add_sep {F G : ℝ → ℝ} {p : E2} {gx gy : ℝ}
    (hF : HasDerivAt F gx (p 0)) (hG : HasDerivAt G gy (p 1)) :
    gradient (fun q : E2 ↦ F (q 0) + G (q 1)) p = euclid2 gx gy :=
  (hasGradientAt_add_sep hF hG).gradient

end PlanarCoords

/-! ### Part 2: Parameterized Curves and Weighted Arc Length -/

section WeightedLength

/-- Weighted Euclidean arc length `∫_a^b w(X(t)) ‖X'(t)‖ dt` of a planar curve `X` on `[a, b]`,
defined using the within-interval derivative `derivWithin X (Icc a b)`. -/
def weightedLength (w : E2 → ℝ) (X : ℝ → E2) (a b : ℝ) : ℝ :=
  ∫ t in a..b, w (X t) * ‖derivWithin X (Icc a b) t‖

/-- Unfolding identity for `weightedLength`. -/
theorem weightedLength_def (w : E2 → ℝ) (X : ℝ → E2) (a b : ℝ) :
    weightedLength w X a b = ∫ t in a..b, w (X t) * ‖derivWithin X (Icc a b) t‖ :=
  rfl

@[simp]
theorem weightedLength_self (w : E2 → ℝ) (X : ℝ → E2) (a : ℝ) :
    weightedLength w X a a = 0 := by
  simp [weightedLength_def]

/-- When `a ≤ b`, `weightedLength` agrees with the interval integral of the unrestricted derivative
`deriv X` because `Icc a b` is a neighborhood of every interior point in `Ioo a b`. -/
theorem weightedLength_eq_integral_deriv (w : E2 → ℝ) (X : ℝ → E2) {a b : ℝ} (hab : a ≤ b) :
    weightedLength w X a b = ∫ t in a..b, w (X t) * ‖deriv X t‖ := by
  rw [weightedLength_def]
  refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  rw [uIoo_of_le hab] at ht
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- A planar curve `X : ℝ → ℝ²` is a `C¹` curve in `Ω` on `[a, b]` if `a ≤ b`, `X` is `C¹` on
`Icc a b`, and `X` maps `Icc a b` into `Ω`. -/
def IsC1CurveOn (Ω : Set E2) (X : ℝ → E2) (a b : ℝ) : Prop :=
  a ≤ b ∧ ContDiffOn ℝ 1 X (Icc a b) ∧ MapsTo X (Icc a b) Ω

/-- Unfolding identity for `IsC1CurveOn`. -/
theorem isC1CurveOn_def (Ω : Set E2) (X : ℝ → E2) (a b : ℝ) :
    IsC1CurveOn Ω X a b ↔ a ≤ b ∧ ContDiffOn ℝ 1 X (Icc a b) ∧ MapsTo X (Icc a b) Ω :=
  Iff.rfl

@[simp, grind =]
theorem isC1CurveOn_iff {Ω : Set E2} {X : ℝ → E2} {a b : ℝ} :
    IsC1CurveOn Ω X a b ↔ a ≤ b ∧ ContDiffOn ℝ 1 X (Icc a b) ∧ MapsTo X (Icc a b) Ω :=
  Iff.rfl

/-- A planar curve `X : ℝ → ℝ²` is a regular `C¹` curve in `Ω` on `[a, b]` if `a < b`, `X` is `C¹`
on `Icc a b`, `X` maps `Icc a b` into `Ω`, and its within-interval velocity never vanishes on
`Icc a b`. -/
def IsRegularC1CurveOn (Ω : Set E2) (X : ℝ → E2) (a b : ℝ) : Prop :=
  a < b ∧ ContDiffOn ℝ 1 X (Icc a b) ∧ MapsTo X (Icc a b) Ω ∧
    ∀ t ∈ Icc a b, derivWithin X (Icc a b) t ≠ 0

/-- Unfolding identity for `IsRegularC1CurveOn`. -/
theorem isRegularC1CurveOn_def (Ω : Set E2) (X : ℝ → E2) (a b : ℝ) :
    IsRegularC1CurveOn Ω X a b ↔
      a < b ∧ ContDiffOn ℝ 1 X (Icc a b) ∧ MapsTo X (Icc a b) Ω ∧
        ∀ t ∈ Icc a b, derivWithin X (Icc a b) t ≠ 0 :=
  Iff.rfl

@[simp, grind =]
theorem isRegularC1CurveOn_iff {Ω : Set E2} {X : ℝ → E2} {a b : ℝ} :
    IsRegularC1CurveOn Ω X a b ↔
      a < b ∧ ContDiffOn ℝ 1 X (Icc a b) ∧ MapsTo X (Icc a b) Ω ∧
        ∀ t ∈ Icc a b, derivWithin X (Icc a b) t ≠ 0 :=
  Iff.rfl

/-- Every regular `C¹` curve on `[a, b]` is a `C¹` curve on `[a, b]`. -/
theorem IsRegularC1CurveOn.isC1CurveOn {Ω : Set E2} {X : ℝ → E2} {a b : ℝ}
    (h : IsRegularC1CurveOn Ω X a b) : IsC1CurveOn Ω X a b :=
  ⟨h.1.le, h.2.1, h.2.2.1⟩

/-- Construct `IsC1CurveOn Ω X a b` from a continuous derivative `X'` on `Icc a b`. -/
theorem isC1CurveOn_of_hasDerivAt {Ω : Set E2} {X X' : ℝ → E2} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt X (X' t) t) (hcont : ContinuousOn X' (Icc a b))
    (hmaps : MapsTo X (Icc a b) Ω) :
    IsC1CurveOn Ω X a b := by
  refine ⟨hab, ?_, hmaps⟩
  rcases hab.eq_or_lt with rfl | hlt
  · rw [Icc_self]; exact contDiffOn_const.congr fun t ht ↦ by rw [mem_singleton_iff.mp ht]
  · rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlt)]
    exact ⟨fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt,
      hcont.congr fun t ht ↦ (hderiv t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt t ht)⟩

/-- Construct `IsRegularC1CurveOn Ω X a b` from a nowhere-vanishing continuous derivative `X'` on
`Icc a b`. -/
theorem isRegularC1CurveOn_of_hasDerivAt {Ω : Set E2} {X X' : ℝ → E2} {a b : ℝ} (hab : a < b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt X (X' t) t) (hcont : ContinuousOn X' (Icc a b))
    (hmaps : MapsTo X (Icc a b) Ω) (hne : ∀ t ∈ Icc a b, X' t ≠ 0) :
    IsRegularC1CurveOn Ω X a b := by
  have hc1 := isC1CurveOn_of_hasDerivAt hab.le hderiv hcont hmaps
  refine ⟨hab, hc1.2.1, hmaps, fun t ht ↦ ?_⟩
  rw [(hderiv t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)]; exact hne t ht

end WeightedLength

/-! ### Part 3: Core Calibration Inequality and Weighted Length-Minimizing Level Curves -/

section CalibrationTheorem

private theorem continuousOn_gradient_of_contDiffOn {Ω : Set E2} (hΩ : IsOpen Ω) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) : ContinuousOn (gradient f) Ω := fun p hp ↦
  ((hf.contDiffAt (hΩ.mem_nhds hp)).gradient_right (m := 0) (by simp)).continuousAt
    |>.continuousWithinAt

private theorem inner_sq_add_det_sq (u v : E2) :
    inner ℝ u v ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_eq_coords, norm_sq_eq_coords, norm_sq_eq_coords]; ring

private theorem det_eq_zero_of_inner_eq_zero {u v w : E2} (hu : inner ℝ u w = 0)
    (hv : inner ℝ v w = 0) (hw : 0 < ‖w‖) : u 0 * v 1 - u 1 * v 0 = 0 := by
  rw [inner_eq_coords] at hu hv
  have hw_sq : 0 < w 0 ^ 2 + w 1 ^ 2 := by rw [← norm_sq_eq_coords]; exact pow_pos hw 2
  have hmul : (u 0 * v 1 - u 1 * v 0) * (w 0 ^ 2 + w 1 ^ 2) = 0 := by
    linear_combination -(v 0 * w 1 - v 1 * w 0) * hu + (u 0 * w 1 - u 1 * w 0) * hv
  exact (mul_eq_zero.mp hmul).resolve_right hw_sq.ne'

private theorem abs_inner_eq_norm_mul_of_inner_eq_zero {u v w : E2} (hu : inner ℝ u w = 0)
    (hv : inner ℝ v w = 0) (hw : 0 < ‖w‖) : |inner ℝ u v| = ‖u‖ * ‖v‖ := by
  have hdet := det_eq_zero_of_inner_eq_zero hu hv hw
  have hlag := inner_sq_add_det_sq u v
  rw [hdet, zero_pow two_ne_zero, add_zero, ← mul_pow] at hlag
  calc |inner ℝ u v| = Real.sqrt (inner ℝ u v ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ = Real.sqrt ((‖u‖ * ‖v‖) ^ 2) := by rw [hlag]
    _ = ‖u‖ * ‖v‖ := Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))

private theorem eq_smul_of_inner_eq_zero {u v w : E2} (hu : inner ℝ u w = 0)
    (hv : inner ℝ v w = 0) (hw : 0 < ‖w‖) (hu_pos : 0 < ‖u‖) :
    v = inner ℝ u v • (‖u‖ ^ 2)⁻¹ • u := by
  have hdet := det_eq_zero_of_inner_eq_zero hu hv hw
  have hvec : ‖u‖ ^ 2 • v = inner ℝ u v • u := by
    ext i; fin_cases i
    · change ‖u‖ ^ 2 * v 0 = inner ℝ u v * u 0
      rw [norm_sq_eq_coords, inner_eq_coords]; linear_combination -u 1 * hdet
    · change ‖u‖ ^ 2 * v 1 = inner ℝ u v * u 1
      rw [norm_sq_eq_coords, inner_eq_coords]; linear_combination u 0 * hdet
  have hne : ‖u‖ ^ 2 ≠ 0 := (pow_pos hu_pos 2).ne'
  calc v = (‖u‖ ^ 2)⁻¹ • (‖u‖ ^ 2 • v) := by rw [inv_smul_smul₀ hne]
    _ = (‖u‖ ^ 2)⁻¹ • (inner ℝ u v • u) := by rw [hvec]
    _ = inner ℝ u v • (‖u‖ ^ 2)⁻¹ • u := smul_comm _ _ _

private theorem inner_gradient_derivWithin_eq_zero_of_level {Ω : Set E2} (hΩ : IsOpen Ω)
    {g : E2 → ℝ} (hg : ContDiffOn ℝ 1 g Ω) {Xstar : ℝ → E2} {a b : ℝ} (hab : a < b)
    (hX_c1 : ContDiffOn ℝ 1 Xstar (Icc a b)) (hX_maps : MapsTo Xstar (Icc a b) Ω)
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = g (Xstar a)) {t : ℝ} (ht : t ∈ Icc a b) :
    inner ℝ (gradient g (Xstar t)) (derivWithin Xstar (Icc a b) t) = 0 := by
  have hg_diff := (hg.contDiffAt (hΩ.mem_nhds (hX_maps ht))).differentiableAt one_ne_zero
  have hX_deriv := (hX_c1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hcomp : HasDerivWithinAt (g ∘ Xstar)
      (inner ℝ (gradient g (Xstar t)) (derivWithin Xstar (Icc a b) t)) (Icc a b) t := by
    simpa only [InnerProductSpace.toDual_apply_apply] using
      (hasGradientAt_iff_hasFDerivAt.mp hg_diff.hasGradientAt).comp_hasDerivWithinAt t hX_deriv
  have hconst : HasDerivWithinAt (g ∘ Xstar) 0 (Icc a b) t :=
    (hasDerivWithinAt_const t (Icc a b) (g (Xstar a))).congr hlevel (hlevel t ht)
  exact (uniqueDiffOn_Icc hab t ht).eq_deriv (Icc a b) hcomp hconst

private theorem integral_inner_gradient_deriv_eq_sub {Ω : Set E2} (hΩ : IsOpen Ω)
    {f : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) {X : ℝ → E2} {c d : ℝ} (hcd : c < d)
    (hX_c1 : ContDiffOn ℝ 1 X (Icc c d)) (hX_maps : MapsTo X (Icc c d) Ω) :
    (∫ t in c..d, inner ℝ (gradient f (X t)) (deriv X t)) = f (X d) - f (X c) ∧
      IntervalIntegrable (fun t ↦ inner ℝ (gradient f (X t)) (deriv X t)) volume c d ∧
      IntervalIntegrable (fun t ↦ ‖gradient f (X t)‖ * ‖deriv X t‖) volume c d := by
  have hcont_fX := hf.continuousOn.comp hX_c1.continuousOn hX_maps
  have hcont_gf := (continuousOn_gradient_of_contDiffOn hΩ hf).comp hX_c1.continuousOn hX_maps
  have hcont_dX := hX_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hcd) le_rfl
  have hint_inner :
      IntervalIntegrable (fun t ↦ inner ℝ (gradient f (X t)) (deriv X t)) volume c d := by
    refine ((hcont_gf.inner hcont_dX).intervalIntegrable_of_Icc hcd.le).congr_uIoo fun t ht ↦ ?_
    rw [uIoo_of_le hcd.le] at ht
    change inner ℝ (gradient f (X t)) (derivWithin X (Icc c d) t) =
      inner ℝ (gradient f (X t)) (deriv X t)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hint_prod : IntervalIntegrable (fun t ↦ ‖gradient f (X t)‖ * ‖deriv X t‖) volume c d := by
    refine ((hcont_gf.norm.mul hcont_dX.norm).intervalIntegrable_of_Icc hcd.le).congr_uIoo
      fun t ht ↦ ?_
    rw [uIoo_of_le hcd.le] at ht
    change ‖gradient f (X t)‖ * ‖derivWithin X (Icc c d) t‖ = ‖gradient f (X t)‖ * ‖deriv X t‖
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hderiv_fX : ∀ t ∈ Ioo c d,
      HasDerivAt (f ∘ X) (inner ℝ (gradient f (X t)) (deriv X t)) t := fun t ht ↦ by
    have hXd := ((hX_c1.contMDiffOn.contMDiffAt
      (Icc_mem_nhds ht.1 ht.2)).contDiffAt.differentiableAt one_ne_zero).hasDerivAt
    have hfd := (hf.contDiffAt (hΩ.mem_nhds (hX_maps (Ioo_subset_Icc_self ht)))).differentiableAt
      one_ne_zero
    simpa only [InnerProductSpace.toDual_apply_apply] using
      (hasGradientAt_iff_hasFDerivAt.mp hfd.hasGradientAt).comp_hasDerivAt t hXd
  exact ⟨intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd.le hcont_fX hderiv_fX hint_inner,
    hint_inner, hint_prod⟩

/-- **Calibration lower bound**: for any `C¹` function `f` on an open planar domain `Ω` and any
`C¹` curve `X` in `Ω` on `[c, d]`, the oscillation `|f (X d) - f (X c)|` is bounded above by the
`‖∇f‖`-weighted arc length of `X`. -/
theorem abs_sub_le_weightedLength_norm_gradient {Ω : Set E2} (hΩ : IsOpen Ω)
    {f : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn Ω X c d) :
    |f (X d) - f (X c)| ≤ weightedLength (fun p ↦ ‖gradient f p‖) X c d := by
  obtain ⟨hcd, hX_c1, hX_maps⟩ := hX
  rcases hcd.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨hftc, hint_inner, hint_prod⟩ :=
    integral_inner_gradient_deriv_eq_sub hΩ hf hlt hX_c1 hX_maps
  rw [weightedLength_eq_integral_deriv _ _ hlt.le, ← hftc]
  refine (intervalIntegral.abs_integral_le_integral_abs hlt.le).trans ?_
  exact intervalIntegral.integral_mono_on hlt.le hint_inner.abs hint_prod fun t _ ↦
    abs_real_inner_le_norm (gradient f (X t)) (deriv X t)

private theorem regular_levelCurve_inner_sign {Ω : Set E2} (hΩ : IsOpen Ω)
    {f g : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (horth : ∀ p ∈ Ω, inner ℝ (gradient f p) (gradient g p) = 0)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) (hg_pos : ∀ p ∈ Ω, 0 < ‖gradient g p‖)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn Ω Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = g (Xstar a)) :
    (∀ t ∈ Icc a b,
      inner ℝ (gradient f (Xstar t)) (derivWithin Xstar (Icc a b) t) =
        ‖gradient f (Xstar t)‖ * ‖derivWithin Xstar (Icc a b) t‖) ∨
    (∀ t ∈ Icc a b,
      inner ℝ (gradient f (Xstar t)) (derivWithin Xstar (Icc a b) t) =
        -(‖gradient f (Xstar t)‖ * ‖derivWithin Xstar (Icc a b) t‖)) := by
  obtain ⟨hab, hX_c1, hX_maps, hX_reg⟩ := hXstar
  let φ : ℝ → ℝ := fun t ↦ inner ℝ (gradient f (Xstar t)) (derivWithin Xstar (Icc a b) t)
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    ((continuousOn_gradient_of_contDiffOn hΩ hf).comp hX_c1.continuousOn hX_maps).inner
      (hX_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)
  have hφ_abs : ∀ t ∈ Icc a b,
      |φ t| = ‖gradient f (Xstar t)‖ * ‖derivWithin Xstar (Icc a b) t‖ := fun t ht ↦
    abs_inner_eq_norm_mul_of_inner_eq_zero (horth (Xstar t) (hX_maps ht))
      ((real_inner_comm _ _).trans
        (inner_gradient_derivWithin_eq_zero_of_level hΩ hg hab hX_c1 hX_maps hlevel ht))
      (hg_pos (Xstar t) (hX_maps ht))
  have hφ_ne : ∀ t ∈ Icc a b, φ t ≠ 0 := fun t ht hzero ↦ by
    have hpos : 0 < ‖gradient f (Xstar t)‖ * ‖derivWithin Xstar (Icc a b) t‖ :=
      mul_pos (hf_pos (Xstar t) (hX_maps ht)) (norm_pos_iff.mpr (hX_reg t ht))
    rw [← hφ_abs t ht, hzero, abs_zero] at hpos; exact lt_irrefl 0 hpos
  have hsign : (∀ t ∈ Icc a b, 0 < φ t) ∨ (∀ t ∈ Icc a b, φ t < 0) := by
    by_contra! h; obtain ⟨⟨t₁, ht₁, hle₁⟩, ⟨t₂, ht₂, hge₂⟩⟩ := h
    obtain ⟨t₀, ht₀, hzero⟩ := isPreconnected_Icc.intermediate_value ht₁ ht₂ hφ_cont
      ⟨(lt_of_le_of_ne hle₁ (hφ_ne t₁ ht₁)).le, (lt_of_le_of_ne' hge₂ (hφ_ne t₂ ht₂)).le⟩
    exact hφ_ne t₀ ht₀ hzero
  rcases hsign with hpos | hneg
  · exact Or.inl fun t ht ↦ by rw [← hφ_abs t ht, abs_of_pos (hpos t ht)]
  · exact Or.inr fun t ht ↦ by rw [← hφ_abs t ht, abs_of_neg (hneg t ht), neg_neg]

/-- **Exact calibration identity along a regular level curve**: if `f, g` are `C¹` on an open
planar domain `Ω` with orthogonal, nowhere-vanishing gradients and `Xstar` is a regular `C¹` curve
on `[a, b]` lying in a level set of `g`, then the `‖∇f‖`-weighted arc length of `Xstar` equals
`|f (Xstar b) - f (Xstar a)|`. -/
theorem weightedLength_eq_abs_sub_of_orthogonal_gradient {Ω : Set E2} (hΩ : IsOpen Ω)
    {f g : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (horth : ∀ p ∈ Ω, inner ℝ (gradient f p) (gradient g p) = 0)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) (hg_pos : ∀ p ∈ Ω, 0 < ‖gradient g p‖)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn Ω Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = g (Xstar a)) :
    weightedLength (fun p ↦ ‖gradient f p‖) Xstar a b = |f (Xstar b) - f (Xstar a)| := by
  obtain ⟨hftc, _, _⟩ :=
    integral_inner_gradient_deriv_eq_sub hΩ hf hXstar.1 hXstar.2.1 hXstar.2.2.1
  have hab : a ≤ b := hXstar.1.le
  have hnonneg : 0 ≤ weightedLength (fun p ↦ ‖gradient f p‖) Xstar a b :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rcases regular_levelCurve_inner_sign hΩ hf hg horth hf_pos hg_pos hXstar hlevel with hpos | hneg
  · have hint_eq : (∫ t in a..b, inner ℝ (gradient f (Xstar t)) (deriv Xstar t)) =
        weightedLength (fun p ↦ ‖gradient f p‖) Xstar a b := by
      rw [weightedLength_eq_integral_deriv _ _ hab]
      refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le hab] at ht
      have h := hpos t (Ioo_subset_Icc_self ht)
      rwa [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at h
    rw [hftc] at hint_eq; rw [← hint_eq, abs_of_nonneg (hint_eq ▸ hnonneg)]
  · have hint_eq : (∫ t in a..b, inner ℝ (gradient f (Xstar t)) (deriv Xstar t)) =
        -weightedLength (fun p ↦ ‖gradient f p‖) Xstar a b := by
      rw [weightedLength_eq_integral_deriv _ _ hab, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le hab] at ht
      have h := hneg t (Ioo_subset_Icc_self ht)
      rwa [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at h
    rw [hftc] at hint_eq
    have hsub : f (Xstar b) - f (Xstar a) ≤ 0 := by linarith
    rw [abs_of_nonpos hsub]; linarith

/-- **First-order calibration criterion for weighted length-minimizing level curves**: if `f, g`
are `C¹` on an open planar domain `Ω` with `⟪∇f, ∇g⟫ = 0`, `0 < ‖∇f‖`, and `0 < ‖∇g‖` on `Ω`,
and `Xstar` is a regular `C¹` curve on `[a, b]` lying in a level set of `g`, then `Xstar` minimizes
the `‖∇f‖`-weighted arc length among all `C¹` curves `X` in `Ω` sharing its endpoints. -/
theorem weightedLength_le_of_orthogonal_gradient {Ω : Set E2} (hΩ : IsOpen Ω)
    {f g : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (horth : ∀ p ∈ Ω, inner ℝ (gradient f p) (gradient g p) = 0)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) (hg_pos : ∀ p ∈ Ω, 0 < ‖gradient g p‖)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn Ω Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = g (Xstar a))
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn Ω X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength (fun p ↦ ‖gradient f p‖) Xstar a b ≤
      weightedLength (fun p ↦ ‖gradient f p‖) X c d := by
  rw [weightedLength_eq_abs_sub_of_orthogonal_gradient hΩ hf hg horth hf_pos hg_pos hXstar hlevel,
    ← hXc, ← hXd]
  exact abs_sub_le_weightedLength_norm_gradient hΩ hf hX

private theorem not_exists_gt_of_local_injOn_eq {ψ : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hcont : ContinuousOn ψ (Icc x y))
    (hloc : ∀ t ∈ Icc x y, ∃ δ > 0, InjOn ψ (Icc x y ∩ Ioo (t - δ) (t + δ)))
    (heq : ψ x = ψ y) : ¬ ∃ t ∈ Icc x y, ψ x < ψ t := by
  rintro ⟨t₁, ht₁, hgt⟩
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, left_mem_Icc.mpr hxy.le⟩ hcont
  have hlt_max : ψ x < ψ t_max := hgt.trans_le (hmax ht₁)
  have ht_Ioo : t_max ∈ Ioo x y :=
    ⟨lt_of_le_of_ne ht_max.1 fun h ↦ hlt_max.ne (congrArg ψ h),
      lt_of_le_of_ne ht_max.2 fun h ↦ (heq ▸ hlt_max).ne' (congrArg ψ h)⟩
  obtain ⟨δ, hδ, hinj_loc⟩ := hloc t_max ht_max
  let ε : ℝ := min (δ / 2) (min (t_max - x) (y - t_max))
  have hε_pos : 0 < ε :=
    lt_min (half_pos hδ) (lt_min (sub_pos.mpr ht_Ioo.1) (sub_pos.mpr ht_Ioo.2))
  have hε_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hL_Icc : t_max - ε ∈ Icc x y := by
    have h1 : ε ≤ t_max - x := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨by linarith, by linarith [ht_Ioo.2]⟩
  have hR_Icc : t_max + ε ∈ Icc x y := by
    have h2 : ε ≤ y - t_max := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht_Ioo.1], by linarith⟩
  have hsub_win : Icc (t_max - ε) (t_max + ε) ⊆ Icc x y ∩ Ioo (t_max - δ) (t_max + δ) :=
    fun s hs ↦ ⟨⟨hL_Icc.1.trans hs.1, hs.2.trans hR_Icc.2⟩,
      ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hlt_L : ψ (t_max - ε) < ψ t_max := lt_of_le_of_ne (hmax hL_Icc) fun h ↦ by
    have := hinj_loc (hsub_win ⟨le_rfl, by linarith⟩) (hsub_win ⟨by linarith, by linarith⟩) h
    linarith
  have hlt_R : ψ (t_max + ε) < ψ t_max := lt_of_le_of_ne (hmax hR_Icc) fun h ↦ by
    have := hinj_loc (hsub_win ⟨by linarith, le_rfl⟩) (hsub_win ⟨by linarith, by linarith⟩) h
    linarith
  let m : ℝ := max (ψ (t_max - ε)) (ψ (t_max + ε))
  have hm_lt : m < ψ t_max := max_lt hlt_L hlt_R
  obtain ⟨s₁, hs₁, hψ₁⟩ := intermediate_value_Icc (by linarith : t_max - ε ≤ t_max)
    (hcont.mono (Icc_subset_Icc hL_Icc.1 ht_max.2)) ⟨le_max_left _ _, hm_lt.le⟩
  obtain ⟨s₂, hs₂, hψ₂⟩ := intermediate_value_Icc' (by linarith : t_max ≤ t_max + ε)
    (hcont.mono (Icc_subset_Icc ht_max.1 hR_Icc.2)) ⟨le_max_right _ _, hm_lt.le⟩
  have hs₁_lt : s₁ < t_max := lt_of_le_of_ne hs₁.2 fun h ↦ hm_lt.ne' ((congrArg ψ h).symm.trans hψ₁)
  have hs₂_gt : t_max < s₂ := lt_of_le_of_ne hs₂.1 fun h ↦ hm_lt.ne' ((congrArg ψ h).trans hψ₂)
  have heq_s : s₁ = s₂ := hinj_loc (hsub_win ⟨hs₁.1, by linarith⟩)
    (hsub_win ⟨by linarith, hs₂.2⟩) (hψ₁.trans hψ₂.symm)
  linarith

private theorem injOn_Icc_of_local_injOn {ψ : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn ψ (Icc a b))
    (hloc : ∀ t ∈ Icc a b, ∃ δ > 0, InjOn ψ (Icc a b ∩ Ioo (t - δ) (t + δ))) :
    InjOn ψ (Icc a b) := by
  have hlt_imp : ∀ (u v : ℝ), u ∈ Icc a b → v ∈ Icc a b → u < v → ψ u ≠ ψ v := by
    intro u v hu hv huv heq
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
    have hloc_uv : ∀ t ∈ Icc u v, ∃ δ > 0, InjOn ψ (Icc u v ∩ Ioo (t - δ) (t + δ)) := fun t ht ↦ by
      obtain ⟨δ, hδ, hinj⟩ := hloc t (hsub ht)
      exact ⟨δ, hδ, hinj.mono (inter_subset_inter_left _ hsub)⟩
    have hno_gt := not_exists_gt_of_local_injOn_eq huv (hcont.mono hsub) hloc_uv heq
    have hno_lt : ¬ ∃ t ∈ Icc u v, -ψ u < -ψ t := by
      refine not_exists_gt_of_local_injOn_eq (ψ := fun s ↦ -ψ s) huv (hcont.mono hsub).neg ?_
        (neg_inj.mpr heq)
      intro t ht; obtain ⟨δ, hδ, hinj⟩ := hloc_uv t ht
      exact ⟨δ, hδ, fun s₁ hs₁ s₂ hs₂ hneg ↦ hinj hs₁ hs₂ (neg_inj.mp hneg)⟩
    obtain ⟨δ, hδ, hinj_u⟩ := hloc_uv u (left_mem_Icc.mpr huv.le)
    let z : ℝ := min v (u + δ / 2)
    have huz : u < z := lt_min huv (by linarith)
    have hz_mem : z ∈ Icc u v ∩ Ioo (u - δ) (u + δ) :=
      ⟨⟨huz.le, min_le_left _ _⟩, ⟨by linarith, by linarith [min_le_right v (u + δ / 2)]⟩⟩
    have hu_mem : u ∈ Icc u v ∩ Ioo (u - δ) (u + δ) :=
      ⟨left_mem_Icc.mpr huv.le, ⟨by linarith, by linarith⟩⟩
    have hψz_eq : ψ z = ψ u := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hno_lt ⟨z, hz_mem.1, neg_lt_neg hlt⟩
      · exact hno_gt ⟨z, hz_mem.1, hgt⟩
    exact huz.ne (hinj_u hu_mem hz_mem hψz_eq.symm)
  intro x hx y hy hxy
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd hxy (hlt_imp x y hx hy hlt)
  · rfl
  · exact absurd hxy.symm (hlt_imp y x hy hx hgt)

private theorem exists_open_injOn_pair_of_orthogonal_gradient {Ω : Set E2} (hΩ : IsOpen Ω)
    {f g : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (horth : ∀ p ∈ Ω, inner ℝ (gradient f p) (gradient g p) = 0)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) (hg_pos : ∀ p ∈ Ω, 0 < ‖gradient g p‖)
    {p : E2} (hp : p ∈ Ω) :
    ∃ U : Set E2, IsOpen U ∧ p ∈ U ∧ InjOn (fun q ↦ euclid2 (f q) (g q)) U := by
  let Φ : E2 → E2 := fun q ↦ euclid2 (f q) (g q)
  have hΦ_at : ContDiffAt ℝ 1 Φ p :=
    contDiffAt_euclid2 (hf.contDiffAt (hΩ.mem_nhds hp)) (hg.contDiffAt (hΩ.mem_nhds hp))
  have hΦ_diff : DifferentiableAt ℝ Φ p := hΦ_at.differentiableAt one_ne_zero
  have hinj_L : Function.Injective (fderiv ℝ Φ p) := by
    intro v₁ v₂ hvv
    have hsub : fderiv ℝ Φ p (v₁ - v₂) = 0 := by rw [map_sub, hvv, sub_self]
    have hp0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fderiv ℝ Φ p) = fderiv ℝ f p :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp p
        hΦ_diff.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
          simp [Φ])).fderiv.symm
    have hp1 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (fderiv ℝ Φ p) = fderiv ℝ g p :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp p
        hΦ_diff.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
          simp [Φ])).fderiv.symm
    have hdfv : inner ℝ (gradient f p) (v₁ - v₂) = 0 := by
      rw [inner_gradient_left, ← hp0, ContinuousLinearMap.comp_apply, hsub, map_zero]
    have hdgv : inner ℝ (gradient g p) (v₁ - v₂) = 0 := by
      rw [inner_gradient_left, ← hp1, ContinuousLinearMap.comp_apply, hsub, map_zero]
    have habs := abs_inner_eq_norm_mul_of_inner_eq_zero (horth p hp)
      ((real_inner_comm _ _).trans hdgv) (hg_pos p hp)
    rw [hdfv, abs_zero] at habs
    have hnz : ‖v₁ - v₂‖ = 0 := (mul_eq_zero.mp habs.symm).resolve_left (hf_pos p hp).ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp hnz)
  let eL : E2 ≃L[ℝ] E2 :=
    (LinearEquiv.ofBijective (fderiv ℝ Φ p).toLinearMap
      ⟨hinj_L, LinearMap.surjective_of_injective hinj_L⟩).toContinuousLinearEquiv
  have hfderiv : HasFDerivAt Φ (eL : E2 →L[ℝ] E2) p :=
    (show (eL : E2 →L[ℝ] E2) = fderiv ℝ Φ p from by ext v; rfl) ▸ hΦ_diff.hasFDerivAt
  let R := hΦ_at.toOpenPartialHomeomorph Φ hfderiv one_ne_zero
  refine ⟨R.source, R.open_source, hΦ_at.mem_toOpenPartialHomeomorph_source hfderiv one_ne_zero, ?_⟩
  have hcoe : (R : E2 → E2) = Φ := hΦ_at.toOpenPartialHomeomorph_coe hfderiv one_ne_zero
  intro x hx y hy hxy
  exact R.injOn hx hy (by simp only [hcoe]; exact hxy)

/-- **Exact calibration identity along a simple (injective) `C¹` level curve**: if `f, g` are `C¹`
on an open planar domain `Ω` with orthogonal, nowhere-vanishing gradients and `Xstar` is an
injective `C¹` curve on `[a, b]` lying in a level set of `g` (allowing `a = b` or stationary points
where `derivWithin = 0`), then `weightedLength (fun p ↦ ‖gradient f p‖) Xstar a b` equals
`|f (Xstar b) - f (Xstar a)|`. -/
theorem weightedLength_eq_abs_sub_of_orthogonal_gradient_injOn {Ω : Set E2} (hΩ : IsOpen Ω)
    {f g : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (horth : ∀ p ∈ Ω, inner ℝ (gradient f p) (gradient g p) = 0)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) (hg_pos : ∀ p ∈ Ω, 0 < ‖gradient g p‖)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsC1CurveOn Ω Xstar a b)
    (hinj : InjOn Xstar (Icc a b))
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = g (Xstar a)) :
    weightedLength (fun p ↦ ‖gradient f p‖) Xstar a b = |f (Xstar b) - f (Xstar a)| := by
  obtain ⟨hab, hX_c1, hX_maps⟩ := hXstar
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let ψ : ℝ → ℝ := f ∘ Xstar
  have hψ_cont : ContinuousOn ψ (Icc a b) := hf.continuousOn.comp hX_c1.continuousOn hX_maps
  have hψ_loc : ∀ t ∈ Icc a b, ∃ δ > 0, InjOn ψ (Icc a b ∩ Ioo (t - δ) (t + δ)) := by
    intro t ht
    obtain ⟨U, hU_open, htU, hinjU⟩ :=
      exists_open_injOn_pair_of_orthogonal_gradient hΩ hf hg horth hf_pos hg_pos (hX_maps ht)
    have hnhds : Xstar ⁻¹' U ∈ 𝓝[Icc a b] t :=
      (hX_c1.continuousOn t ht).preimage_mem_nhdsWithin (hU_open.mem_nhds htU)
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨δ, hδ, hball⟩ := hnhds
    refine ⟨δ, hδ, fun s₁ hs₁ s₂ hs₂ hψ_eq ↦ ?_⟩
    have hs₁U : Xstar s₁ ∈ U := hball ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hs₁.2.2], by linarith [hs₁.2.1]⟩), hs₁.1⟩
    have hs₂U : Xstar s₂ ∈ U := hball ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hs₂.2.2], by linarith [hs₂.2.1]⟩), hs₂.1⟩
    have hΦ_eq : euclid2 (f (Xstar s₁)) (g (Xstar s₁)) = euclid2 (f (Xstar s₂)) (g (Xstar s₂)) := by
      change euclid2 (ψ s₁) (g (Xstar s₁)) = euclid2 (ψ s₂) (g (Xstar s₂))
      rw [hψ_eq, hlevel s₁ hs₁.1, hlevel s₂ hs₂.1]
    exact hinj hs₁.1 hs₂.1 (hinjU hs₁U hs₂U hΦ_eq)
  have hψ_inj : InjOn ψ (Icc a b) := injOn_Icc_of_local_injOn hψ_cont hψ_loc
  have hmono_or_anti := hψ_cont.strictMonoOn_of_injOn_Icc' hlt.le hψ_inj
  obtain ⟨hftc, _, _⟩ := integral_inner_gradient_deriv_eq_sub hΩ hf hlt hX_c1 hX_maps
  have hnonneg : 0 ≤ weightedLength (fun p ↦ ‖gradient f p‖) Xstar a b :=
    intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have habs_Ioo : ∀ t ∈ Ioo a b,
      |inner ℝ (gradient f (Xstar t)) (deriv Xstar t)| =
        ‖gradient f (Xstar t)‖ * ‖deriv Xstar t‖ := fun t ht ↦ by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact abs_inner_eq_norm_mul_of_inner_eq_zero (horth _ (hX_maps (Ioo_subset_Icc_self ht)))
      ((real_inner_comm _ _).trans (inner_gradient_derivWithin_eq_zero_of_level hΩ hg hlt hX_c1
        hX_maps hlevel (Ioo_subset_Icc_self ht))) (hg_pos _ (hX_maps (Ioo_subset_Icc_self ht)))
  have hderiv_ψ : ∀ t ∈ Ioo a b,
      HasDerivAt ψ (inner ℝ (gradient f (Xstar t)) (deriv Xstar t)) t := fun t ht ↦ by
    have hXd := ((hX_c1.contMDiffOn.contMDiffAt
      (Icc_mem_nhds ht.1 ht.2)).contDiffAt.differentiableAt one_ne_zero).hasDerivAt
    have hfd := (hf.contDiffAt (hΩ.mem_nhds (hX_maps (Ioo_subset_Icc_self ht)))).differentiableAt
      one_ne_zero
    simpa only [InnerProductSpace.toDual_apply_apply] using
      (hasGradientAt_iff_hasFDerivAt.mp hfd.hasGradientAt).comp_hasDerivAt t hXd
  rcases hmono_or_anti with hmono | hanti
  · have hge_zero : ∀ t ∈ Ioo a b, 0 ≤ inner ℝ (gradient f (Xstar t)) (deriv Xstar t) := by
      intro t ht; rw [← (hderiv_ψ t ht).deriv]
      exact hmono.monotoneOn.derivWithin_nonneg.trans_eq
        (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))
    have hint_eq : (∫ t in a..b, inner ℝ (gradient f (Xstar t)) (deriv Xstar t)) =
        weightedLength (fun p ↦ ‖gradient f p‖) Xstar a b := by
      rw [weightedLength_eq_integral_deriv _ _ hlt.le]
      refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le hlt.le] at ht; rw [← habs_Ioo t ht, abs_of_nonneg (hge_zero t ht)]
    rw [hftc] at hint_eq; rw [← hint_eq, abs_of_nonneg (hint_eq ▸ hnonneg)]
  · have hle_zero : ∀ t ∈ Ioo a b, inner ℝ (gradient f (Xstar t)) (deriv Xstar t) ≤ 0 := by
      intro t ht; have hd := (hderiv_ψ t ht).neg.deriv
      have hneg_mono : MonotoneOn (fun s ↦ -ψ s) (Icc a b) := fun x hx y hy hxy ↦
        neg_le_neg (hanti.antitoneOn hx hy hxy)
      have hnn : 0 ≤ deriv (fun s ↦ -ψ s) t := hneg_mono.derivWithin_nonneg.trans_eq
        (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))
      change deriv (fun s ↦ -(ψ s)) t = -inner ℝ (gradient f (Xstar t)) (deriv Xstar t) at hd
      linarith
    have hint_eq : (∫ t in a..b, inner ℝ (gradient f (Xstar t)) (deriv Xstar t)) =
        -weightedLength (fun p ↦ ‖gradient f p‖) Xstar a b := by
      rw [weightedLength_eq_integral_deriv _ _ hlt.le, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
      rw [uIoo_of_le hlt.le] at ht; rw [← habs_Ioo t ht, abs_of_nonpos (hle_zero t ht), neg_neg]
    rw [hftc] at hint_eq
    have hsub : f (Xstar b) - f (Xstar a) ≤ 0 := by linarith
    rw [abs_of_nonpos hsub]; linarith

/-- **Calibration optimality for simple (injective) `C¹` level curves**: any injective `C¹` curve
`Xstar` in `Ω` lying in a level set of `g` minimizes `‖∇f‖`-weighted arc length among all `C¹`
competitors `X` in `Ω` sharing its endpoints, even if `Xstar'` vanishes at isolated parameters. -/
theorem weightedLength_le_of_orthogonal_gradient_injOn {Ω : Set E2} (hΩ : IsOpen Ω)
    {f g : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (horth : ∀ p ∈ Ω, inner ℝ (gradient f p) (gradient g p) = 0)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) (hg_pos : ∀ p ∈ Ω, 0 < ‖gradient g p‖)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsC1CurveOn Ω Xstar a b)
    (hinj : InjOn Xstar (Icc a b))
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = g (Xstar a))
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn Ω X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength (fun p ↦ ‖gradient f p‖) Xstar a b ≤
      weightedLength (fun p ↦ ‖gradient f p‖) X c d := by
  rw [weightedLength_eq_abs_sub_of_orthogonal_gradient_injOn hΩ hf hg horth hf_pos hg_pos hXstar
    hinj hlevel, ← hXc, ← hXd]
  exact abs_sub_le_weightedLength_norm_gradient hΩ hf hX

end CalibrationTheorem

/-! ### Part 4: Conformal Riemannian Metric and Geodesic Properties -/

section ConformalRiemannian

/-- Smoothness of `x ↦ ‖gradient f x.1‖ ^ 2` on `⟨Ω, hΩ⟩` when `f` is `C^(m+1)` on `Ω`. -/
theorem contMDiff_norm_gradient_sq_of_contDiffOn {Ω : Set E2} (hΩ : IsOpen Ω) {f : E2 → ℝ}
    {m : ℕ∞ω} (hf : ContDiffOn ℝ (m + 1) f Ω) :
    ContMDiff I2 𝓘(ℝ) m (fun x : (⟨Ω, hΩ⟩ : Opens E2) ↦ ‖gradient f x.1‖ ^ 2) := by
  intro x
  have hgrad : ContDiffAt ℝ m (gradient f) x.1 :=
    (hf.contDiffAt (hΩ.mem_nhds x.2)).gradient_right le_rfl
  have hsq : ContDiffAt ℝ m (fun p : E2 ↦ ‖gradient f p‖ ^ 2) x.1 :=
    ((contDiff_norm_sq ℝ).of_le le_top).contDiffAt.comp x.1 hgrad
  exact hsq.contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt

/-- The `C⁰` conformal Riemannian metric `‖∇f(x)‖² (dx² + dy²)` on the open planar manifold
`⟨Ω, hΩ⟩ : Opens (EuclideanSpace ℝ (Fin 2))` associated with a `C¹` calibration function `f` whose
gradient never vanishes on `Ω`. -/
def conformalGradMetric₀ {Ω : Set E2} (hΩ : IsOpen Ω) {f : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) :
    ContMDiffRiemannianMetric I2 0 E2
      (fun x : (⟨Ω, hΩ⟩ : Opens E2) ↦ TangentSpace I2 x) :=
  ((TauCeti.Manifold.euclideanMetricOnOpen ⟨Ω, hΩ⟩).ofLE (by norm_num)).rescale
    (fun x ↦ ‖gradient f x.1‖ ^ 2)
    (contMDiff_norm_gradient_sq_of_contDiffOn hΩ (by simpa using hf))
    (fun x ↦ pow_pos (hf_pos x.1 x.2) 2)

/-- Unfolding identity for `conformalGradMetric₀`. -/
theorem conformalGradMetric₀_def {Ω : Set E2} (hΩ : IsOpen Ω) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) :
    conformalGradMetric₀ hΩ hf hf_pos =
      ((TauCeti.Manifold.euclideanMetricOnOpen ⟨Ω, hΩ⟩).ofLE (by norm_num)).rescale
        (fun x ↦ ‖gradient f x.1‖ ^ 2)
        (contMDiff_norm_gradient_sq_of_contDiffOn hΩ (by simpa using hf))
        (fun x ↦ pow_pos (hf_pos x.1 x.2) 2) :=
  rfl

/-- The `C¹` conformal Riemannian metric `‖∇f(x)‖² (dx² + dy²)` on `⟨Ω, hΩ⟩` when `f` is `C²` on
`Ω`, supporting the Levi-Civita connection and geodesic equation. -/
def conformalGradMetric₁ {Ω : Set E2} (hΩ : IsOpen Ω) {f : E2 → ℝ} (hf2 : ContDiffOn ℝ 2 f Ω)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) :
    ContMDiffRiemannianMetric I2 1 E2
      (fun x : (⟨Ω, hΩ⟩ : Opens E2) ↦ TangentSpace I2 x) :=
  ((TauCeti.Manifold.euclideanMetricOnOpen ⟨Ω, hΩ⟩).ofLE (by norm_num)).rescale
    (fun x ↦ ‖gradient f x.1‖ ^ 2)
    (contMDiff_norm_gradient_sq_of_contDiffOn hΩ
      (by simpa only [show (1 : ℕ∞ω) + 1 = 2 by norm_num] using hf2))
    (fun x ↦ pow_pos (hf_pos x.1 x.2) 2)

/-- Unfolding identity for `conformalGradMetric₁`. -/
theorem conformalGradMetric₁_def {Ω : Set E2} (hΩ : IsOpen Ω) {f : E2 → ℝ}
    (hf2 : ContDiffOn ℝ 2 f Ω) (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) :
    conformalGradMetric₁ hΩ hf2 hf_pos =
      ((TauCeti.Manifold.euclideanMetricOnOpen ⟨Ω, hΩ⟩).ofLE (by norm_num)).rescale
        (fun x ↦ ‖gradient f x.1‖ ^ 2)
        (contMDiff_norm_gradient_sq_of_contDiffOn hΩ
          (by simpa only [show (1 : ℕ∞ω) + 1 = 2 by norm_num] using hf2))
        (fun x ↦ pow_pos (hf_pos x.1 x.2) 2) :=
  rfl

private theorem euclideanMetricOnOpen_ofLE_inner {U : Opens E2} {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω))
    (x : U) (v w : TangentSpace I2 x) :
    ((TauCeti.Manifold.euclideanMetricOnOpen U).ofLE hn).inner x v w =
      inner ℝ (tangentSpaceCastModel I2 x v) (tangentSpaceCastModel I2 x w) := by
  have ht := Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE
    (TauCeti.Manifold.euclideanMetricOnOpen U) hn
  have h := DFunLike.congr_fun
    (DFunLike.congr_fun (congrFun (congrArg Bundle.RiemannianMetric.inner ht) x) v) w
  exact h.trans (TauCeti.Manifold.euclideanMetricOnOpen_inner U x v w)

@[simp, grind =] theorem conformalGradMetric₀_inner {Ω : Set E2} (hΩ : IsOpen Ω) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖)
    (x : (⟨Ω, hΩ⟩ : Opens E2)) (v w : TangentSpace I2 x) :
    (conformalGradMetric₀ hΩ hf hf_pos).inner x v w =
      ‖gradient f x.1‖ ^ 2 *
        inner ℝ (tangentSpaceCastModel I2 x v) (tangentSpaceCastModel I2 x w) := by
  rw [conformalGradMetric₀_def, Bundle.ContMDiffRiemannianMetric.rescale_inner,
    euclideanMetricOnOpen_ofLE_inner]

@[simp, grind =] theorem conformalGradMetric₁_inner {Ω : Set E2} (hΩ : IsOpen Ω) {f : E2 → ℝ}
    (hf2 : ContDiffOn ℝ 2 f Ω) (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖)
    (x : (⟨Ω, hΩ⟩ : Opens E2)) (v w : TangentSpace I2 x) :
    (conformalGradMetric₁ hΩ hf2 hf_pos).inner x v w =
      ‖gradient f x.1‖ ^ 2 *
        inner ℝ (tangentSpaceCastModel I2 x v) (tangentSpaceCastModel I2 x w) := by
  rw [conformalGradMetric₁_def, Bundle.ContMDiffRiemannianMetric.rescale_inner,
    euclideanMetricOnOpen_ofLE_inner]

@[simp, grind =] theorem conformalGradMetric₀_norm {Ω : Set E2} {hΩ : IsOpen Ω} {f : E2 → ℝ}
    {hf : ContDiffOn ℝ 1 f Ω} {hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖}
    (x : TauCeti.WithMetric (conformalGradMetric₀ hΩ hf hf_pos)) (v : TangentSpace I2 x) :
    ‖v‖ = ‖gradient f x.ofWithMetric.1‖ *
      ‖tangentSpaceCastModel I2 x.ofWithMetric
        (mfderiv I2 I2 TauCeti.WithMetric.ofWithMetric x v)‖ := by
  rw [norm_eq_sqrt_real_inner, TauCeti.WithMetric.inner_def, conformalGradMetric₀_inner,
    real_inner_self_eq_norm_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

@[simp, grind =] theorem conformalGradMetric₁_norm {Ω : Set E2} {hΩ : IsOpen Ω} {f : E2 → ℝ}
    {hf2 : ContDiffOn ℝ 2 f Ω} {hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖}
    (x : TauCeti.WithMetric (conformalGradMetric₁ hΩ hf2 hf_pos)) (v : TangentSpace I2 x) :
    ‖v‖ = ‖gradient f x.ofWithMetric.1‖ *
      ‖tangentSpaceCastModel I2 x.ofWithMetric
        (mfderiv I2 I2 TauCeti.WithMetric.ofWithMetric x v)‖ := by
  rw [norm_eq_sqrt_real_inner, TauCeti.WithMetric.inner_def, conformalGradMetric₁_inner,
    real_inner_self_eq_norm_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

/-- Lift a planar curve `X : ℝ → ℝ²` mapping `Icc a b` (`a ≤ b`) into `Ω` to a total curve in
`TauCeti.WithMetric m` by clamping parameters outside `Icc a b` to the endpoints. -/
def liftToWithMetric {Ω : Set E2} {hΩ : IsOpen Ω} {n : ℕ∞ω}
    (m : ContMDiffRiemannianMetric I2 n E2
      (fun x : (⟨Ω, hΩ⟩ : Opens E2) ↦ TangentSpace I2 x))
    (X : ℝ → E2) {a b : ℝ} (hab : a ≤ b) (hX : MapsTo X (Icc a b) Ω) (t : ℝ) :
    TauCeti.WithMetric m :=
  TauCeti.WithMetric.toWithMetric m
    ⟨X (max a (min b t)), hX ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩⟩

/-- Unfolding identity for `liftToWithMetric`. -/
theorem liftToWithMetric_def {Ω : Set E2} {hΩ : IsOpen Ω} {n : ℕ∞ω}
    (m : ContMDiffRiemannianMetric I2 n E2
      (fun x : (⟨Ω, hΩ⟩ : Opens E2) ↦ TangentSpace I2 x))
    (X : ℝ → E2) {a b : ℝ} (hab : a ≤ b) (hX : MapsTo X (Icc a b) Ω) (t : ℝ) :
    liftToWithMetric m X hab hX t =
      TauCeti.WithMetric.toWithMetric m
        ⟨X (max a (min b t)), hX ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩⟩ :=
  rfl

@[simp, grind =]
theorem ofWithMetric_val_liftToWithMetric_of_mem {Ω : Set E2} {hΩ : IsOpen Ω} {n : ℕ∞ω}
    (m : ContMDiffRiemannianMetric I2 n E2
      (fun x : (⟨Ω, hΩ⟩ : Opens E2) ↦ TangentSpace I2 x))
    (X : ℝ → E2) {a b : ℝ} (hab : a ≤ b) (hX : MapsTo X (Icc a b) Ω) {t : ℝ}
    (ht : t ∈ Icc a b) :
    (liftToWithMetric m X hab hX t).ofWithMetric.1 = X t := by
  have hclamp : max a (min b t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
  simp [liftToWithMetric_def, hclamp]

/-- If `X` is `C^k` on `Icc a b`, then `liftToWithMetric m X hab hX` is `ContMDiffOn` of order `k`
on `Icc a b`. -/
theorem contMDiffOn_liftToWithMetric {Ω : Set E2} {hΩ : IsOpen Ω} {n k : ℕ∞ω}
    (m : ContMDiffRiemannianMetric I2 n E2
      (fun x : (⟨Ω, hΩ⟩ : Opens E2) ↦ TangentSpace I2 x))
    {X : ℝ → E2} {a b : ℝ} (hab : a ≤ b) (hX : MapsTo X (Icc a b) Ω)
    (hXk : ContDiffOn ℝ k X (Icc a b)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I2 k (liftToWithMetric m X hab hX) (Icc a b) := by
  have heq : EqOn (fun t ↦ (liftToWithMetric m X hab hX t).ofWithMetric.1) X (Icc a b) :=
    fun t ht ↦ ofWithMetric_val_liftToWithMetric_of_mem m X hab hX ht
  have hval : ContDiffOn ℝ k (fun t ↦ (liftToWithMetric m X hab hX t).ofWithMetric.1) (Icc a b) :=
    hXk.congr heq
  have hsub : ContMDiffOn 𝓘(ℝ, ℝ) I2 k
      (fun t ↦ (liftToWithMetric m X hab hX t).ofWithMetric) (Icc a b) := fun t ht ↦
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).mp
      ((contMDiffOn_iff_contDiffOn.mpr hval) t ht)
  have hcomp := (TauCeti.WithMetric.contMDiff_toWithMetric (g := m) (k := k)).comp_contMDiffOn hsub
  exact hcomp.congr fun t _ ↦ by simp

private theorem tangentSpaceCastModel_curveVelocityWithin_withMetric {Ω : Set E2} {hΩ : IsOpen Ω}
    {n : ℕ∞ω} {m : ContMDiffRiemannianMetric I2 n E2
      (fun x : (⟨Ω, hΩ⟩ : Opens E2) ↦ TangentSpace I2 x)}
    {γ : ℝ → TauCeti.WithMetric m} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I2 γ s t) :
    tangentSpaceCastModel I2 (γ t).ofWithMetric
        (mfderiv I2 I2 TauCeti.WithMetric.ofWithMetric (γ t)
          (TauCeti.Manifold.curveVelocityWithin I2 γ s t)) =
      derivWithin (fun r ↦ (γ r).ofWithMetric.1) s t := by
  rw [(TauCeti.Manifold.curveVelocityWithin_map
    (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (γ t)).mdifferentiableAt hs hγ).symm]
  have hsub_mdiff : MDifferentiableAt I2 I2 (Subtype.val : (⟨Ω, hΩ⟩ : Opens E2) → E2)
      (γ t).ofWithMetric :=
    (contMDiff_subtype_val (n := (∞ : ℕ∞ω)) (U := ⟨Ω, hΩ⟩)).mdifferentiableAt (by simp)
  have h2 := (TauCeti.Manifold.curveVelocityWithin_map hsub_mdiff hs
    ((TauCeti.WithMetric.hasMFDerivAt_ofWithMetric
      (γ t)).mdifferentiableAt.comp_mdifferentiableWithinAt t hγ)).symm
  dsimp only [Function.comp_apply] at h2
  have hcongr := DFunLike.congr_fun (TauCeti.Manifold.mfderiv_subtype_val (I := I2)
    (γ t).ofWithMetric) (TauCeti.Manifold.curveVelocityWithin I2
      (TauCeti.WithMetric.ofWithMetric ∘ γ) s t)
  change mfderiv I2 I2 Subtype.val (γ t).ofWithMetric
      (TauCeti.Manifold.curveVelocityWithin I2 (TauCeti.WithMetric.ofWithMetric ∘ γ) s t) =
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I2) (γ t).ofWithMetric)
      (TauCeti.Manifold.curveVelocityWithin I2 (TauCeti.WithMetric.ofWithMetric ∘ γ) s t) at hcongr
  rw [h2, TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hcongr
  exact hcongr.symm.trans (TauCeti.Manifold.curveVelocityWithin_eq_derivWithin (F := E2))

/-- **Riemannian `pathELength` bridge**: for any `C¹` curve `γ` in
`TauCeti.WithMetric (conformalGradMetric₀ hΩ hf hf_pos)` on `[c, d]` (`c ≤ d`), its intrinsic
Riemannian length `Manifold.pathELength` equals `ENNReal.ofReal` of the `‖∇f‖`-weighted Euclidean
arc length of its underlying planar curve. -/
theorem pathELength_conformalGradMetric₀_eq_ofReal_weightedLength {Ω : Set E2} (hΩ : IsOpen Ω)
    {f : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖)
    {γ : ℝ → TauCeti.WithMetric (conformalGradMetric₀ hΩ hf hf_pos)} {c d : ℝ} (hcd : c ≤ d)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I2 1 γ (Icc c d)) :
    Manifold.pathELength I2 γ c d =
      ENNReal.ofReal
        (weightedLength (fun p ↦ ‖gradient f p‖) (fun t ↦ (γ t).ofWithMetric.1) c d) := by
  rcases hcd.eq_or_lt with rfl | hlt
  · simp
  rw [hγ.pathELength_eq_ofReal_integral_norm_curveVelocityWithin Subset.rfl,
    weightedLength_def]
  congr 1; refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  rw [uIoo_of_le hlt.le] at ht
  rw [conformalGradMetric₀_norm, tangentSpaceCastModel_curveVelocityWithin_withMetric
    (uniqueDiffOn_Icc hlt t (Ioo_subset_Icc_self ht))
    (hγ.mdifferentiableOn one_ne_zero t (Ioo_subset_Icc_self ht))]

/-- `Manifold.pathELength` of a lifted `C¹` planar curve in
`TauCeti.WithMetric (conformalGradMetric₀ hΩ hf hf_pos)` equals `ENNReal.ofReal` of its Euclidean
`weightedLength`. -/
theorem pathELength_liftToWithMetric_conformalGradMetric₀ {Ω : Set E2} (hΩ : IsOpen Ω)
    {f : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn Ω X c d) :
    Manifold.pathELength I2
        (liftToWithMetric (conformalGradMetric₀ hΩ hf hf_pos) X
          (isC1CurveOn_iff.mp hX).1 (isC1CurveOn_iff.mp hX).2.2) c d =
      ENNReal.ofReal (weightedLength (fun p ↦ ‖gradient f p‖) X c d) := by
  have hXc := isC1CurveOn_iff.mp hX
  let γ := liftToWithMetric (conformalGradMetric₀ hΩ hf hf_pos) X hXc.1 hXc.2.2
  rw [pathELength_conformalGradMetric₀_eq_ofReal_weightedLength hΩ hf hf_pos hXc.1
    (contMDiffOn_liftToWithMetric _ hXc.1 hXc.2.2 hXc.2.1)]
  congr 1; rw [weightedLength_def, weightedLength_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hXc.1] at ht
  have heq : EqOn (fun r ↦ (γ r).ofWithMetric.1) X (Icc c d) := fun r hr ↦
    ofWithMetric_val_liftToWithMetric_of_mem _ X hXc.1 hXc.2.2 hr
  have h1 : (γ t).ofWithMetric.1 = X t := heq ht
  rw [h1, derivWithin_congr heq h1]

private theorem ofReal_abs_sub_le_pathELength_conformalGradMetric₀_piecewise {Ω : Set E2}
    (hΩ : IsOpen Ω) {f : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖)
    {σ : ℝ → TauCeti.WithMetric (conformalGradMetric₀ hΩ hf hf_pos)} {a b : ℝ}
    (hσ : TauCeti.Manifold.IsPiecewiseContMDiffOn I2 1 σ a b) :
    ENNReal.ofReal |f (σ b).ofWithMetric.1 - f (σ a).ofWithMetric.1| ≤
      Manifold.pathELength I2 σ a b := by
  refine hσ.induction_on (fun u v huv hpiece ↦ ?_) (fun u v w huv hvw h1 h2 ↦ ?_)
  · rw [pathELength_conformalGradMetric₀_eq_ofReal_weightedLength hΩ hf hf_pos huv.le hpiece]
    have hcurve : IsC1CurveOn Ω (fun t ↦ (σ t).ofWithMetric.1) u v := by
      refine ⟨huv.le, ?_, fun t _ ↦ (σ t).ofWithMetric.2⟩
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiff_subtype_val (U := ⟨Ω, hΩ⟩)).comp_contMDiffOn
        (TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hpiece)
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_weightedLength_norm_gradient hΩ hf hcurve)
  · have htri : |f (σ w).ofWithMetric.1 - f (σ u).ofWithMetric.1| ≤
        |f (σ v).ofWithMetric.1 - f (σ u).ofWithMetric.1| +
          |f (σ w).ofWithMetric.1 - f (σ v).ofWithMetric.1| := by
      have hsum : f (σ w).ofWithMetric.1 - f (σ u).ofWithMetric.1 =
          (f (σ v).ofWithMetric.1 - f (σ u).ofWithMetric.1) +
            (f (σ w).ofWithMetric.1 - f (σ v).ofWithMetric.1) := by ring
      rw [hsum]; exact abs_add_le _ _
    calc ENNReal.ofReal |f (σ w).ofWithMetric.1 - f (σ u).ofWithMetric.1|
        ≤ ENNReal.ofReal (|f (σ v).ofWithMetric.1 - f (σ u).ofWithMetric.1| +
            |f (σ w).ofWithMetric.1 - f (σ v).ofWithMetric.1|) := ENNReal.ofReal_le_ofReal htri
      _ = ENNReal.ofReal |f (σ v).ofWithMetric.1 - f (σ u).ofWithMetric.1| +
            ENNReal.ofReal |f (σ w).ofWithMetric.1 - f (σ v).ofWithMetric.1| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ Manifold.pathELength I2 σ u v + Manifold.pathELength I2 σ v w := add_le_add h1 h2
      _ = Manifold.pathELength I2 σ u w := Manifold.pathELength_add huv.le hvw.le

/-- **Calibration lower bound on intrinsic Riemannian distance**: for any two points `x, y` in
`TauCeti.WithMetric (conformalGradMetric₀ hΩ hf hf_pos)`,
`ENNReal.ofReal |f y - f x| ≤ Manifold.riemannianEDist I2 x y`. -/
theorem ofReal_abs_sub_le_riemannianEDist_conformalGradMetric₀ {Ω : Set E2} (hΩ : IsOpen Ω)
    {f : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖)
    (x y : TauCeti.WithMetric (conformalGradMetric₀ hΩ hf hf_pos)) :
    ENNReal.ofReal |f y.ofWithMetric.1 - f x.ofWithMetric.1| ≤
      Manifold.riemannianEDist I2 x y := by
  refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
  rw [← h0, ← h1]
  exact ofReal_abs_sub_le_pathELength_conformalGradMetric₀_piecewise hΩ hf hf_pos
    (.of_contMDiffOn zero_lt_one hγ)

/-- **Intrinsic `IsLengthMinimizer` property of calibrated level curves**: under the orthogonal
gradient hypotheses, any regular `C¹` level curve `Xstar` of `g` lifted to
`TauCeti.WithMetric (conformalGradMetric₀ hΩ hf hf_pos)` minimizes `Manifold.pathELength` among all
piecewise `C¹` fixed-endpoint curves in the manifold. -/
theorem isLengthMinimizer_conformalGradMetric₀ {Ω : Set E2} (hΩ : IsOpen Ω)
    {f g : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (horth : ∀ p ∈ Ω, inner ℝ (gradient f p) (gradient g p) = 0)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) (hg_pos : ∀ p ∈ Ω, 0 < ‖gradient g p‖)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn Ω Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = g (Xstar a)) :
    TauCeti.Manifold.IsLengthMinimizer I2
      (liftToWithMetric (conformalGradMetric₀ hΩ hf hf_pos) Xstar
        (isRegularC1CurveOn_iff.mp hXstar).1.le (isRegularC1CurveOn_iff.mp hXstar).2.2.1)
      a b := by
  obtain ⟨hab, hXc1, hmaps, _⟩ := isRegularC1CurveOn_iff.mp hXstar
  let m := conformalGradMetric₀ hΩ hf hf_pos
  let γ := liftToWithMetric m Xstar hab.le hmaps
  refine ⟨.of_contMDiffOn hab (contMDiffOn_liftToWithMetric m hab.le hmaps hXc1),
    fun σ hσ hσa hσb ↦ ?_⟩
  rw [pathELength_liftToWithMetric_conformalGradMetric₀ hΩ hf hf_pos hXstar.isC1CurveOn,
    weightedLength_eq_abs_sub_of_orthogonal_gradient hΩ hf hg horth hf_pos hg_pos hXstar hlevel]
  have ha : Xstar a = (σ a).ofWithMetric.1 := by
    rw [hσa]; exact (ofWithMetric_val_liftToWithMetric_of_mem m Xstar hab.le hmaps
      (left_mem_Icc.mpr hab.le)).symm
  have hb : Xstar b = (σ b).ofWithMetric.1 := by
    rw [hσb]; exact (ofWithMetric_val_liftToWithMetric_of_mem m Xstar hab.le hmaps
      (right_mem_Icc.mpr hab.le)).symm
  rw [ha, hb]; exact ofReal_abs_sub_le_pathELength_conformalGradMetric₀_piecewise hΩ hf hf_pos hσ

/-- **Minimizing metric-geodesic property on every subinterval**: along the lift `γ` of a regular
`C¹` level curve `Xstar` of `g` to `TauCeti.WithMetric (conformalGradMetric₀ hΩ hf hf_pos)`, every
subsegment `[u, v] ⊆ [a, b]` (`u ≤ v`) has `Manifold.pathELength` equal to the intrinsic Riemannian
distance `Manifold.riemannianEDist` between `γ u` and `γ v`. -/
theorem pathELength_subinterval_eq_riemannianEDist_conformalGradMetric₀ {Ω : Set E2} (hΩ : IsOpen Ω)
    {f g : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (horth : ∀ p ∈ Ω, inner ℝ (gradient f p) (gradient g p) = 0)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) (hg_pos : ∀ p ∈ Ω, 0 < ‖gradient g p‖)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn Ω Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = g (Xstar a))
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    let γ := liftToWithMetric (conformalGradMetric₀ hΩ hf hf_pos) Xstar
      (isRegularC1CurveOn_iff.mp hXstar).1.le (isRegularC1CurveOn_iff.mp hXstar).2.2.1
    Manifold.pathELength I2 γ u v = Manifold.riemannianEDist I2 (γ u) (γ v) := by
  intro γ
  obtain ⟨hab, hXc1, hmaps, hreg⟩ := isRegularC1CurveOn_iff.mp hXstar
  rcases huv.eq_or_lt with rfl | hlt
  · simp [Manifold.riemannianEDist_self]
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
  have hγ_uv : ContMDiffOn 𝓘(ℝ, ℝ) I2 1 γ (Icc u v) :=
    (contMDiffOn_liftToWithMetric _ hab.le hmaps hXc1).mono hsub
  have hX_uv : IsRegularC1CurveOn Ω Xstar u v := by
    refine ⟨hlt, hXc1.mono hsub, hmaps.mono_left hsub, fun t ht ↦ ?_⟩
    have hd : HasDerivWithinAt Xstar (derivWithin Xstar (Icc a b) t) (Icc u v) t :=
      ((hXc1.differentiableOn one_ne_zero t (hsub ht)).hasDerivWithinAt).mono hsub
    rw [hd.derivWithin (uniqueDiffOn_Icc hlt t ht)]; exact hreg t (hsub ht)
  have hlevel_uv : ∀ t ∈ Icc u v, g (Xstar t) = g (Xstar u) := fun t ht ↦
    (hlevel t (hsub ht)).trans (hlevel u hu).symm
  have hlen : Manifold.pathELength I2 γ u v = ENNReal.ofReal |f (Xstar v) - f (Xstar u)| := by
    rw [pathELength_conformalGradMetric₀_eq_ofReal_weightedLength hΩ hf hf_pos hlt.le hγ_uv,
      ← weightedLength_eq_abs_sub_of_orthogonal_gradient hΩ hf hg horth hf_pos hg_pos hX_uv
        hlevel_uv]
    congr 1; rw [weightedLength_def, weightedLength_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hlt.le] at ht
    have heq : EqOn (fun r ↦ (γ r).ofWithMetric.1) Xstar (Icc u v) := fun r hr ↦
      ofWithMetric_val_liftToWithMetric_of_mem _ Xstar hab.le hmaps (hsub hr)
    have h1 : (γ t).ofWithMetric.1 = Xstar t := heq ht
    rw [h1, derivWithin_congr heq h1]
  refine le_antisymm ?_ (Manifold.riemannianEDist_le_pathELength hγ_uv rfl rfl hlt.le)
  rw [hlen, ← ofWithMetric_val_liftToWithMetric_of_mem (conformalGradMetric₀ hΩ hf hf_pos) Xstar
      hab.le hmaps hv,
    ← ofWithMetric_val_liftToWithMetric_of_mem (conformalGradMetric₀ hΩ hf hf_pos) Xstar
      hab.le hmaps hu]
  exact ofReal_abs_sub_le_riemannianEDist_conformalGradMetric₀ hΩ hf hf_pos (γ u) (γ v)

/-- **Exact `riemannianEDist` realization on `[a, b]`**: the lifted regular `C¹` level curve `Xstar`
has `Manifold.pathELength` equal to `Manifold.riemannianEDist` between its endpoints. -/
theorem pathELength_eq_riemannianEDist_conformalGradMetric₀ {Ω : Set E2} (hΩ : IsOpen Ω)
    {f g : E2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (horth : ∀ p ∈ Ω, inner ℝ (gradient f p) (gradient g p) = 0)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) (hg_pos : ∀ p ∈ Ω, 0 < ‖gradient g p‖)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn Ω Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = g (Xstar a)) :
    let γ := liftToWithMetric (conformalGradMetric₀ hΩ hf hf_pos) Xstar
      (isRegularC1CurveOn_iff.mp hXstar).1.le (isRegularC1CurveOn_iff.mp hXstar).2.2.1
    Manifold.pathELength I2 γ a b = Manifold.riemannianEDist I2 (γ a) (γ b) :=
  pathELength_subinterval_eq_riemannianEDist_conformalGradMetric₀ hΩ hf hg horth hf_pos hg_pos
    hXstar hlevel (left_mem_Icc.mpr (isRegularC1CurveOn_iff.mp hXstar).1.le)
    (right_mem_Icc.mpr (isRegularC1CurveOn_iff.mp hXstar).1.le)
    (isRegularC1CurveOn_iff.mp hXstar).1.le

private theorem mgradient_smul_calib_withMetric {Ω : Set E2} (hΩ : IsOpen Ω) {f : E2 → ℝ}
    (hf2 : ContDiffOn ℝ 2 f Ω) (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) (α : ℝ)
    (x : TauCeti.WithMetric (conformalGradMetric₁ hΩ hf2 hf_pos)) :
    tangentSpaceCastModel I2 x.ofWithMetric
        (mfderiv I2 I2 TauCeti.WithMetric.ofWithMetric x
          (TauCeti.Manifold.mgradient I2 (fun y ↦ α * f y.ofWithMetric.1) x)) =
      α • (‖gradient f x.ofWithMetric.1‖ ^ 2)⁻¹ • gradient f x.ofWithMetric.1 ∧
      ‖TauCeti.Manifold.mgradient I2 (fun y ↦ α * f y.ofWithMetric.1) x‖ ^ 2 = α ^ 2 := by
  let m := conformalGradMetric₁ hΩ hf2 hf_pos; let p : E2 := x.ofWithMetric.1
  have hp : p ∈ Ω := x.ofWithMetric.2
  have hf_diff := (hf2.contDiffAt (hΩ.mem_nhds hp)).differentiableAt two_ne_zero
  let u₀ : E2 := α • (‖gradient f p‖ ^ 2)⁻¹ • gradient f p
  let w₀ : TangentSpace I2 x := mfderiv I2 I2 (TauCeti.WithMetric.toWithMetric m) x.ofWithMetric
    ((tangentSpaceCastModel I2 x.ofWithMetric).symm u₀)
  have hw₀_cast : tangentSpaceCastModel I2 x.ofWithMetric
      (mfderiv I2 I2 TauCeti.WithMetric.ofWithMetric x w₀) = u₀ := by
    change tangentSpaceCastModel I2 x.ofWithMetric (mfderiv I2 I2 TauCeti.WithMetric.ofWithMetric
      (TauCeti.WithMetric.toWithMetric m x.ofWithMetric)
      (mfderiv I2 I2 (TauCeti.WithMetric.toWithMetric m) x.ofWithMetric
        ((tangentSpaceCastModel I2 x.ofWithMetric).symm u₀))) = u₀
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      ContinuousLinearEquiv.apply_symm_apply]
  have hpos : 0 < ‖gradient f p‖ := hf_pos p hp; have hne : ‖gradient f p‖ ≠ 0 := hpos.ne'
  have hw₀_eq : w₀ = TauCeti.Manifold.mgradient I2 (fun y ↦ α * f y.ofWithMetric.1) x := by
    rw [TauCeti.Manifold.eq_mgradient_iff]; intro v
    rw [TauCeti.WithMetric.inner_def, conformalGradMetric₁_inner, hw₀_cast]
    have hinner : ‖gradient f p‖ ^ 2 * inner ℝ u₀ (tangentSpaceCastModel I2 x.ofWithMetric
        (mfderiv I2 I2 TauCeti.WithMetric.ofWithMetric x v)) = α * fderiv ℝ f p
          (tangentSpaceCastModel I2 x.ofWithMetric
            (mfderiv I2 I2 TauCeti.WithMetric.ofWithMetric x v)) := by
      simp only [u₀, real_inner_smul_left, inner_gradient_left]; field_simp [hne]
    rw [hinner]
    have hcomp1 : (fun y : TauCeti.WithMetric m ↦ α * f y.ofWithMetric.1) =
        ((fun z : E2 ↦ α * f z) ∘ (Subtype.val : (⟨Ω, hΩ⟩ : Opens E2) → E2)) ∘
          TauCeti.WithMetric.ofWithMetric := rfl
    rw [hcomp1, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
    have hmv_apply := DFunLike.congr_fun (mfderiv_comp x.ofWithMetric
      ((hf_diff.const_mul α).hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
      ((contMDiff_subtype_val (n := (∞ : ℕ∞ω)) (U := ⟨Ω, hΩ⟩)).mdifferentiableAt (by simp)))
      (mfderiv I2 I2 TauCeti.WithMetric.ofWithMetric x v)
    rw [TauCeti.Manifold.mfderiv_subtype_val] at hmv_apply
    change _ = (mfderiv I2 𝓘(ℝ) ((fun z : E2 ↦ α * f z) ∘ Subtype.val) x.ofWithMetric)
      (mfderiv I2 I2 TauCeti.WithMetric.ofWithMetric x v)
    rw [hmv_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    change _ = (mvfderiv I2 (fun z : E2 ↦ α * f z) p)
      ((NormedSpace.fromTangentSpace p).symm (tangentSpaceCastModel I2 x.ofWithMetric
        (mfderiv I2 I2 TauCeti.WithMetric.ofWithMetric x v)))
    rw [mvfderiv_eq_fderiv, (hf_diff.hasFDerivAt.const_mul α).fderiv]
    simp [NormedSpace.fromTangentSpace]
  refine ⟨hw₀_eq ▸ hw₀_cast, ?_⟩
  rw [← hw₀_eq, conformalGradMetric₁_norm, hw₀_cast]
  simp only [u₀, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_norm]
  field_simp [hne]; rw [sq_abs]

/-- **Levi-Civita geodesic theorem for constant-conformal-speed level curves**: if `f` is `C²` and
`g` is `C¹` on an open planar domain `Ω` with `⟪∇f, ∇g⟫ = 0`, `0 < ‖∇f‖`, and `0 < ‖∇g‖` on `Ω`,
and `Xstar` is a `C²` curve on `[a, b]` (`a < b`) in `Ω` lying in a level set of `g` with constant
conformal speed `‖∇f(Xstar t)‖ * ‖derivWithin Xstar (Icc a b) t‖ = c`, then its lift to
`TauCeti.WithMetric (conformalGradMetric₁ hΩ hf2 hf_pos)` satisfies
`TauCeti.Manifold.IsGeodesicCurveOn` on `Icc a b`. -/
theorem isGeodesicCurveOn_conformalGradMetric₁ {Ω : Set E2} (hΩ : IsOpen Ω)
    {f g : E2 → ℝ} (hf2 : ContDiffOn ℝ 2 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (horth : ∀ p ∈ Ω, inner ℝ (gradient f p) (gradient g p) = 0)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) (hg_pos : ∀ p ∈ Ω, 0 < ‖gradient g p‖)
    {Xstar : ℝ → E2} {a b c : ℝ} (hab : a < b)
    (hX2 : ContDiffOn ℝ 2 Xstar (Icc a b)) (hmaps : MapsTo Xstar (Icc a b) Ω)
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = g (Xstar a))
    (hspeed : ∀ t ∈ Icc a b, ‖gradient f (Xstar t)‖ * ‖derivWithin Xstar (Icc a b) t‖ = c) :
    TauCeti.Manifold.IsGeodesicCurveOn I2
      (liftToWithMetric (conformalGradMetric₁ hΩ hf2 hf_pos) Xstar hab.le hmaps) (Icc a b) := by
  classical
  let m := conformalGradMetric₁ hΩ hf2 hf_pos
  let γ := liftToWithMetric m Xstar hab.le hmaps
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hc_nonneg : 0 ≤ c := by
    rw [← hspeed a (left_mem_Icc.mpr hab.le)]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rcases hc_nonneg.eq_or_lt with rfl | hc_pos
  · have hd_zero : ∀ t ∈ Icc a b, derivWithin Xstar (Icc a b) t = 0 := fun t ht ↦
      norm_eq_zero.mp ((mul_eq_zero.mp (hspeed t ht)).resolve_left (hf_pos _ (hmaps ht)).ne')
    have hX_const : ∀ t ∈ Icc a b, Xstar t = Xstar a := fun t ht ↦ by
      refine (convex_Icc a b).is_const_of_fderivWithin_eq_zero
        (hX2.differentiableOn two_ne_zero) (fun s hs ↦ ?_) ht (left_mem_Icc.mpr hab.le)
      ext r
      have hfderiv := ((hX2.differentiableOn two_ne_zero s hs).hasDerivWithinAt).hasFDerivWithinAt
        |>.fderivWithin (hU s hs)
      change (fderivWithin ℝ Xstar (Icc a b) s 1) r = 0
      rw [hfderiv, ContinuousLinearMap.toSpanSingleton_apply_one, hd_zero s hs]; rfl
    have hγ_const : EqOn γ (fun _ ↦ γ a) (Icc a b) := fun t ht ↦ by
      ext1; ext1
      rw [ofWithMetric_val_liftToWithMetric_of_mem m Xstar hab.le hmaps ht,
        ofWithMetric_val_liftToWithMetric_of_mem m Xstar hab.le hmaps (left_mem_Icc.mpr hab.le),
        hX_const t ht]
    exact (TauCeti.Manifold.isGeodesicCurveOn_const hU (γ a)).congr hγ_const
  · have hf1 : ContDiffOn ℝ 1 f Ω := hf2.of_le one_le_two
    have hX_reg : IsRegularC1CurveOn Ω Xstar a b := by
      refine ⟨hab, hX2.of_le one_le_two, hmaps, fun t ht hzero ↦ ?_⟩
      have h := hspeed t ht; rw [hzero, norm_zero, mul_zero] at h; exact hc_pos.ne h
    have hγ_c2 : ContMDiffOn 𝓘(ℝ, ℝ) I2 2 γ (Icc a b) :=
      contMDiffOn_liftToWithMetric m hab.le hmaps hX2
    have hsign := regular_levelCurve_inner_sign hΩ hf1 hg horth hf_pos hg_pos hX_reg hlevel
    have hα_ex : ∃ α : ℝ, ∀ t ∈ Icc a b, derivWithin Xstar (Icc a b) t =
        α • (‖gradient f (Xstar t)‖ ^ 2)⁻¹ • gradient f (Xstar t) := by
      have hcol : ∀ t ∈ Icc a b, derivWithin Xstar (Icc a b) t =
          inner ℝ (gradient f (Xstar t)) (derivWithin Xstar (Icc a b) t) •
            (‖gradient f (Xstar t)‖ ^ 2)⁻¹ • gradient f (Xstar t) := fun t ht ↦
        eq_smul_of_inner_eq_zero (horth _ (hmaps ht))
          ((real_inner_comm _ _).trans (inner_gradient_derivWithin_eq_zero_of_level hΩ hg hab
            (hX2.of_le one_le_two) hmaps hlevel ht))
          (hg_pos _ (hmaps ht)) (hf_pos _ (hmaps ht))
      rcases hsign with hpos | hneg
      · exact ⟨c, fun t ht ↦ by rw [hcol t ht, hpos t ht, hspeed t ht]⟩
      · exact ⟨-c, fun t ht ↦ by rw [hcol t ht, hneg t ht, hspeed t ht]⟩
    obtain ⟨α, hX_deriv_eq⟩ := hα_ex
    let Fα : TauCeti.WithMetric m → ℝ := fun y ↦ α * f y.ofWithMetric.1
    have hFα_c2 : ContMDiff I2 𝓘(ℝ) 2 Fα := fun y ↦ by
      have hf_at : ContDiffAt ℝ 2 (fun z : E2 ↦ α * f z) y.ofWithMetric.1 :=
        contDiffAt_const.mul (hf2.contDiffAt (hΩ.mem_nhds y.ofWithMetric.2))
      have hcoord : ContMDiffAt I2 I2 2 (fun z : TauCeti.WithMetric m ↦ z.ofWithMetric.1) y :=
        (contMDiff_subtype_val.comp TauCeti.WithMetric.contMDiff_ofWithMetric) y
      exact hf_at.comp_contMDiffAt (f := fun z : TauCeti.WithMetric m ↦ z.ofWithMetric.1) hcoord
    let W : Π y : TauCeti.WithMetric m, TangentSpace I2 y := TauCeti.Manifold.mgradient I2 Fα
    have hW_c1 : ContMDiff I2 (ModelWithCorners.tangent I2) 1 (T% W) := by
      let _ : IsManifold I2 ((1 : ℕ∞ω) + 1) (TauCeti.WithMetric m) := by
        simpa only [one_add_one_eq_two] using
          (inferInstance : IsManifold I2 2 (TauCeti.WithMetric m))
      exact TauCeti.Manifold.contMDiff_mgradient (I := I2) (n := 1)
        (by simpa only [one_add_one_eq_two] using hFα_c2)
    have hW_geod : ∀ y : TauCeti.WithMetric m,
        CovariantDerivative.leviCivitaConnection I2 (TauCeti.WithMetric m) W y (W y) = 0 := by
      intro y; apply ext_inner_right ℝ; intro z
      rw [inner_zero_left, ← TauCeti.Manifold.hessian_def]
      exact TauCeti.Manifold.hessian_mgradient_eq_zero_of_eventually_norm_sq_eq_const (hFα_c2 y)
        (Eventually.of_forall fun q ↦ (mgradient_smul_calib_withMetric hΩ hf2 hf_pos α q).2) z
    have hvel_eq : ∀ t ∈ Icc a b,
        TauCeti.Manifold.curveVelocityWithin I2 γ (Icc a b) t = W (γ t) := fun t ht ↦ by
      apply (tangentSpaceCastModel I2 (γ t).ofWithMetric).injective
      have hmfd_id := TauCeti.WithMetric.mfderiv_ofWithMetric_apply (γ t)
      rw [← hmfd_id (TauCeti.Manifold.curveVelocityWithin I2 γ (Icc a b) t), ← hmfd_id (W (γ t)),
        tangentSpaceCastModel_curveVelocityWithin_withMetric (hU t ht)
          (hγ_c2.mdifferentiableOn two_ne_zero t ht),
        (mgradient_smul_calib_withMetric hΩ hf2 hf_pos α (γ t)).1]
      have heq_X : EqOn (fun r ↦ (γ r).ofWithMetric.1) Xstar (Icc a b) := fun r hr ↦
        ofWithMetric_val_liftToWithMetric_of_mem m Xstar hab.le hmaps hr
      have h1 : (γ t).ofWithMetric.1 = Xstar t := heq_X ht
      rw [derivWithin_congr heq_X h1, h1, hX_deriv_eq t ht]
    refine ⟨hU, hγ_c2, fun t ht ↦ ?_⟩
    have hcongr := eventually_nhdsWithin_of_forall (a := t) hvel_eq
    rw [CovariantDerivative.accelerationWithin_def,
      CovariantDerivative.alongCurveWithin_congr _ γ _ hcongr (hvel_eq t ht),
      CovariantDerivative.alongCurveWithin_pullback_curveVelocityWithin _ γ W (hU t ht)
        (hγ_c2.mdifferentiableOn two_ne_zero t ht) (hW_c1.mdifferentiable one_ne_zero (γ t)),
      hvel_eq t ht, hW_geod (γ t)]

/-- **Exact characterization of Levi-Civita geodesics among `C²` level curves**: for `a < b` and a
`C²` curve `Xstar` in `Ω` lying in a level set of `g`, its lift to
`TauCeti.WithMetric (conformalGradMetric₁ hΩ hf2 hf_pos)` satisfies `IsGeodesicCurveOn` on `Icc a b`
if and only if `Xstar` has constant conformal speed on `Icc a b`. -/
theorem isGeodesicCurveOn_conformalGradMetric₁_iff {Ω : Set E2} (hΩ : IsOpen Ω)
    {f g : E2 → ℝ} (hf2 : ContDiffOn ℝ 2 f Ω) (hg : ContDiffOn ℝ 1 g Ω)
    (horth : ∀ p ∈ Ω, inner ℝ (gradient f p) (gradient g p) = 0)
    (hf_pos : ∀ p ∈ Ω, 0 < ‖gradient f p‖) (hg_pos : ∀ p ∈ Ω, 0 < ‖gradient g p‖)
    {Xstar : ℝ → E2} {a b : ℝ} (hab : a < b)
    (hX2 : ContDiffOn ℝ 2 Xstar (Icc a b)) (hmaps : MapsTo Xstar (Icc a b) Ω)
    (hlevel : ∀ t ∈ Icc a b, g (Xstar t) = g (Xstar a)) :
    TauCeti.Manifold.IsGeodesicCurveOn I2
        (liftToWithMetric (conformalGradMetric₁ hΩ hf2 hf_pos) Xstar hab.le hmaps) (Icc a b) ↔
      ∃ c : ℝ, ∀ t ∈ Icc a b,
        ‖gradient f (Xstar t)‖ * ‖derivWithin Xstar (Icc a b) t‖ = c := by
  let m := conformalGradMetric₁ hΩ hf2 hf_pos; let γ := liftToWithMetric m Xstar hab.le hmaps
  refine ⟨fun hgeo ↦ ?_, fun ⟨c, hc⟩ ↦
    isGeodesicCurveOn_conformalGradMetric₁ hΩ hf2 hg horth hf_pos hg_pos hab hX2 hmaps hlevel hc⟩
  have hspeed_γ : ∀ t ∈ Icc a b,
      ‖TauCeti.Manifold.curveVelocityWithin I2 γ (Icc a b) t‖ =
        ‖gradient f (Xstar t)‖ * ‖derivWithin Xstar (Icc a b) t‖ := fun t ht ↦ by
    rw [conformalGradMetric₁_norm, tangentSpaceCastModel_curveVelocityWithin_withMetric
      (uniqueDiffOn_Icc hab t ht) (hgeo.mdifferentiableOn t ht)]
    have heq_X : EqOn (fun r ↦ (γ r).ofWithMetric.1) Xstar (Icc a b) := fun r hr ↦
      ofWithMetric_val_liftToWithMetric_of_mem m Xstar hab.le hmaps hr
    have h1 : (γ t).ofWithMetric.1 = Xstar t := heq_X ht
    rw [h1, derivWithin_congr heq_X h1]
  refine ⟨‖TauCeti.Manifold.curveVelocityWithin I2 γ (Icc a b) a‖, fun t ht ↦ ?_⟩
  rw [← hspeed_γ t ht]
  exact hgeo.norm_curveVelocityWithin_eq isPreconnected_Icc ht (left_mem_Icc.mpr hab.le)

end ConformalRiemannian

/-! ### Part 5: Sharpness Counterexamples -/

section Counterexamples

private theorem grad_coord0_eq (p : E2) :
    gradient (fun q : E2 ↦ q 0) p = euclid2 1 0 := by
  simpa using gradient_add_sep (F := id) (G := fun _ ↦ 0) (p := p)
    (hasDerivAt_id (p 0)) (hasDerivAt_const (p 1) 0)

private theorem grad_coord1_eq (p : E2) :
    gradient (fun q : E2 ↦ q 1) p = euclid2 0 1 := by
  simpa using gradient_add_sep (F := fun _ ↦ 0) (G := id) (p := p)
    (hasDerivAt_const (p 0) 0) (hasDerivAt_id (p 1))

private theorem norm_grad_coord0 (p : E2) : ‖gradient (fun q : E2 ↦ q 0) p‖ = 1 := by
  rw [grad_coord0_eq, norm_euclid2]; norm_num

private theorem norm_grad_coord1 (p : E2) : ‖gradient (fun q : E2 ↦ q 1) p‖ = 1 := by
  rw [grad_coord1_eq, norm_euclid2]; norm_num

/-- **Sharpness of non-backtracking for parameterized level curves**: there exist an open domain
`Ω ⊆ ℝ²`, smooth functions `f, g : ℝ² → ℝ` satisfying `⟪∇f, ∇g⟫ = 0`, `0 < ‖∇f‖`, and `0 < ‖∇g‖`
everywhere on `Ω`, a `C¹` level curve `Xstar` of `g` on `[0, 2]` with distinct endpoints
`Xstar 0 ≠ Xstar 2` (which reverses orientation at `t = 1 / 2`), and a regular `C¹` competitor `X`
on `[0, 2]` with the same endpoints such that `weightedLength ‖∇f‖ X 0 2 < weightedLength ‖∇f‖
Xstar 0 2`. -/
theorem exists_backtracking_levelCurve_weightedLength_gt :
    ∃ (Ω : Set E2) (f g : E2 → ℝ) (Xstar X : ℝ → E2),
      IsOpen Ω ∧ ContDiffOn ℝ 1 f Ω ∧ ContDiffOn ℝ 1 g Ω ∧
      (∀ p ∈ Ω, inner ℝ (gradient f p) (gradient g p) = 0) ∧
      (∀ p ∈ Ω, 0 < ‖gradient f p‖) ∧ (∀ p ∈ Ω, 0 < ‖gradient g p‖) ∧
      IsC1CurveOn Ω Xstar 0 2 ∧ Xstar 0 ≠ Xstar 2 ∧
      (∀ t ∈ Icc (0 : ℝ) 2, g (Xstar t) = g (Xstar 0)) ∧
      IsRegularC1CurveOn Ω X 0 2 ∧ X 0 = Xstar 0 ∧ X 2 = Xstar 2 ∧
      weightedLength (fun p ↦ ‖gradient f p‖) X 0 2 <
        weightedLength (fun p ↦ ‖gradient f p‖) Xstar 0 2 := by
  let f : E2 → ℝ := fun p ↦ p 0
  let g : E2 → ℝ := fun p ↦ p 1
  let Xstar : ℝ → E2 := fun t ↦ euclid2 (t ^ 2 - t) 0
  let X : ℝ → E2 := fun t ↦ euclid2 t 0
  have hXstar_deriv : ∀ t : ℝ, HasDerivAt Xstar (euclid2 (2 * t - 1) 0) t := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 - s) (2 * t - 1) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ s ^ 2 - s) (2 * t ^ (2 - 1) - 1) t :=
        (hasDerivAt_pow 2 t).sub (hasDerivAt_id t)
      simpa using hsub
    exact hasDerivAt_euclid2 hd (hasDerivAt_const t 0)
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (euclid2 1 0) t := fun t ↦
    hasDerivAt_euclid2 (hasDerivAt_id t) (hasDerivAt_const t 0)
  have hX_reg : IsRegularC1CurveOn univ X 0 2 :=
    isRegularC1CurveOn_of_hasDerivAt (by norm_num) (fun t _ ↦ hX_deriv t) continuousOn_const
      (mapsTo_univ _ _) fun _ _ h0 ↦ by
        have h := congrArg (fun p : E2 ↦ p 0) h0
        norm_num at h
  have hXstar_c1 : IsC1CurveOn univ Xstar 0 2 :=
    isC1CurveOn_of_hasDerivAt (by norm_num) (fun t _ ↦ hXstar_deriv t)
      (contDiff_euclid2 (n := 1) ((contDiff_const.mul contDiff_id).sub contDiff_const)
        contDiff_const).continuous.continuousOn (mapsTo_univ _ _)
  have hlen_X : weightedLength (fun p ↦ ‖gradient f p‖) X 0 2 = 2 := by
    rw [weightedLength_eq_integral_deriv _ _ (by norm_num)]
    have heq : (fun t : ℝ ↦ ‖gradient f (X t)‖ * ‖deriv X t‖) = fun _ ↦ (1 : ℝ) := funext fun t ↦ by
      rw [norm_grad_coord0, (hX_deriv t).deriv, norm_euclid2]; norm_num
    rw [heq, intervalIntegral.integral_const]; norm_num
  have hlen_Xstar : weightedLength (fun p ↦ ‖gradient f p‖) Xstar 0 2 = 5 / 2 := by
    rw [weightedLength_eq_integral_deriv _ _ (by norm_num)]
    have heq : (fun t : ℝ ↦ ‖gradient f (Xstar t)‖ * ‖deriv Xstar t‖) =
        fun t ↦ |2 * t - 1| := funext fun t ↦ by
      rw [norm_grad_coord0, (hXstar_deriv t).deriv, norm_euclid2]; simp [Real.sqrt_sq_eq_abs]
    rw [heq]
    have hint : ∀ u v : ℝ, IntervalIntegrable (fun t : ℝ ↦ |2 * t - 1|) volume u v := fun u v ↦
      ((continuous_const.mul continuous_id).sub continuous_const).abs.intervalIntegrable u v
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) 2)]
    have h1 : (∫ t in (0 : ℝ)..(1 / 2), |2 * t - 1|) = 1 / 4 := by
      have hcongr : EqOn (fun t : ℝ ↦ |2 * t - 1|) (fun t ↦ 1 - 2 * t) (uIcc 0 (1 / 2)) :=
        fun t ht ↦ by
          rw [uIcc_of_le (by norm_num)] at ht; dsimp only
          rw [abs_of_nonpos (by linarith [ht.2])]; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ t - t ^ 2) (f' := fun t : ℝ ↦ 1 - 2 * t) (a := 0) (b := 1 / 2)
        (fun t _ ↦ by
          have hd : HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (1 - 2 * t ^ (2 - 1)) t :=
            (hasDerivAt_id t).sub (hasDerivAt_pow 2 t)
          simpa using hd)
        ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      norm_num
    have h2 : (∫ t in (1 / 2 : ℝ)..2, |2 * t - 1|) = 9 / 4 := by
      have hcongr : EqOn (fun t : ℝ ↦ |2 * t - 1|) (fun t ↦ 2 * t - 1) (uIcc (1 / 2) 2) :=
        fun t ht ↦ by rw [uIcc_of_le (by norm_num)] at ht; exact abs_of_nonneg (by linarith [ht.1])
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ t ^ 2 - t) (f' := fun t : ℝ ↦ 2 * t - 1) (a := 1 / 2) (b := 2)
        (fun t _ ↦ by
          have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 - s) (2 * t ^ (2 - 1) - 1) t :=
            (hasDerivAt_pow 2 t).sub (hasDerivAt_id t)
          simpa using hd)
        (((continuous_const.mul continuous_id).sub continuous_const).intervalIntegrable _ _)]
      norm_num
    rw [h1, h2]; norm_num
  refine ⟨univ, f, g, Xstar, X, isOpen_univ,
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn,
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn,
    fun p _ ↦ by simp [grad_coord0_eq, grad_coord1_eq, f, g],
    fun p _ ↦ by rw [norm_grad_coord0]; exact zero_lt_one,
    fun p _ ↦ by rw [norm_grad_coord1]; exact zero_lt_one,
    hXstar_c1, ?_, fun _ _ ↦ by simp [g, Xstar], hX_reg,
    by ext i; fin_cases i <;> norm_num [X, Xstar],
    by ext i; fin_cases i <;> norm_num [X, Xstar], by linarith⟩
  intro h02; have hcoord := congrArg (fun p : E2 ↦ p 0) h02; norm_num [Xstar] at hcoord

/-- **Sharpness of constant conformal speed for the Levi-Civita geodesic ODE**: there exist smooth
`f, g : ℝ² → ℝ` on `Ω = univ` with `⟪∇f, ∇g⟫ = 0`, `0 < ‖∇f‖`, and `0 < ‖∇g‖`, and a regular,
injective `C²` curve `Xstar` on `[1, 2]` lying in `{g = 0}` whose lift to
`TauCeti.WithMetric (conformalGradMetric₁ ...)` minimizes arc length yet fails
`TauCeti.Manifold.IsGeodesicCurveOn` because its conformal speed is not constant. -/
theorem exists_nonconst_speed_regular_levelCurve_not_isGeodesicCurveOn :
    ∃ (f g : E2 → ℝ) (hf2 : ContDiffOn ℝ 2 f univ)
      (hf_pos : ∀ p ∈ (univ : Set E2), 0 < ‖gradient f p‖) (Xstar : ℝ → E2),
      ContDiffOn ℝ 1 g univ ∧ (∀ p ∈ (univ : Set E2), inner ℝ (gradient f p) (gradient g p) = 0) ∧
      (∀ p ∈ (univ : Set E2), 0 < ‖gradient g p‖) ∧ ContDiffOn ℝ 2 Xstar (Icc 1 2) ∧
      IsRegularC1CurveOn univ Xstar 1 2 ∧ (∀ t ∈ Icc (1 : ℝ) 2, g (Xstar t) = g (Xstar 1)) ∧
      ¬ TauCeti.Manifold.IsGeodesicCurveOn I2
        (liftToWithMetric (conformalGradMetric₁ isOpen_univ hf2 hf_pos) Xstar
          (by norm_num : (1 : ℝ) ≤ 2) (mapsTo_univ _ _)) (Icc 1 2) := by
  let f : E2 → ℝ := fun p ↦ p 0
  let g : E2 → ℝ := fun p ↦ p 1
  let Xstar : ℝ → E2 := fun t ↦ euclid2 (t ^ 2) 0
  have hf2 : ContDiffOn ℝ 2 f univ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have hg1 : ContDiffOn ℝ 1 g univ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hX_deriv : ∀ t : ℝ, HasDerivAt Xstar (euclid2 (2 * t) 0) t := fun t ↦
    hasDerivAt_euclid2 (by simpa using hasDerivAt_pow 2 t) (hasDerivAt_const t 0)
  have hX2 : ContDiffOn ℝ 2 Xstar (Icc 1 2) :=
    (contDiff_euclid2 (n := 2) (contDiff_id.pow 2) contDiff_const).contDiffOn
  have hX_reg : IsRegularC1CurveOn univ Xstar 1 2 :=
    isRegularC1CurveOn_of_hasDerivAt (by norm_num) (fun t _ ↦ hX_deriv t)
      (contDiff_euclid2 (n := 1) (contDiff_const.mul contDiff_id)
        contDiff_const).continuous.continuousOn
      (mapsTo_univ _ _) fun t ht h0 ↦ by
        have h := congrArg (fun p : E2 ↦ p 0) h0
        simp only [euclid2_zero, PiLp.zero_apply] at h
        linarith [ht.1]
  refine ⟨f, g, hf2, fun p _ ↦ by rw [norm_grad_coord0]; exact zero_lt_one, Xstar, hg1,
    fun p _ ↦ by simp [grad_coord0_eq, grad_coord1_eq, f, g],
    fun p _ ↦ by rw [norm_grad_coord1]; exact zero_lt_one, hX2, hX_reg, fun _ _ ↦ rfl, ?_⟩
  rw [isGeodesicCurveOn_conformalGradMetric₁_iff isOpen_univ hf2 hg1
    (fun p _ ↦ by simp [grad_coord0_eq, grad_coord1_eq, f, g])
    (fun p _ ↦ by rw [norm_grad_coord0]; exact zero_lt_one)
    (fun p _ ↦ by rw [norm_grad_coord1]; exact zero_lt_one)
    (by norm_num : (1 : ℝ) < 2) hX2 (mapsTo_univ _ _) (fun _ _ ↦ rfl)]
  rintro ⟨c, hc⟩
  have h1 := hc 1 ⟨le_rfl, by norm_num⟩
  have h2 := hc 2 ⟨by norm_num, le_rfl⟩
  rw [norm_grad_coord0, one_mul, (hX_deriv 1).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) 1 ⟨le_rfl, by norm_num⟩), norm_euclid2] at h1
  rw [norm_grad_coord0, one_mul, (hX_deriv 2).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) 2 ⟨by norm_num, le_rfl⟩), norm_euclid2] at h2
  have h1c : (2 : ℝ) = c := by
    rw [show (2 * 1 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
    exact h1
  have h2c : (4 : ℝ) = c := by
    rw [show (2 * 2 : ℝ) ^ 2 + 0 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2
    exact h2
  linarith

end Counterexamples

end Papers.arxiv_2202_00942
