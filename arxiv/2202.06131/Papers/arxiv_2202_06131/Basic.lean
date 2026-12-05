module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Rotational $K^\alpha$-translators in Minkowski space", arXiv:2202.06131,
   https://arxiv.org/abs/2202.06131. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ambient Minkowski 3-Space, Rotational Parametrizations, and ODE Integration Engine

Foundational definitions and analytic tools for classifying spacelike and timelike rotational
$K^\alpha$-translators in three-dimensional Lorentz–Minkowski space
$\mathbb{R}_1^3 = (\mathbb{R}^3, dx^2 + dy^2 - dz^2)$, built directly on
`PseudoEuclidean.pseudoEuclideanSign`, `PseudoEuclidean.pseudoEuclideanInner`,
`PseudoEuclidean.firstFundForm`, `PseudoEuclidean.IsNonDegenerateAt`,
`PseudoEuclidean.IsUnitNormalAt`, and `PseudoEuclidean.gaussCurv`.

## Main declarations

- **Ambient Minkowski metric**: `minkowski3Sign`, `minkowski3Inner`, `minkowski3Inner_apply`,
  `hasDerivAt_minkowski3Inner`.
- **Causal character & $K^\alpha$-translators**: `IsSpacelikeSurfaceAt`,
  `IsTimelikeSurfaceAt`, `IsKAlphaTranslatorAt`, `IsSpacelikeKAlphaTranslatorOn`,
  `IsTimelikeKAlphaTranslatorOn`, `isKAlphaTranslatorAt_neg_normal_neg_speed`,
  `isKAlphaTranslatorAt_smul`.
- **Rotational surface parametrizations (`\eqref{p1}`, `\eqref{p21}`, `\eqref{p22}`,
  `\eqref{p3}`)**: `rotTimelikeAxisParam`, `rotSpacelikeAxisHyperbolicParam`,
  `rotSpacelikeAxisCosineParam`, `rotLightlikeAxisParam`.
- **Diagonal curvature & 1D ODE solvers**: `det_fin2_of_diag`, `gaussCurv_of_diag_forms`,
  `solve_rpow_ode_half`, `solve_rpow_ode_ne_half`, `eq_pos_or_neg_sqrt_of_sq_eq`,
  `exists_integral_eq_of_deriv_eq`.

## Source correspondence

- `main.tex` (`arXiv:2202.06131`):
  - Section 1, Definition 1.1: `IsKAlphaTranslatorAt`,
    `IsSpacelikeKAlphaTranslatorOn`, `IsTimelikeKAlphaTranslatorOn`,
    `isKAlphaTranslatorAt_neg_normal_neg_speed`.
  - Section 2: `minkowski3Sign`, `minkowski3Inner`, `IsSpacelikeSurfaceAt`,
    `IsTimelikeSurfaceAt`, `rotTimelikeAxisParam` (`\eqref{p1}`),
    `rotSpacelikeAxisHyperbolicParam` (`\eqref{p21}`),
    `rotSpacelikeAxisCosineParam` (`\eqref{p22}`), `rotLightlikeAxisParam` (`\eqref{p3}`).
  - Sections 3–4 ODE integration helpers: `solve_rpow_ode_half`, `solve_rpow_ode_ne_half`,
    `eq_pos_or_neg_sqrt_of_sq_eq`, `exists_integral_eq_of_deriv_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Interval

namespace Papers.arxiv_2202_06131

/-! ### 1. Lorentz–Minkowski 3-Space `ℝ₁³` -/

/-- Causal sign vector `![1, 1, -1]` of three-dimensional Lorentz–Minkowski space
`ℝ₁³ = (ℝ³, dx² + dy² - dz²)`. -/
def minkowski3Sign : Fin 3 → ℝ := PseudoEuclidean.pseudoEuclideanSign 3 1

/-- Definitional unfolding of `minkowski3Sign`. -/
theorem minkowski3Sign_def : minkowski3Sign = PseudoEuclidean.pseudoEuclideanSign 3 1 := rfl

@[simp, grind =] theorem minkowski3Sign_zero : minkowski3Sign 0 = 1 := by
  simp [minkowski3Sign]

@[simp, grind =] theorem minkowski3Sign_one : minkowski3Sign 1 = 1 := by
  simp [minkowski3Sign]

@[simp, grind =] theorem minkowski3Sign_two : minkowski3Sign 2 = -1 := by
  simp [minkowski3Sign]

/-- `minkowski3Sign` is a causal sign vector (`ε i ^ 2 = 1`). -/
theorem isCausalSignVec_minkowski3Sign : PseudoEuclidean.IsCausalSignVec minkowski3Sign :=
  PseudoEuclidean.isCausalSignVec_pseudoEuclideanSign 3 1

/-- Lorentz–Minkowski inner product `⟨u, v⟩ = u 0 * v 0 + u 1 * v 1 - u 2 * v 2` on `Fin 3 → ℝ`. -/
def minkowski3Inner (u v : Fin 3 → ℝ) : ℝ := PseudoEuclidean.pseudoEuclideanInner 3 1 u v

/-- Definitional unfolding of `minkowski3Inner`. -/
theorem minkowski3Inner_def (u v : Fin 3 → ℝ) :
    minkowski3Inner u v = PseudoEuclidean.pseudoEuclideanInner 3 1 u v := rfl

/-- Coordinate expansion of `minkowski3Inner`. -/
@[simp, grind =] theorem minkowski3Inner_apply (u v : Fin 3 → ℝ) :
    minkowski3Inner u v = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 := by
  rw [minkowski3Inner_def, PseudoEuclidean.pseudoEuclideanInner_def,
    PseudoEuclidean.signedInner_apply, Fin.sum_univ_three]
  change minkowski3Sign 0 * u 0 * v 0 + minkowski3Sign 1 * u 1 * v 1 +
    minkowski3Sign 2 * u 2 * v 2 = _
  simp only [minkowski3Sign_zero, minkowski3Sign_one, minkowski3Sign_two]
  ring

/-- Symmetry `⟨u, v⟩ = ⟨v, u⟩` of `minkowski3Inner`. -/
theorem minkowski3Inner_comm (u v : Fin 3 → ℝ) : minkowski3Inner u v = minkowski3Inner v u :=
  PseudoEuclidean.signedInner_comm minkowski3Sign u v

/-- Left negation of `minkowski3Inner`. -/
theorem minkowski3Inner_neg_left (u v : Fin 3 → ℝ) :
    minkowski3Inner (-u) v = -minkowski3Inner u v :=
  PseudoEuclidean.signedInner_neg_left minkowski3Sign u v

/-- Right negation of `minkowski3Inner`. -/
theorem minkowski3Inner_neg_right (u v : Fin 3 → ℝ) :
    minkowski3Inner u (-v) = -minkowski3Inner u v :=
  PseudoEuclidean.signedInner_neg_right minkowski3Sign u v

/-- Left scalar multiplication of `minkowski3Inner`. -/
theorem minkowski3Inner_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    minkowski3Inner (c • u) v = c * minkowski3Inner u v :=
  PseudoEuclidean.signedInner_smul_left minkowski3Sign c u v

/-- Right scalar multiplication of `minkowski3Inner`. -/
theorem minkowski3Inner_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    minkowski3Inner u (c • v) = c * minkowski3Inner u v :=
  PseudoEuclidean.signedInner_smul_right minkowski3Sign c u v

/-- Product rule for differentiating `minkowski3Inner` along curves `ℝ → Fin 3 → ℝ`. -/
theorem hasDerivAt_minkowski3Inner {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ minkowski3Inner (u s) (v s))
      (minkowski3Inner u' (v t) + minkowski3Inner (u t) v') t :=
  PseudoEuclidean.hasDerivAt_signedInner minkowski3Sign hu hv

/-! ### 2. Causal Character and `K^α`-Translators -/

section CausalAndTranslators

variable (α : ℝ) (v : Fin 3 → ℝ) (Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ) (x : Fin 2 → ℝ)

/-- A parametrized surface `Ψ` in `ℝ₁³` is **spacelike** at `x` if its induced first fundamental
form has strictly positive determinant `EG - F² > 0`. -/
def IsSpacelikeSurfaceAt : Prop :=
  0 < (PseudoEuclidean.firstFundForm minkowski3Sign Ψ x).det

theorem isSpacelikeSurfaceAt_def :
    IsSpacelikeSurfaceAt Ψ x = (0 < (PseudoEuclidean.firstFundForm minkowski3Sign Ψ x).det) := rfl

@[simp, grind =] theorem isSpacelikeSurfaceAt_iff :
    IsSpacelikeSurfaceAt Ψ x ↔ 0 < (PseudoEuclidean.firstFundForm minkowski3Sign Ψ x).det :=
  Iff.rfl

/-- A parametrized surface `Ψ` in `ℝ₁³` is **timelike** at `x` if its induced first fundamental
form has strictly negative determinant `EG - F² < 0`. -/
def IsTimelikeSurfaceAt : Prop :=
  (PseudoEuclidean.firstFundForm minkowski3Sign Ψ x).det < 0

theorem isTimelikeSurfaceAt_def :
    IsTimelikeSurfaceAt Ψ x = ((PseudoEuclidean.firstFundForm minkowski3Sign Ψ x).det < 0) := rfl

@[simp, grind =] theorem isTimelikeSurfaceAt_iff :
    IsTimelikeSurfaceAt Ψ x ↔ (PseudoEuclidean.firstFundForm minkowski3Sign Ψ x).det < 0 :=
  Iff.rfl

/-- Definition 1.1: `(Ψ, N)` is a **`K^α`-translator** with speed `v ∈ ℝ₁³` at
`x` if `Ψ` is non-degenerate at `x`, `N` is a unit normal field at `x`, `K(x) > 0`, and
`K(x) ^ α = ⟨N(x), v⟩`. -/
def IsKAlphaTranslatorAt : Prop :=
  PseudoEuclidean.IsNonDegenerateAt minkowski3Sign Ψ x ∧
    PseudoEuclidean.IsUnitNormalAt minkowski3Sign Ψ N x ∧
    0 < PseudoEuclidean.gaussCurv minkowski3Sign Ψ N x ∧
    (PseudoEuclidean.gaussCurv minkowski3Sign Ψ N x) ^ α = minkowski3Inner (N x) v

theorem isKAlphaTranslatorAt_def :
    IsKAlphaTranslatorAt α v Ψ N x =
      (PseudoEuclidean.IsNonDegenerateAt minkowski3Sign Ψ x ∧
        PseudoEuclidean.IsUnitNormalAt minkowski3Sign Ψ N x ∧
        0 < PseudoEuclidean.gaussCurv minkowski3Sign Ψ N x ∧
        (PseudoEuclidean.gaussCurv minkowski3Sign Ψ N x) ^ α = minkowski3Inner (N x) v) := rfl

@[simp, grind =] theorem isKAlphaTranslatorAt_iff :
    IsKAlphaTranslatorAt α v Ψ N x ↔
      PseudoEuclidean.IsNonDegenerateAt minkowski3Sign Ψ x ∧
        PseudoEuclidean.IsUnitNormalAt minkowski3Sign Ψ N x ∧
        0 < PseudoEuclidean.gaussCurv minkowski3Sign Ψ N x ∧
        (PseudoEuclidean.gaussCurv minkowski3Sign Ψ N x) ^ α = minkowski3Inner (N x) v :=
  Iff.rfl

/-- `(Ψ, N)` is a **spacelike `K^α`-translator** on `U` with speed `v`. -/
def IsSpacelikeKAlphaTranslatorOn (U : Set (Fin 2 → ℝ)) : Prop :=
  ∀ x ∈ U, IsSpacelikeSurfaceAt Ψ x ∧ IsKAlphaTranslatorAt α v Ψ N x

theorem isSpacelikeKAlphaTranslatorOn_def (U : Set (Fin 2 → ℝ)) :
    IsSpacelikeKAlphaTranslatorOn α v Ψ N U =
      (∀ x ∈ U, IsSpacelikeSurfaceAt Ψ x ∧ IsKAlphaTranslatorAt α v Ψ N x) := rfl

@[simp, grind =] theorem isSpacelikeKAlphaTranslatorOn_iff (U : Set (Fin 2 → ℝ)) :
    IsSpacelikeKAlphaTranslatorOn α v Ψ N U ↔
      ∀ x ∈ U, IsSpacelikeSurfaceAt Ψ x ∧ IsKAlphaTranslatorAt α v Ψ N x := Iff.rfl

/-- `(Ψ, N)` is a **timelike `K^α`-translator** on `U` with speed `v`. -/
def IsTimelikeKAlphaTranslatorOn (U : Set (Fin 2 → ℝ)) : Prop :=
  ∀ x ∈ U, IsTimelikeSurfaceAt Ψ x ∧ IsKAlphaTranslatorAt α v Ψ N x

theorem isTimelikeKAlphaTranslatorOn_def (U : Set (Fin 2 → ℝ)) :
    IsTimelikeKAlphaTranslatorOn α v Ψ N U =
      (∀ x ∈ U, IsTimelikeSurfaceAt Ψ x ∧ IsKAlphaTranslatorAt α v Ψ N x) := rfl

@[simp, grind =] theorem isTimelikeKAlphaTranslatorOn_iff (U : Set (Fin 2 → ℝ)) :
    IsTimelikeKAlphaTranslatorOn α v Ψ N U ↔
      ∀ x ∈ U, IsTimelikeSurfaceAt Ψ x ∧ IsKAlphaTranslatorAt α v Ψ N x := Iff.rfl

end CausalAndTranslators

theorem IsSpacelikeSurfaceAt.isNonDegenerateAt {Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ} {x : Fin 2 → ℝ}
    (h : IsSpacelikeSurfaceAt Ψ x) : PseudoEuclidean.IsNonDegenerateAt minkowski3Sign Ψ x :=
  ne_of_gt h

theorem IsTimelikeSurfaceAt.isNonDegenerateAt {Ψ : (Fin 2 → ℝ) → Fin 3 → ℝ} {x : Fin 2 → ℝ}
    (h : IsTimelikeSurfaceAt Ψ x) : PseudoEuclidean.IsNonDegenerateAt minkowski3Sign Ψ x :=
  ne_of_lt h

/-- Reversing the orientation `N ↦ -N` preserves the Gauss curvature of a surface in `ℝ₁³` and
negates the speed `v ↦ -v` in the `K^α`-translator equation. -/
theorem isKAlphaTranslatorAt_neg_normal_neg_speed {α : ℝ} {v : Fin 3 → ℝ}
    {Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ} {x : Fin 2 → ℝ} :
    IsKAlphaTranslatorAt α (-v) Ψ (-N) x ↔ IsKAlphaTranslatorAt α v Ψ N x := by
  have hK : PseudoEuclidean.gaussCurv minkowski3Sign Ψ (-N) x =
      PseudoEuclidean.gaussCurv minkowski3Sign Ψ N x := by
    rw [PseudoEuclidean.gaussCurv_neg]
    norm_num
  simp only [isKAlphaTranslatorAt_iff, PseudoEuclidean.isUnitNormalAt_neg, hK, Pi.neg_apply,
    minkowski3Inner_neg_left, minkowski3Inner_neg_right, neg_neg]

/-! ### 3. Rotational Surface Parametrizations -/

/-- Rotational surface with timelike axis `ℝ e₃` (`\eqref{p1}`):
`X(r, θ) = (r cos θ, r sin θ, f(r))`. -/
noncomputable def rotTimelikeAxisParam (f : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * Real.cos (x 1), x 0 * Real.sin (x 1), f (x 0)]

theorem rotTimelikeAxisParam_def (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotTimelikeAxisParam f x = ![x 0 * Real.cos (x 1), x 0 * Real.sin (x 1), f (x 0)] := rfl

@[simp, grind =] theorem rotTimelikeAxisParam_zero (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotTimelikeAxisParam f x 0 = x 0 * Real.cos (x 1) := rfl

@[simp, grind =] theorem rotTimelikeAxisParam_one (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotTimelikeAxisParam f x 1 = x 0 * Real.sin (x 1) := rfl

@[simp, grind =] theorem rotTimelikeAxisParam_two (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotTimelikeAxisParam f x 2 = f (x 0) := rfl

/-- Rotational surface with spacelike axis `ℝ e₁` and generating curve in the `xz`-plane
(`\eqref{p21}`): `X(r, θ) = (f(r), r sinh θ, r cosh θ)`. -/
noncomputable def rotSpacelikeAxisHyperbolicParam (f : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![f (x 0), x 0 * Real.sinh (x 1), x 0 * Real.cosh (x 1)]

theorem rotSpacelikeAxisHyperbolicParam_def (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotSpacelikeAxisHyperbolicParam f x =
      ![f (x 0), x 0 * Real.sinh (x 1), x 0 * Real.cosh (x 1)] := rfl

@[simp, grind =] theorem rotSpacelikeAxisHyperbolicParam_zero (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotSpacelikeAxisHyperbolicParam f x 0 = f (x 0) := rfl

@[simp, grind =] theorem rotSpacelikeAxisHyperbolicParam_one (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotSpacelikeAxisHyperbolicParam f x 1 = x 0 * Real.sinh (x 1) := rfl

@[simp, grind =] theorem rotSpacelikeAxisHyperbolicParam_two (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotSpacelikeAxisHyperbolicParam f x 2 = x 0 * Real.cosh (x 1) := rfl

/-- Rotational surface with spacelike axis `ℝ e₁` and generating curve in the `xy`-plane
(`\eqref{p22}`): `X(r, θ) = (f(r), r cosh θ, r sinh θ)`. -/
noncomputable def rotSpacelikeAxisCosineParam (f : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![f (x 0), x 0 * Real.cosh (x 1), x 0 * Real.sinh (x 1)]

theorem rotSpacelikeAxisCosineParam_def (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotSpacelikeAxisCosineParam f x =
      ![f (x 0), x 0 * Real.cosh (x 1), x 0 * Real.sinh (x 1)] := rfl

@[simp, grind =] theorem rotSpacelikeAxisCosineParam_zero (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotSpacelikeAxisCosineParam f x 0 = f (x 0) := rfl

@[simp, grind =] theorem rotSpacelikeAxisCosineParam_one (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotSpacelikeAxisCosineParam f x 1 = x 0 * Real.cosh (x 1) := rfl

@[simp, grind =] theorem rotSpacelikeAxisCosineParam_two (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotSpacelikeAxisCosineParam f x 2 = x 0 * Real.sinh (x 1) := rfl

/-- Rotational surface with lightlike axis `ℝ (e₂ + e₃)` (`\eqref{p3}`):
`X(r, t) = (2rt, f(r) + r - rt², f(r) - r - rt²)`. -/
def rotLightlikeAxisParam (f : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![2 * x 0 * x 1, f (x 0) + x 0 - x 0 * x 1 ^ 2, f (x 0) - x 0 - x 0 * x 1 ^ 2]

theorem rotLightlikeAxisParam_def (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotLightlikeAxisParam f x =
      ![2 * x 0 * x 1, f (x 0) + x 0 - x 0 * x 1 ^ 2, f (x 0) - x 0 - x 0 * x 1 ^ 2] := rfl

@[simp, grind =] theorem rotLightlikeAxisParam_zero (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotLightlikeAxisParam f x 0 = 2 * x 0 * x 1 := rfl

@[simp, grind =] theorem rotLightlikeAxisParam_one (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotLightlikeAxisParam f x 1 = f (x 0) + x 0 - x 0 * x 1 ^ 2 := rfl

@[simp, grind =] theorem rotLightlikeAxisParam_two (f : ℝ → ℝ) (x : Fin 2 → ℝ) :
    rotLightlikeAxisParam f x 2 = f (x 0) - x 0 - x 0 * x 1 ^ 2 := rfl

/-! ### 4. Diagonal `2 × 2` Fundamental Forms and Curvature Helper -/

/-- Determinant of a symmetric `2 × 2` matrix with zero off-diagonal entry equals the product of
its diagonal entries. -/
theorem det_fin2_of_diag {M : Matrix (Fin 2) (Fin 2) ℝ} (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) :
    M.det = M 0 0 * M 1 1 := by
  rw [Matrix.det_fin_two, h01, h10]; ring

/-- Gauss curvature formula for a surface with orthogonal coordinate curves (`g 0 1 = 0`) and
diagonal second fundamental form (`h 0 1 = h 1 0 = 0`). -/
theorem gaussCurv_of_diag_forms {Ψ N : (Fin 2 → ℝ) → Fin 3 → ℝ} {x : Fin 2 → ℝ}
    (hg01 : PseudoEuclidean.firstFundForm minkowski3Sign Ψ x 0 1 = 0)
    (hh01 : PseudoEuclidean.secondFundForm minkowski3Sign Ψ N x 0 1 = 0)
    (hh10 : PseudoEuclidean.secondFundForm minkowski3Sign Ψ N x 1 0 = 0) :
    PseudoEuclidean.gaussCurv minkowski3Sign Ψ N x =
      minkowski3Inner (N x) (N x) *
        (PseudoEuclidean.secondFundForm minkowski3Sign Ψ N x 0 0 *
          PseudoEuclidean.secondFundForm minkowski3Sign Ψ N x 1 1) /
        (PseudoEuclidean.firstFundForm minkowski3Sign Ψ x 0 0 *
          PseudoEuclidean.firstFundForm minkowski3Sign Ψ x 1 1) := by
  have hg10 : PseudoEuclidean.firstFundForm minkowski3Sign Ψ x 1 0 = 0 := by
    rw [PseudoEuclidean.firstFundForm_comm, hg01]
  rw [PseudoEuclidean.gaussCurv_def,
    det_fin2_of_diag hg01 hg10, det_fin2_of_diag hh01 hh10]
  rfl

/-! ### 5. Separable 1D ODE Integration Engine on Open Intervals -/

/-- Solves the separable ODE `u(r) ^ (-1) * u'(r) = c * r` (i.e. `u'(r) = c * r * u(r)`) for a
strictly positive differentiable function `u` on a nonempty open interval `Ioo a b`. -/
theorem solve_rpow_ode_half {a b c : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ u (Set.Ioo a b))
    (hpos : ∀ r ∈ Set.Ioo a b, 0 < u r)
    (hode : ∀ r ∈ Set.Ioo a b, u r ^ (-1 : ℝ) * deriv u r = c * r) :
    ∃ m : ℝ, 0 < m ∧ ∀ r ∈ Set.Ioo a b, u r = m * Real.exp (c * r ^ 2 / 2) := by
  let g : ℝ → ℝ := fun r ↦ u r * Real.exp (-c * r ^ 2 / 2)
  have hsq_diff : Differentiable ℝ (fun t : ℝ ↦ t ^ 2) := by
    simpa only [sq] using differentiable_id.fun_mul differentiable_id
  have hexp_diff : Differentiable ℝ (fun t : ℝ ↦ Real.exp (-c * t ^ 2 / 2)) :=
    ((hsq_diff.const_mul (-c)).div_const 2).exp
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo a b) := hdiff.mul hexp_diff.differentiableOn
  have hg_deriv : ∀ r ∈ Set.Ioo a b, deriv g r = 0 := by
    intro r hr
    have hu_at : HasDerivAt u (deriv u r) r :=
      (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    have hexp_inner : HasDerivAt (fun t ↦ -c * t ^ 2 / 2) (-c * r) r := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
        convert (hasDerivAt_id r).fun_mul (hasDerivAt_id r) using 1
        · ext t; exact sq t
        · simp only [id_eq]; ring
      convert ((h1.const_mul (-c)).div_const 2) using 1
      ring
    have hexp_at : HasDerivAt (fun t ↦ Real.exp (-c * t ^ 2 / 2))
        (Real.exp (-c * r ^ 2 / 2) * (-c * r)) r :=
      (Real.hasDerivAt_exp _).comp r hexp_inner
    have hg_at : HasDerivAt g
        (deriv u r * Real.exp (-c * r ^ 2 / 2) +
          u r * (Real.exp (-c * r ^ 2 / 2) * (-c * r))) r :=
      hu_at.fun_mul hexp_at
    rw [hg_at.deriv]
    have hu_ne : u r ≠ 0 := ne_of_gt (hpos r hr)
    have hode' : deriv u r = c * r * u r := by
      have h0 := hode r hr
      rw [Real.rpow_neg_one] at h0
      calc deriv u r = u r * ((u r)⁻¹ * deriv u r) := by
            rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
        _ = u r * (c * r) := by rw [h0]
        _ = c * r * u r := by ring
    rw [hode']
    ring
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hg_const : ∀ r ∈ Set.Ioo a b, g r = g ((a + b) / 2) := fun r hr ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hg_diff hg_deriv hr hmid
  refine ⟨g ((a + b) / 2), mul_pos (hpos _ hmid) (Real.exp_pos _), fun r hr ↦ ?_⟩
  have hgr : u r * Real.exp (-c * r ^ 2 / 2) = g ((a + b) / 2) := hg_const r hr
  calc u r = (u r * Real.exp (-c * r ^ 2 / 2)) * Real.exp (c * r ^ 2 / 2) := by
        rw [mul_assoc, ← Real.exp_add]
        have hsum : -c * r ^ 2 / 2 + c * r ^ 2 / 2 = 0 := by ring
        rw [hsum, Real.exp_zero, mul_one]
    _ = g ((a + b) / 2) * Real.exp (c * r ^ 2 / 2) := by rw [hgr]

/-- Solves the separable ODE `u(r) ^ ((α - 1) / α) * u'(r) = c * r` for `α ≠ 0`, `α ≠ 1 / 2`, and a
strictly positive differentiable function `u` on a nonempty open interval `Ioo a b`. -/
theorem solve_rpow_ode_ne_half {α a b c : ℝ} (hα : α ≠ 0) (hα2 : α ≠ 1 / 2) (hab : a < b)
    {u : ℝ → ℝ} (hdiff : DifferentiableOn ℝ u (Set.Ioo a b))
    (hpos : ∀ r ∈ Set.Ioo a b, 0 < u r)
    (hode : ∀ r ∈ Set.Ioo a b, u r ^ ((α - 1) / α) * deriv u r = c * r) :
    ∃ m : ℝ, ∀ r ∈ Set.Ioo a b,
      0 < m + (2 * α - 1) / (2 * α) * c * r ^ 2 ∧
        u r = (m + (2 * α - 1) / (2 * α) * c * r ^ 2) ^ (α / (2 * α - 1)) := by
  have h2α : 2 * α - 1 ≠ 0 := by intro h; apply hα2; linarith
  let p : ℝ := (2 * α - 1) / α
  have hp_ne : p ≠ 0 := div_ne_zero h2α hα
  let g : ℝ → ℝ := fun r ↦ u r ^ p - (2 * α - 1) / (2 * α) * c * r ^ 2
  have hsq_diff : Differentiable ℝ (fun t : ℝ ↦ t ^ 2) := by
    simpa only [sq] using differentiable_id.fun_mul differentiable_id
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo a b) := by
    refine DifferentiableOn.sub ?_ ?_
    · intro r hr
      have hu_at : HasDerivAt u (deriv u r) r :=
        (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
      exact ((hu_at.rpow_const (Or.inl (ne_of_gt (hpos r hr)))).differentiableAt
        ).differentiableWithinAt
    · exact (hsq_diff.const_mul ((2 * α - 1) / (2 * α) * c)).differentiableOn
  have hg_deriv : ∀ r ∈ Set.Ioo a b, deriv g r = 0 := by
    intro r hr
    have hu_at : HasDerivAt u (deriv u r) r :=
      (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    have hrpow_at : HasDerivAt (fun t ↦ u t ^ p) (p * u r ^ (p - 1) * deriv u r) r := by
      convert hu_at.rpow_const (Or.inl (ne_of_gt (hpos r hr))) using 1
      ring
    have hquad_at : HasDerivAt (fun t : ℝ ↦ (2 * α - 1) / (2 * α) * c * t ^ 2)
        ((2 * α - 1) / (2 * α) * c * (2 * r)) r := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
        convert (hasDerivAt_id r).fun_mul (hasDerivAt_id r) using 1
        · ext t; exact sq t
        · simp only [id_eq]; ring
      exact h1.const_mul ((2 * α - 1) / (2 * α) * c)
    rw [(hrpow_at.fun_sub hquad_at).deriv]
    have hp_sub : p - 1 = (α - 1) / α := by
      dsimp [p]; field_simp [hα]; ring
    rw [hp_sub]
    have hcoeff : p * (u r ^ ((α - 1) / α) * deriv u r) = (2 * α - 1) / α * (c * r) := by
      rw [hode r hr]
    calc p * u r ^ ((α - 1) / α) * deriv u r - (2 * α - 1) / (2 * α) * c * (2 * r)
        = p * (u r ^ ((α - 1) / α) * deriv u r) - (2 * α - 1) / (2 * α) * c * (2 * r) := by ring
      _ = (2 * α - 1) / α * (c * r) - (2 * α - 1) / (2 * α) * c * (2 * r) := by rw [hcoeff]
      _ = 0 := by field_simp [hα]; ring
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hg_const : ∀ r ∈ Set.Ioo a b, g r = g ((a + b) / 2) := fun r hr ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hg_diff hg_deriv hr hmid
  refine ⟨g ((a + b) / 2), fun r hr ↦ ?_⟩
  have hgr : u r ^ p = g ((a + b) / 2) + (2 * α - 1) / (2 * α) * c * r ^ 2 := by
    have h0 : g r = g ((a + b) / 2) := hg_const r hr
    change u r ^ p - (2 * α - 1) / (2 * α) * c * r ^ 2 = g ((a + b) / 2) at h0
    linarith
  have hpos_rhs : 0 < g ((a + b) / 2) + (2 * α - 1) / (2 * α) * c * r ^ 2 := by
    rw [← hgr]
    exact Real.rpow_pos_of_pos (hpos r hr) p
  refine ⟨hpos_rhs, ?_⟩
  have hinv : p⁻¹ = α / (2 * α - 1) := by dsimp [p]; rw [inv_div]
  calc u r = (u r ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv (le_of_lt (hpos r hr)) hp_ne).symm
    _ = (g ((a + b) / 2) + (2 * α - 1) / (2 * α) * c * r ^ 2) ^ (α / (2 * α - 1)) := by
      rw [hgr, hinv]

/-- On a connected open interval `Ioo a b`, a continuous function `g` with `g(r)² = φ(r) > 0`
has a single global sign: either `g(r) = √(φ(r))` everywhere or `g(r) = -√(φ(r))` everywhere. -/
theorem eq_pos_or_neg_sqrt_of_sq_eq {a b : ℝ} {g φ : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioo a b))
    (hsq : ∀ r ∈ Set.Ioo a b, g r ^ 2 = φ r ∧ 0 < φ r) :
    (∀ r ∈ Set.Ioo a b, g r = Real.sqrt (φ r)) ∨
      (∀ r ∈ Set.Ioo a b, g r = -Real.sqrt (φ r)) := by
  have hne : ∀ r ∈ Set.Ioo a b, g r ≠ 0 := by
    intro r hr h0
    obtain ⟨hs, hp⟩ := hsq r hr
    rw [h0] at hs
    linarith
  have hsign : (∀ r ∈ Set.Ioo a b, 0 < g r) ∨ (∀ r ∈ Set.Ioo a b, g r < 0) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨r₁, hr₁, hle⟩, ⟨r₂, hr₂, hge⟩⟩ := hnot
    have hlt₁ : g r₁ < 0 := lt_of_le_of_ne hle (hne r₁ hr₁)
    have hgt₂ : 0 < g r₂ := lt_of_le_of_ne hge (hne r₂ hr₂).symm
    rcases le_total r₁ r₂ with hr₁₂ | hr₂₁
    · have hsub : Set.Icc r₁ r₂ ⊆ Set.Ioo a b := Set.Icc_subset_Ioo hr₁.1 hr₂.2
      obtain ⟨r₀, hr₀, hzero⟩ := intermediate_value_Icc hr₁₂ (hg_cont.mono hsub)
        ⟨le_of_lt hlt₁, le_of_lt hgt₂⟩
      exact hne r₀ (hsub hr₀) hzero
    · have hsub : Set.Icc r₂ r₁ ⊆ Set.Ioo a b := Set.Icc_subset_Ioo hr₂.1 hr₁.2
      obtain ⟨r₀, hr₀, hzero⟩ := intermediate_value_Icc' hr₂₁ (hg_cont.mono hsub)
        ⟨le_of_lt hlt₁, le_of_lt hgt₂⟩
      exact hne r₀ (hsub hr₀) hzero
  rcases hsign with hpos | hneg
  · left
    intro r hr
    obtain ⟨hs, _⟩ := hsq r hr
    rw [← hs, Real.sqrt_sq (le_of_lt (hpos r hr))]
  · right
    intro r hr
    obtain ⟨hs, _⟩ := hsq r hr
    rw [← hs, Real.sqrt_sq_eq_abs, abs_of_neg (hneg r hr), neg_neg]

/-- Fundamental theorem of calculus on `Set.Ioo a b`: if `f` is differentiable on `Set.Ioo a b`
with continuous derivative `φ`, then `f(r) = c₀ + ∫ t in r₀..r, φ t` on `Set.Ioo a b`. -/
theorem exists_integral_eq_of_deriv_eq {a b r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo a b) {f φ : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hφ_cont : ContinuousOn φ (Set.Ioo a b))
    (hderiv : ∀ r ∈ Set.Ioo a b, deriv f r = φ r) :
    ∃ c₀ : ℝ, ∀ r ∈ Set.Ioo a b, f r = c₀ + ∫ t in r₀..r, φ t := by
  let g : ℝ → ℝ := fun r ↦ f r - ∫ t in r₀..r, φ t
  have hint_deriv : ∀ r ∈ Set.Ioo a b, HasDerivAt (fun s ↦ ∫ t in r₀..s, φ t) (φ r) r := by
    intro r hr
    have hnhds : Set.Ioo a b ∈ nhds r := isOpen_Ioo.mem_nhds hr
    have hsub : Set.uIcc r₀ r ⊆ Set.Ioo a b := by
      rcases le_total r₀ r with h | h
      · rw [Set.uIcc_of_le h]; exact Set.Icc_subset_Ioo hr₀.1 hr.2
      · rw [Set.uIcc_of_ge h]; exact Set.Icc_subset_Ioo hr.1 hr₀.2
    have hint : IntervalIntegrable φ MeasureTheory.volume r₀ r :=
      (hφ_cont.mono hsub).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter φ (nhds r) MeasureTheory.volume :=
      hφ_cont.stronglyMeasurableAtFilter isOpen_Ioo r hr
    have hcont_at : ContinuousAt φ r := hφ_cont.continuousAt hnhds
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo a b) := fun r hr ↦
    ((hf_diff r hr).sub (hint_deriv r hr).differentiableAt.differentiableWithinAt)
  have hg_deriv : ∀ r ∈ Set.Ioo a b, deriv g r = 0 := by
    intro r hr
    have hf_at : HasDerivAt f (deriv f r) r :=
      (hf_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    rw [(hf_at.fun_sub (hint_deriv r hr)).deriv, hderiv r hr, sub_self]
  have hg_const : ∀ r ∈ Set.Ioo a b, g r = g r₀ := fun r hr ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hg_diff hg_deriv hr hr₀
  refine ⟨g r₀, fun r hr ↦ ?_⟩
  have h0 : g r = g r₀ := hg_const r hr
  change f r - ∫ t in r₀..r, φ t = g r₀ at h0
  linarith

end Papers.arxiv_2202_06131
