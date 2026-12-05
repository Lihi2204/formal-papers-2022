module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ayatola Dramé, Ameth Ndiaye,
   Abdoul Salam Diallo, "2-Ruled Hypersurfaces in a Walker 4-Manifold", arXiv:2212.02121,
   https://arxiv.org/abs/2212.02121, DOI: https://doi.org/10.22190/FUMI221202005D. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.WalkerManifold
public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Strict Four-Dimensional Walker Manifolds, Levi-Civita Connection, and Ternary Cross Product

This module formalizes the ambient pseudo-Riemannian geometry of a strict four-dimensional Walker
manifold `(U, g_f)` on coordinates `(u₁, u₂, u₃, u₄) : Fin 4 → ℝ` (`arXiv:2212.02121`, Section 3),
grounded directly on `PaperLib.Geometry.PseudoRiemannian.WalkerManifold`:

- The neutral-signature `(2, 2)` Walker metric matrix `walkerMetric f x` (`\label{eq2.1}`), its
  explicit inverse `walkerInvMetric f x`, `det (walkerMetric f x) = 1`, non-degenerate bilinear
  pairing `walkerBilin f x`, and neutral orthogonal frame `walkerNeutralFrame f x`.
- Partial derivatives `walkerF3`, `walkerF4`, Christoffel symbols `walkerChristoffel f x`
  (`Γ²₃₃ = f₃`, `Γ¹₄₄ = f₄`, all others `0`), coordinate covariant derivative `walkerCovDeriv f`,
  torsion-freeness, metric compatibility, and `∇_{∂₃} ∂₃ = f₃ ∂₂`, `∇_{∂₄} ∂₄ = f₄ ∂₁`.
- The genuine manifold metric `walkerManifoldMetric`, its Walker four-manifold certification
  `isWalkerFourManifold_walkerManifoldMetric`, and the identification
  `walkerCovDeriv_eq_leviCivitaConnection_openVectorField` with the Levi-Civita connection of
  `walkerManifoldMetric`.
- The Walker de Sitter quadric `walkerSitterSpace`, hyperbolic quadric `walkerHyperbolicSpace`,
  and light cone `walkerLightCone` (`\label{eq2.2}`, `\label{eq2.4}`).
- The ternary Walker cross product `walkerCross f x u v w` (`\label{eq2.5}`), its determinant
  pairing identity, orthogonality to `u, v, w`, and self-pairing identity
  `g_f(N, N) = 2 G₁ G₃ + 2 G₂ G₄ + 2 f G₃ G₄ = det [g_f(v_i, v_j)]`.

## Main declarations

- `Papers.«arxiv-2212.02121».mkWalkerPt`
- `Papers.«arxiv-2212.02121».walkerMetric`, `Papers.«arxiv-2212.02121».walkerInvMetric`,
  `Papers.«arxiv-2212.02121».det_walkerMetric`,
  `Papers.«arxiv-2212.02121».walkerMetric_mul_walkerInvMetric`,
  `Papers.«arxiv-2212.02121».walkerBilin`, `Papers.«arxiv-2212.02121».walkerBilinForm`,
  `Papers.«arxiv-2212.02121».nondegenerate_walkerBilinForm`,
  `Papers.«arxiv-2212.02121».walkerNeutralFrame`
- `Papers.«arxiv-2212.02121».walkerF3`, `Papers.«arxiv-2212.02121».walkerF4`,
  `Papers.«arxiv-2212.02121».walkerChristoffel`,
  `Papers.«arxiv-2212.02121».walkerChristoffel_1_2_2`,
  `Papers.«arxiv-2212.02121».walkerChristoffel_0_3_3`,
  `Papers.«arxiv-2212.02121».walkerCovDeriv`,
  `Papers.«arxiv-2212.02121».walkerCovDeriv_e2_e2`,
  `Papers.«arxiv-2212.02121».walkerCovDeriv_e3_e3`
- `Papers.«arxiv-2212.02121».walkerManifoldMetric`,
  `Papers.«arxiv-2212.02121».isWalkerFourManifold_walkerManifoldMetric`,
  `Papers.«arxiv-2212.02121».leviCivitaConnection_walkerManifoldMetric_coordBasis`,
  `Papers.«arxiv-2212.02121».walkerCovDeriv_eq_leviCivitaConnection_openVectorField`
- `Papers.«arxiv-2212.02121».walkerSitterSpace`,
  `Papers.«arxiv-2212.02121».walkerHyperbolicSpace`,
  `Papers.«arxiv-2212.02121».walkerLightCone`
- `Papers.«arxiv-2212.02121».walkerCrossCofactor`,
  `Papers.«arxiv-2212.02121».walkerCrossCofactor_eq`,
  `Papers.«arxiv-2212.02121».walkerCross`,
  `Papers.«arxiv-2212.02121».walkerBilin_walkerCross`,
  `Papers.«arxiv-2212.02121».walkerBilin_walkerCross_self`

## Source correspondence

- `main.tex` (`arXiv:2212.02121`, Section 3):
  - `\label{eq2.1}`: `walkerMetric`, `walkerInvMetric`, `det_walkerMetric`, `walkerBilin`.
  - Section 3 Christoffel and Levi-Civita formulas (lines 221–228): `walkerChristoffel`,
    `walkerChristoffel_1_2_2`, `walkerChristoffel_0_3_3`, `walkerCovDeriv`,
    `walkerCovDeriv_e2_e2`, `walkerCovDeriv_e3_e3`,
    `walkerCovDeriv_eq_leviCivitaConnection_openVectorField`.
  - `\label{eq2.2}`, `\label{eq2.4}`: `walkerSitterSpace`, `walkerHyperbolicSpace`,
    `walkerLightCone`.
  - `\label{eq2.5}`: `walkerCross`, `walkerBilin_walkerCross`, `walkerBilin_walkerCross_self`.

## Source typography note

- In `main.tex:246-249` (which repeats `\label{eq2.2}` for both quadrics), the paper defines
  `‖u‖ = √(g_f(u, u))` and writes `‖u‖ = -1` for the hyperbolic quadric; `walkerHyperbolicSpace`
  uses the quadratic-form condition `g_f(u, u) = -1` (matching `\label{eq4.4}`).
-/

public section

noncomputable section

open scoped BigOperators ContDiff Manifold Matrix

namespace Papers.arxiv_2212_02121

section Coordinates

/-- Construct a coordinate point `(u₁, u₂, u₃, u₄)` in `Fin 4 → ℝ`. -/
def mkWalkerPt (u₁ u₂ u₃ u₄ : ℝ) : Fin 4 → ℝ := ![u₁, u₂, u₃, u₄]

/-- Definitional unfolding of `mkWalkerPt`. -/
theorem mkWalkerPt_def (u₁ u₂ u₃ u₄ : ℝ) : mkWalkerPt u₁ u₂ u₃ u₄ = ![u₁, u₂, u₃, u₄] := by rfl

@[simp, grind =] theorem mkWalkerPt_zero (u₁ u₂ u₃ u₄ : ℝ) :
    mkWalkerPt u₁ u₂ u₃ u₄ 0 = u₁ := by rfl
@[simp, grind =] theorem mkWalkerPt_one (u₁ u₂ u₃ u₄ : ℝ) :
    mkWalkerPt u₁ u₂ u₃ u₄ 1 = u₂ := by rfl
@[simp, grind =] theorem mkWalkerPt_two (u₁ u₂ u₃ u₄ : ℝ) :
    mkWalkerPt u₁ u₂ u₃ u₄ 2 = u₃ := by rfl
@[simp, grind =] theorem mkWalkerPt_three (u₁ u₂ u₃ u₄ : ℝ) :
    mkWalkerPt u₁ u₂ u₃ u₄ 3 = u₄ := by rfl

@[simp] theorem mkWalkerPt_eta (x : Fin 4 → ℝ) : mkWalkerPt (x 0) (x 1) (x 2) (x 3) = x := by
  ext i; fin_cases i <;> rfl

end Coordinates

section MetricAndInverse

/-- The strict Walker metric matrix `g_f` at `x = (u₁, u₂, u₃, u₄)` (`\label{eq2.1}`). -/
abbrev walkerMetric := PseudoRiemannian.walkerMetricMatrix

/-- Explicit inverse matrix `g_f⁻¹` of `walkerMetric f x`. -/
abbrev walkerInvMetric := PseudoRiemannian.walkerInvMetricMatrix

variable (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ)

/-- Definitional unfolding of `walkerMetric`. -/
theorem walkerMetric_def :
    walkerMetric f x = Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, f (x 2) (x 3)],
      ![0, 1, f (x 2) (x 3), 0]] :=
  PseudoRiemannian.walkerMetricMatrix_def f x

@[simp, grind =] theorem walkerMetric_00 : walkerMetric f x 0 0 = 0 := by
  rw [walkerMetric_def]; rfl
@[simp, grind =] theorem walkerMetric_01 : walkerMetric f x 0 1 = 0 := by
  rw [walkerMetric_def]; rfl
@[simp, grind =] theorem walkerMetric_02 : walkerMetric f x 0 2 = 1 := by
  rw [walkerMetric_def]; rfl
@[simp, grind =] theorem walkerMetric_03 : walkerMetric f x 0 3 = 0 := by
  rw [walkerMetric_def]; rfl
@[simp, grind =] theorem walkerMetric_10 : walkerMetric f x 1 0 = 0 := by
  rw [walkerMetric_def]; rfl
@[simp, grind =] theorem walkerMetric_11 : walkerMetric f x 1 1 = 0 := by
  rw [walkerMetric_def]; rfl
@[simp, grind =] theorem walkerMetric_12 : walkerMetric f x 1 2 = 0 := by
  rw [walkerMetric_def]; rfl
@[simp, grind =] theorem walkerMetric_13 : walkerMetric f x 1 3 = 1 := by
  rw [walkerMetric_def]; rfl
@[simp, grind =] theorem walkerMetric_20 : walkerMetric f x 2 0 = 1 := by
  rw [walkerMetric_def]; rfl
@[simp, grind =] theorem walkerMetric_21 : walkerMetric f x 2 1 = 0 := by
  rw [walkerMetric_def]; rfl
@[simp, grind =] theorem walkerMetric_22 : walkerMetric f x 2 2 = 0 := by
  rw [walkerMetric_def]; rfl
@[simp, grind =] theorem walkerMetric_23 : walkerMetric f x 2 3 = f (x 2) (x 3) := by
  rw [walkerMetric_def]; rfl
@[simp, grind =] theorem walkerMetric_30 : walkerMetric f x 3 0 = 0 := by
  rw [walkerMetric_def]; rfl
@[simp, grind =] theorem walkerMetric_31 : walkerMetric f x 3 1 = 1 := by
  rw [walkerMetric_def]; rfl
@[simp, grind =] theorem walkerMetric_32 : walkerMetric f x 3 2 = f (x 2) (x 3) := by
  rw [walkerMetric_def]; rfl
@[simp, grind =] theorem walkerMetric_33 : walkerMetric f x 3 3 = 0 := by
  rw [walkerMetric_def]; rfl

/-- Symmetry of the Walker metric matrix `walkerMetric f x`. -/
theorem isSymm_walkerMetric : (walkerMetric f x).IsSymm :=
  PseudoRiemannian.isSymm_walkerMetricMatrix f x

/-- Definitional unfolding of `walkerInvMetric`. -/
theorem walkerInvMetric_def :
    walkerInvMetric f x = Matrix.of ![![0, -f (x 2) (x 3), 1, 0], ![-f (x 2) (x 3), 0, 0, 1],
      ![1, 0, 0, 0], ![0, 1, 0, 0]] :=
  PseudoRiemannian.walkerInvMetricMatrix_def f x

@[simp, grind =] theorem walkerInvMetric_00 : walkerInvMetric f x 0 0 = 0 := by
  rw [walkerInvMetric_def]; rfl
@[simp, grind =] theorem walkerInvMetric_01 : walkerInvMetric f x 0 1 = -f (x 2) (x 3) := by
  rw [walkerInvMetric_def]; rfl
@[simp, grind =] theorem walkerInvMetric_02 : walkerInvMetric f x 0 2 = 1 := by
  rw [walkerInvMetric_def]; rfl
@[simp, grind =] theorem walkerInvMetric_03 : walkerInvMetric f x 0 3 = 0 := by
  rw [walkerInvMetric_def]; rfl
@[simp, grind =] theorem walkerInvMetric_10 : walkerInvMetric f x 1 0 = -f (x 2) (x 3) := by
  rw [walkerInvMetric_def]; rfl
@[simp, grind =] theorem walkerInvMetric_11 : walkerInvMetric f x 1 1 = 0 := by
  rw [walkerInvMetric_def]; rfl
@[simp, grind =] theorem walkerInvMetric_12 : walkerInvMetric f x 1 2 = 0 := by
  rw [walkerInvMetric_def]; rfl
@[simp, grind =] theorem walkerInvMetric_13 : walkerInvMetric f x 1 3 = 1 := by
  rw [walkerInvMetric_def]; rfl
@[simp, grind =] theorem walkerInvMetric_20 : walkerInvMetric f x 2 0 = 1 := by
  rw [walkerInvMetric_def]; rfl
@[simp, grind =] theorem walkerInvMetric_21 : walkerInvMetric f x 2 1 = 0 := by
  rw [walkerInvMetric_def]; rfl
@[simp, grind =] theorem walkerInvMetric_22 : walkerInvMetric f x 2 2 = 0 := by
  rw [walkerInvMetric_def]; rfl
@[simp, grind =] theorem walkerInvMetric_23 : walkerInvMetric f x 2 3 = 0 := by
  rw [walkerInvMetric_def]; rfl
@[simp, grind =] theorem walkerInvMetric_30 : walkerInvMetric f x 3 0 = 0 := by
  rw [walkerInvMetric_def]; rfl
@[simp, grind =] theorem walkerInvMetric_31 : walkerInvMetric f x 3 1 = 1 := by
  rw [walkerInvMetric_def]; rfl
@[simp, grind =] theorem walkerInvMetric_32 : walkerInvMetric f x 3 2 = 0 := by
  rw [walkerInvMetric_def]; rfl
@[simp, grind =] theorem walkerInvMetric_33 : walkerInvMetric f x 3 3 = 0 := by
  rw [walkerInvMetric_def]; rfl

/-- Symmetry of the inverse Walker metric matrix `walkerInvMetric f x`. -/
theorem isSymm_walkerInvMetric : (walkerInvMetric f x).IsSymm :=
  PseudoRiemannian.isSymm_walkerInvMetricMatrix f x

/-- Exact determinant of the Walker metric matrix: `det(walkerMetric f x) = 1`. -/
theorem det_walkerMetric : (walkerMetric f x).det = 1 :=
  PseudoRiemannian.det_walkerMetricMatrix f x

/-- The Walker metric matrix is nonsingular everywhere. -/
theorem det_walkerMetric_ne_zero : (walkerMetric f x).det ≠ 0 := by
  rw [det_walkerMetric]; exact one_ne_zero

/-- Right-inverse identity `walkerMetric f x * walkerInvMetric f x = 1`. -/
theorem walkerMetric_mul_walkerInvMetric : walkerMetric f x * walkerInvMetric f x = 1 :=
  PseudoRiemannian.walkerMetricMatrix_mul_walkerInvMetricMatrix f x

/-- Left-inverse identity `walkerInvMetric f x * walkerMetric f x = 1`. -/
theorem walkerInvMetric_mul_walkerMetric : walkerInvMetric f x * walkerMetric f x = 1 :=
  PseudoRiemannian.walkerInvMetricMatrix_mul_walkerMetricMatrix f x

/-- Matrix inverse formula `(walkerMetric f x)⁻¹ = walkerInvMetric f x`. -/
theorem inv_walkerMetric : (walkerMetric f x)⁻¹ = walkerInvMetric f x :=
  PseudoRiemannian.inv_walkerMetricMatrix f x

end MetricAndInverse

section BilinearPairing

/-- Symmetric Walker bilinear pairing `g_f(u, v) = u ⬝ᵥ (walkerMetric f x *ᵥ v)` on `Fin 4 → ℝ`. -/
abbrev walkerBilin := PseudoRiemannian.walkerBilin

/-- Explicit orthogonal basis of `Fin 4 → ℝ` exhibiting neutral signature `(+, +, -, -)` for
`walkerBilin f x`. -/
abbrev walkerNeutralFrame := PseudoRiemannian.walkerNeutralFrame

variable (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ)

/-- Definitional unfolding of `walkerBilin`. -/
theorem walkerBilin_def (u v : Fin 4 → ℝ) :
    walkerBilin f x u v = u ⬝ᵥ (walkerMetric f x *ᵥ v) :=
  PseudoRiemannian.walkerBilin_def f x u v

/-- Bundled `LinearMap.BilinForm` associated to `walkerMetric f x`. -/
def walkerBilinForm : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  Matrix.toBilin' (walkerMetric f x)

/-- Definitional unfolding of `walkerBilinForm`. -/
theorem walkerBilinForm_def : walkerBilinForm f x = Matrix.toBilin' (walkerMetric f x) := by rfl

/-- Evaluation of `walkerBilinForm` agrees with `walkerBilin`. -/
theorem walkerBilinForm_apply (u v : Fin 4 → ℝ) :
    walkerBilinForm f x u v = walkerBilin f x u v := by
  rw [walkerBilinForm_def, Matrix.toBilin'_apply', walkerBilin_def]

/-- Explicit coordinate expansion of `walkerBilin f x u v`. -/
theorem walkerBilin_eq (u v : Fin 4 → ℝ) :
    walkerBilin f x u v =
      u 0 * v 2 + u 2 * v 0 + u 1 * v 3 + u 3 * v 1 +
        f (x 2) (x 3) * (u 2 * v 3 + u 3 * v 2) :=
  (PseudoRiemannian.walkerBilin_eq f x u v).trans (by ring)

/-- Quadratic norm formula `g_f(u, u) = 2 u₁ u₃ + 2 u₂ u₄ + 2 f u₃ u₄`. -/
theorem walkerBilin_self (u : Fin 4 → ℝ) :
    walkerBilin f x u u =
      2 * u 0 * u 2 + 2 * u 1 * u 3 + 2 * f (x 2) (x 3) * u 2 * u 3 :=
  (PseudoRiemannian.walkerBilin_self f x u).trans (by ring)

/-- Symmetry of `walkerBilin`. -/
theorem walkerBilin_comm (u v : Fin 4 → ℝ) : walkerBilin f x u v = walkerBilin f x v u :=
  PseudoRiemannian.walkerBilin_comm f x u v

/-- Left linearity of `walkerBilin` with respect to addition. -/
theorem walkerBilin_add_left (u₁ u₂ v : Fin 4 → ℝ) :
    walkerBilin f x (u₁ + u₂) v = walkerBilin f x u₁ v + walkerBilin f x u₂ v :=
  PseudoRiemannian.walkerBilin_add_left f x u₁ u₂ v

/-- Right linearity of `walkerBilin` with respect to addition. -/
theorem walkerBilin_add_right (u v₁ v₂ : Fin 4 → ℝ) :
    walkerBilin f x u (v₁ + v₂) = walkerBilin f x u v₁ + walkerBilin f x u v₂ :=
  PseudoRiemannian.walkerBilin_add_right f x u v₁ v₂

/-- Left scalar linearity of `walkerBilin`. -/
theorem walkerBilin_smul_left (c : ℝ) (u v : Fin 4 → ℝ) :
    walkerBilin f x (c • u) v = c * walkerBilin f x u v :=
  PseudoRiemannian.walkerBilin_smul_left f x c u v

/-- Right scalar linearity of `walkerBilin`. -/
theorem walkerBilin_smul_right (c : ℝ) (u v : Fin 4 → ℝ) :
    walkerBilin f x u (c • v) = c * walkerBilin f x u v :=
  PseudoRiemannian.walkerBilin_smul_right f x c u v

/-- Left zero vanishing of `walkerBilin`. -/
@[grind =] theorem walkerBilin_zero_left (v : Fin 4 → ℝ) : walkerBilin f x 0 v = 0 :=
  PseudoRiemannian.walkerBilin_zero_left f x v

/-- Right zero vanishing of `walkerBilin`. -/
@[grind =] theorem walkerBilin_zero_right (u : Fin 4 → ℝ) : walkerBilin f x u 0 = 0 :=
  PseudoRiemannian.walkerBilin_zero_right f x u

/-- Symmetry of `walkerBilinForm`. -/
theorem isSymm_walkerBilinForm : (walkerBilinForm f x).IsSymm :=
  ⟨fun u v ↦ by simpa only [walkerBilinForm_apply] using walkerBilin_comm f x u v⟩

/-- Non-degeneracy of `walkerBilinForm` at every point `x`. -/
theorem nondegenerate_walkerBilinForm : (walkerBilinForm f x).Nondegenerate := by
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · have h1 : walkerMetric f x *ᵥ u = 0 := by
      ext i
      have hui := hu (Pi.single i 1)
      rw [walkerBilinForm_apply, walkerBilin_def, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, (isSymm_walkerMetric f x).eq] at hui
      simpa [dotProduct, Pi.single_apply] using hui
    have h2 := congrArg (walkerInvMetric f x *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, walkerInvMetric_mul_walkerMetric] using h2
  · have h1 : walkerMetric f x *ᵥ v = 0 := by
      ext i
      have hvi := hv (Pi.single i 1)
      rw [walkerBilinForm_apply, walkerBilin_def] at hvi
      simpa [dotProduct, Pi.single_apply] using hvi
    have h2 := congrArg (walkerInvMetric f x *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, walkerInvMetric_mul_walkerMetric] using h2

/-- Definitional unfolding of `walkerNeutralFrame`. -/
theorem walkerNeutralFrame_def :
    walkerNeutralFrame f x =
      ![ ![1, 0, 1, 0], ![-f (x 2) (x 3), 1, 0, 1], ![1, 0, -1, 0],
        ![f (x 2) (x 3), 1, 0, -1] ] :=
  PseudoRiemannian.walkerNeutralFrame_def f x

/-- Neutral signature `(2, 2)` orthogonality and self-pairings `+2, +2, -2, -2` of
`walkerNeutralFrame f x`. -/
theorem walkerBilin_walkerNeutralFrame (i j : Fin 4) :
    walkerBilin f x (walkerNeutralFrame f x i) (walkerNeutralFrame f x j) =
      match i, j with
      | 0, 0 => 2
      | 1, 1 => 2
      | 2, 2 => -2
      | 3, 3 => -2
      | _, _ => 0 := by
  have h := PseudoRiemannian.walkerBilin_walkerNeutralFrame f x i j
  change walkerBilin f x (walkerNeutralFrame f x i) (walkerNeutralFrame f x j) = _ at h
  rw [h]
  fin_cases i <;> fin_cases j <;> simp

end BilinearPairing

section LeviCivitaConnection

/-- Partial derivative `f₃ = ∂f(u₃, u₄)/∂u₃` evaluated at `x = (u₁, u₂, u₃, u₄)`. -/
abbrev walkerF3 := PseudoRiemannian.walkerF3

/-- Partial derivative `f₄ = ∂f(u₃, u₄)/∂u₄` evaluated at `x = (u₁, u₂, u₃, u₄)`. -/
abbrev walkerF4 := PseudoRiemannian.walkerF4

/-- Christoffel symbols `Γ^k_{ij}(x)` of the strict Walker metric `g_f`. -/
abbrev walkerChristoffel := PseudoRiemannian.walkerChristoffel

variable (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ)

/-- Definitional unfolding of `walkerF3`. -/
theorem walkerF3_def : walkerF3 f x = deriv (fun t ↦ f t (x 3)) (x 2) :=
  PseudoRiemannian.walkerF3_def f x

/-- Definitional unfolding of `walkerF4`. -/
theorem walkerF4_def : walkerF4 f x = deriv (fun t ↦ f (x 2) t) (x 3) :=
  PseudoRiemannian.walkerF4_def f x

/-- Coordinate partial derivative `∂_l g_{ij}(x)` of the Walker metric tensor. -/
def walkerMetricDeriv (l i j : Fin 4) : ℝ :=
  PseudoEuclidean.coordPartialScalar l (fun y ↦ walkerMetric f y i j) x

/-- Exact evaluation of `walkerMetricDeriv f x l i j` in all 64 coordinate slots. -/
theorem walkerMetricDeriv_eq (l i j : Fin 4) :
    walkerMetricDeriv f x l i j =
      if (l = 2 ∧ ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))) then walkerF3 f x
      else if (l = 3 ∧ ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))) then walkerF4 f x
      else 0 := by
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [walkerMetricDeriv, PseudoEuclidean.coordPartialScalar_def, walkerF3_def, walkerF4_def]

/-- Symmetry of `walkerMetricDeriv f x l i j` in `i, j`. -/
theorem walkerMetricDeriv_comm (l i j : Fin 4) :
    walkerMetricDeriv f x l i j = walkerMetricDeriv f x l j i := by
  simp only [walkerMetricDeriv_eq, and_comm, or_comm]

/-- Definitional unfolding of `walkerChristoffel`. -/
theorem walkerChristoffel_def (k i j : Fin 4) :
    walkerChristoffel f x k i j =
      if k = 1 ∧ i = 2 ∧ j = 2 then walkerF3 f x
      else if k = 0 ∧ i = 3 ∧ j = 3 then walkerF4 f x
      else 0 :=
  PseudoRiemannian.walkerChristoffel_def f x k i j

/-- Symmetry of the Walker Christoffel symbols in the lower indices `i, j`. -/
theorem walkerChristoffel_comm (k i j : Fin 4) :
    walkerChristoffel f x k i j = walkerChristoffel f x k j i :=
  PseudoRiemannian.walkerChristoffel_comm f x k i j

/-- Nonzero Christoffel symbol `Γ²₃₃ = f₃` (`\label{eq2.1}`, Section 3). -/
@[grind =] theorem walkerChristoffel_1_2_2 :
    walkerChristoffel f x 1 2 2 = walkerF3 f x :=
  PseudoRiemannian.walkerChristoffel_one_two_two f x

/-- Nonzero Christoffel symbol `Γ¹₄₄ = f₄` (`\label{eq2.1}`, Section 3). -/
@[grind =] theorem walkerChristoffel_0_3_3 :
    walkerChristoffel f x 0 3 3 = walkerF4 f x :=
  PseudoRiemannian.walkerChristoffel_zero_three_three f x

/-- Every Christoffel symbol of `g_f` other than `Γ²₃₃` and `Γ¹₄₄` vanishes identically. -/
theorem walkerChristoffel_eq_zero_of_ne {k i j : Fin 4}
    (h1 : ¬ (k = 1 ∧ i = 2 ∧ j = 2)) (h2 : ¬ (k = 0 ∧ i = 3 ∧ j = 3)) :
    walkerChristoffel f x k i j = 0 :=
  PseudoRiemannian.walkerChristoffel_eq_zero_of_ne f x h1 h2

/-- Coordinate Levi-Civita covariant derivative `(∇_X Y)^k(x)` of vector fields `X, Y` on `ℝ⁴`
with respect to the Walker metric `g_f`. -/
def walkerCovDeriv (X Y : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k ↦ ∑ i : Fin 4, X x i * PseudoEuclidean.coordPartial i Y x k +
    ∑ i : Fin 4, ∑ j : Fin 4, walkerChristoffel f x k i j * X x i * Y x j

/-- Simplification of `walkerCovDeriv` using only the two nonzero Christoffel symbols `Γ¹₄₄ = f₄`
and `Γ²₃₃ = f₃`. -/
theorem walkerCovDeriv_apply (X Y : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (k : Fin 4) :
    walkerCovDeriv f X Y x k =
      (∑ i : Fin 4, X x i * PseudoEuclidean.coordPartial i Y x k) +
        (if k = 0 then walkerF4 f x * X x 3 * Y x 3
         else if k = 1 then walkerF3 f x * X x 2 * Y x 2
         else 0) := by
  rw [walkerCovDeriv]; congr 1
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four]
  fin_cases k <;> simp [walkerChristoffel_eq_zero_of_ne]

/-- Standard coordinate basis vector field `∂_i` on `Fin 4 → ℝ`. -/
def coordBasisVec (i : Fin 4) : Fin 4 → ℝ := Pi.single i 1

/-- Definitional unfolding of `coordBasisVec`. -/
theorem coordBasisVec_def (i : Fin 4) : coordBasisVec i = Pi.single i 1 := by rfl

/-- Levi-Civita derivative `∇_{∂₃} ∂₃ = f₃ ∂₂` (Section 3, line 227). -/
theorem walkerCovDeriv_e2_e2 :
    walkerCovDeriv f (fun _ ↦ coordBasisVec 2) (fun _ ↦ coordBasisVec 2) x =
      walkerF3 f x • coordBasisVec 1 := by
  ext k; rw [walkerCovDeriv_apply]
  fin_cases k <;> simp [coordBasisVec]

/-- Levi-Civita derivative `∇_{∂₄} ∂₄ = f₄ ∂₁` (Section 3, line 227). -/
theorem walkerCovDeriv_e3_e3 :
    walkerCovDeriv f (fun _ ↦ coordBasisVec 3) (fun _ ↦ coordBasisVec 3) x =
      walkerF4 f x • coordBasisVec 0 := by
  ext k; rw [walkerCovDeriv_apply]
  fin_cases k <;> simp [coordBasisVec]

/-- Vanishing of `∇_{∂_i} ∂_j` for all `(i, j) ∉ {(2, 2), (3, 3)}`. -/
theorem walkerCovDeriv_coordBasis_eq_zero {i j : Fin 4}
    (hij2 : ¬ (i = 2 ∧ j = 2)) (hij3 : ¬ (i = 3 ∧ j = 3)) :
    walkerCovDeriv f (fun _ ↦ coordBasisVec i) (fun _ ↦ coordBasisVec j) x = 0 := by
  ext k; rw [walkerCovDeriv_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd ⟨rfl, rfl⟩ hij2
    | exact absurd ⟨rfl, rfl⟩ hij3
    | simp [coordBasisVec]

/-- Torsion-freeness of `walkerCovDeriv` on coordinate basis fields:
`∇_{∂_i} ∂_j = ∇_{∂_j} ∂_i`. -/
theorem walkerCovDeriv_coordBasis_symm (i j : Fin 4) :
    walkerCovDeriv f (fun _ ↦ coordBasisVec i) (fun _ ↦ coordBasisVec j) x =
      walkerCovDeriv f (fun _ ↦ coordBasisVec j) (fun _ ↦ coordBasisVec i) x := by
  ext k; simp only [walkerCovDeriv, PseudoEuclidean.coordPartial_const, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [walkerChristoffel_comm]; ring

/-- Metric compatibility of `walkerCovDeriv` on coordinate basis fields:
`∂_l (g_f(∂_i, ∂_j)) = g_f(∇_{∂_l} ∂_i, ∂_j) + g_f(∂_i, ∇_{∂_l} ∂_j)`. -/
theorem walkerCovDeriv_metric_compatible_coordBasis (l i j : Fin 4) :
    walkerMetricDeriv f x l i j =
      walkerBilin f x
        (walkerCovDeriv f (fun _ ↦ coordBasisVec l) (fun _ ↦ coordBasisVec i) x)
        (coordBasisVec j) +
      walkerBilin f x (coordBasisVec i)
        (walkerCovDeriv f (fun _ ↦ coordBasisVec l) (fun _ ↦ coordBasisVec j) x) := by
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [walkerMetricDeriv_eq, walkerCovDeriv_apply, walkerBilin_eq, coordBasisVec]

end LeviCivitaConnection

section ManifoldBridge

/-- Smooth nondegenerate Walker manifold metric on an open set `U : Opens (Fin 4 → ℝ)` with
smooth potential `f(u₃, u₄)`. -/
abbrev walkerManifoldMetric := PseudoRiemannian.walkerNondegenerateMetric

/-- Every local smooth Walker metric `walkerManifoldMetric U f hf` is a four-dimensional Walker
manifold in the sense of `PseudoRiemannian.IsWalkerFourManifold`. -/
theorem isWalkerFourManifold_walkerManifoldMetric
    (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (f : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U) :
    PseudoRiemannian.IsWalkerFourManifold (walkerManifoldMetric U f hf) :=
  PseudoRiemannian.isWalkerFourManifold_walkerNondegenerateMetric U f hf

/-- Coordinate basis covariant derivatives of `walkerManifoldMetric`:
`∇_{∂₃}∂₃ = f₃ ∂₂` (`∇_{∂₂}∂₂ = f₃ ∂₁` in 0-based indexing),
`∇_{∂₄}∂₄ = f₄ ∂₁` (`∇_{∂₃}∂₃ = f₄ ∂₀` in 0-based indexing), and all other combinations `0`. -/
theorem leviCivitaConnection_walkerManifoldMetric_coordBasis
    (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (f : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U) (x : U) (i j : Fin 4) :
    (walkerManifoldMetric U f hf).leviCivitaConnection
        (PseudoRiemannian.walkerOpenVectorField U (fun _ ↦ Pi.single j 1)) x (Pi.single i 1) =
      if i = 2 ∧ j = 2 then walkerF3 f (x : Fin 4 → ℝ) • Pi.single 1 1
      else if i = 3 ∧ j = 3 then walkerF4 f (x : Fin 4 → ℝ) • Pi.single 0 1
      else 0 :=
  PseudoRiemannian.leviCivitaConnection_walkerNondegenerateMetric_coordBasis U f hf x i j

private lemma coordPartial_eq_fderiv (i : Fin 4) {Y : (Fin 4 → ℝ) → Fin 4 → ℝ}
    {x₀ : Fin 4 → ℝ} (hY : DifferentiableAt ℝ Y x₀) :
    PseudoEuclidean.coordPartial i Y x₀ = fderiv ℝ Y x₀ (Pi.single i 1) := by
  have hupd : HasDerivAt (fun t : ℝ ↦ Function.update x₀ i t) (Pi.single i 1) (x₀ i) := by
    have heq : (fun t : ℝ ↦ Function.update x₀ i t) =
        fun t ↦ x₀ + (t - x₀ i) • Pi.single i 1 := by
      ext t j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [heq]
    have hsub : HasDerivAt (fun t : ℝ ↦ t - x₀ i) 1 (x₀ i) := by
      simpa using (hasDerivAt_id (x₀ i)).sub_const (x₀ i)
    simpa using (hsub.smul_const (Pi.single i (1 : ℝ))).const_add x₀
  have hcomp : HasDerivAt (fun t : ℝ ↦ Y (Function.update x₀ i t))
      (fderiv ℝ Y x₀ (Pi.single i 1)) (x₀ i) := by
    have hf0 : HasFDerivAt Y (fderiv ℝ Y x₀) (Function.update x₀ i (x₀ i)) := by
      simpa [Function.update_eq_self] using hY.hasFDerivAt
    exact hf0.comp_hasDerivAt (x₀ i) hupd
  rw [PseudoEuclidean.coordPartial_def]
  exact hcomp.deriv

/-- Identification of the coordinate covariant derivative `walkerCovDeriv f X Y x` with the
Levi-Civita connection of `walkerManifoldMetric U f hf` applied to
`PseudoRiemannian.walkerOpenVectorField U Y`. -/
theorem walkerCovDeriv_eq_leviCivitaConnection_openVectorField
    (U : TopologicalSpace.Opens (Fin 4 → ℝ)) (f : ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ f (x 2) (x 3)) U)
    {X Y : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : U}
    (hY : DifferentiableAt ℝ Y (x : Fin 4 → ℝ)) :
    walkerCovDeriv f X Y (x : Fin 4 → ℝ) =
      (walkerManifoldMetric U f hf).leviCivitaConnection
        (PseudoRiemannian.walkerOpenVectorField U Y) x (X (x : Fin 4 → ℝ)) := by
  let v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := X (x : Fin 4 → ℝ)
  have hlc := PseudoRiemannian.leviCivitaConnection_walkerNondegenerateMetric_openVectorField
    U f hf hY v
  change (walkerManifoldMetric U f hf).leviCivitaConnection
      (PseudoRiemannian.walkerOpenVectorField U Y) x (X (x : Fin 4 → ℝ)) = _ at hlc
  rw [hlc]
  have hX : X (x : Fin 4 → ℝ) = ∑ i : Fin 4, X (x : Fin 4 → ℝ) i • Pi.single i 1 := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hlin : fderiv ℝ Y (x : Fin 4 → ℝ) (X (x : Fin 4 → ℝ)) =
      ∑ i : Fin 4, X (x : Fin 4 → ℝ) i • PseudoEuclidean.coordPartial i Y (x : Fin 4 → ℝ) := by
    conv_lhs => rw [hX]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, coordPartial_eq_fderiv i hY]
  ext k
  rw [walkerCovDeriv_apply, Pi.add_apply, hlin, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  fin_cases k <;> simp <;> ring

end ManifoldBridge

section QuadricsAndCrossProduct

/-- Walker de Sitter quadric `S³₁(x) = {u ∈ ℝ⁴ | g_f(x)(u, u) = 1}` (`\label{eq2.2}`). -/
abbrev walkerSitterSpace (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  PseudoRiemannian.walkerDeSitterQuadric f x 1

/-- Walker hyperbolic quadric `H³₊(-1)(x) = {u ∈ ℝ⁴ | g_f(x)(u, u) = -1}` (`\label{eq2.2}`). -/
abbrev walkerHyperbolicSpace (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  PseudoRiemannian.walkerHyperbolicQuadric f x 1

/-- Walker light cone `LC(x) = {u ∈ ℝ⁴ | g_f(x)(u, u) = 0}` (`\label{eq2.4}`). -/
abbrev walkerLightCone := PseudoRiemannian.walkerLightCone

/-- Cofactor vector `D(u, v, w)` corresponding to expanding `det [∂₁ ∂₂ ∂₃ ∂₄; u; v; w]`
along the first row (`\label{eq2.5}`). -/
abbrev walkerCrossCofactor := PseudoRiemannian.walkerCrossCofactor

/-- Ternary Walker vector product `u ×_f v ×_f w = g_f⁻¹ D(u, v, w)` (`\label{eq2.5}`). -/
abbrev walkerCross := PseudoRiemannian.walkerCross

variable (f : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ)

@[grind =] theorem mem_walkerSitterSpace_iff {u : Fin 4 → ℝ} :
    u ∈ walkerSitterSpace f x ↔ walkerBilin f x u u = 1 := by
  simp [PseudoRiemannian.mem_walkerDeSitterQuadric_iff]

@[grind =] theorem mem_walkerHyperbolicSpace_iff {u : Fin 4 → ℝ} :
    u ∈ walkerHyperbolicSpace f x ↔ walkerBilin f x u u = -1 := by
  simp [PseudoRiemannian.mem_walkerHyperbolicQuadric_iff]

@[grind =] theorem mem_walkerLightCone_iff {u : Fin 4 → ℝ} :
    u ∈ walkerLightCone f x ↔ walkerBilin f x u u = 0 :=
  PseudoRiemannian.mem_walkerLightCone_iff f x u

/-- Definitional unfolding of `walkerCrossCofactor`. -/
theorem walkerCrossCofactor_def (u v w : Fin 4 → ℝ) :
    walkerCrossCofactor u v w = fun k : Fin 4 ↦
      (-1 : ℝ) ^ (k : ℕ) * Matrix.det (Matrix.submatrix ![u, v, w] id (Fin.succAbove k)) :=
  PseudoRiemannian.walkerCrossCofactor_def u v w

private lemma walkerCrossCofactor_expand (u v w : Fin 4 → ℝ) (k : Fin 4) :
    walkerCrossCofactor u v w k = (-1 : ℝ) ^ (k : ℕ) * (
      u (k.succAbove 0) * v (k.succAbove 1) * w (k.succAbove 2) -
      u (k.succAbove 0) * v (k.succAbove 2) * w (k.succAbove 1) -
      u (k.succAbove 1) * v (k.succAbove 0) * w (k.succAbove 2) +
      u (k.succAbove 1) * v (k.succAbove 2) * w (k.succAbove 0) +
      u (k.succAbove 2) * v (k.succAbove 0) * w (k.succAbove 1) -
      u (k.succAbove 2) * v (k.succAbove 1) * w (k.succAbove 0)) := by
  rw [walkerCrossCofactor_def]
  dsimp only
  rw [Matrix.det_fin_three]
  rfl

/-- Explicit four-component coordinate formula for `walkerCrossCofactor u v w`. -/
theorem walkerCrossCofactor_eq (u v w : Fin 4 → ℝ) :
    walkerCrossCofactor u v w = fun i : Fin 4 ↦ match i with
      | 0 => u 1 * (v 2 * w 3 - v 3 * w 2) - u 2 * (v 1 * w 3 - v 3 * w 1) +
          u 3 * (v 1 * w 2 - v 2 * w 1)
      | 1 => -(u 0 * (v 2 * w 3 - v 3 * w 2) - u 2 * (v 0 * w 3 - v 3 * w 0) +
          u 3 * (v 0 * w 2 - v 2 * w 0))
      | 2 => u 0 * (v 1 * w 3 - v 3 * w 1) - u 1 * (v 0 * w 3 - v 3 * w 0) +
          u 3 * (v 0 * w 1 - v 1 * w 0)
      | 3 => -(u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
          u 2 * (v 0 * w 1 - v 1 * w 0)) := by
  ext i
  rw [walkerCrossCofactor_expand]
  fin_cases i <;> (dsimp only [Fin.succAbove]; norm_num; ring)

/-- Definitional unfolding of `walkerCross`. -/
theorem walkerCross_def (u v w : Fin 4 → ℝ) :
    walkerCross f x u v w = walkerInvMetric f x *ᵥ walkerCrossCofactor u v w :=
  PseudoRiemannian.walkerCross_def f x u v w

/-- Coordinate expansion of `walkerCross f x u v w`. -/
theorem walkerCross_apply (u v w : Fin 4 → ℝ) (i : Fin 4) :
    walkerCross f x u v w i =
      match i with
      | 0 => -f (x 2) (x 3) * walkerCrossCofactor u v w 1 + walkerCrossCofactor u v w 2
      | 1 => -f (x 2) (x 3) * walkerCrossCofactor u v w 0 + walkerCrossCofactor u v w 3
      | 2 => walkerCrossCofactor u v w 0
      | 3 => walkerCrossCofactor u v w 1 := by
  have h := PseudoRiemannian.walkerCross_apply f x u v w i
  change walkerCross f x u v w i = _ at h
  rw [h]
  fin_cases i <;> simp <;> ring

/-- Fundamental determinant pairing identity: `g_f(y, u ×_f v ×_f w) = det [y; u; v; w]`. -/
theorem walkerBilin_walkerCross (y u v w : Fin 4 → ℝ) :
    walkerBilin f x y (walkerCross f x u v w) =
      (Matrix.of ![y, u, v, w]).det := by
  rw [walkerBilin_comm]
  exact PseudoRiemannian.walkerBilin_walkerCross f x u v w y

/-- `walkerCross f x u v w` is `g_f`-orthogonal to `u`. -/
theorem walkerBilin_left_walkerCross (u v w : Fin 4 → ℝ) :
    walkerBilin f x u (walkerCross f x u v w) = 0 := by
  rw [walkerBilin_comm]
  exact PseudoRiemannian.walkerBilin_left_walkerCross f x u v w

/-- `walkerCross f x u v w` is `g_f`-orthogonal to `v`. -/
theorem walkerBilin_mid_walkerCross (u v w : Fin 4 → ℝ) :
    walkerBilin f x v (walkerCross f x u v w) = 0 := by
  rw [walkerBilin_comm]
  exact PseudoRiemannian.walkerBilin_mid_walkerCross f x u v w

/-- `walkerCross f x u v w` is `g_f`-orthogonal to `w`. -/
theorem walkerBilin_right_walkerCross (u v w : Fin 4 → ℝ) :
    walkerBilin f x w (walkerCross f x u v w) = 0 := by
  rw [walkerBilin_comm]
  exact PseudoRiemannian.walkerBilin_right_walkerCross f x u v w

/-- Self-pairing identity (`\label{eq3.8}`): for `G = u ×_f v ×_f w`,
`g_f(G, G) = 2 G₁ G₃ + 2 G₂ G₄ + 2 f G₃ G₄`. -/
theorem walkerBilin_walkerCross_self (u v w : Fin 4 → ℝ) :
    let G := walkerCross f x u v w
    walkerBilin f x G G = 2 * G 0 * G 2 + 2 * G 1 * G 3 + 2 * f (x 2) (x 3) * G 2 * G 3 :=
  walkerBilin_self f x (walkerCross f x u v w)

/-- Gram determinant identity: `g_f(u ×_f v ×_f w, u ×_f v ×_f w)` equals the determinant of the
`3 × 3` induced metric matrix `[g_f(v_i, v_j)]` for `(v₀, v₁, v₂) = (u, v, w)`. -/
theorem walkerBilin_walkerCross_self_eq_gramDet (u v w : Fin 4 → ℝ) :
    walkerBilin f x (walkerCross f x u v w) (walkerCross f x u v w) =
      (Matrix.of fun i j : Fin 3 ↦
        walkerBilin f x (![u, v, w] i) (![u, v, w] j)).det :=
  PseudoRiemannian.walkerBilin_walkerCross_self_eq_gramDet f x u v w

end QuadricsAndCrossProduct

end Papers.arxiv_2212_02121
