module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, "Yamabe Solitons on Conformal
   Almost Contact Complex Riemannian Manifolds with Vertical Torse-Forming Vector Field",
   arXiv:2212.10982 (v1), https://arxiv.org/abs/2212.10982, DOI:
   https://doi.org/10.3390/axioms12010044. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10982.YamabeSoliton
public import PaperLib.Geometry.Contact.BMetricGMG
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hypersurface Example in `(ℝ^{2n+2}, J, G)` and Coordinate Functions

Formalization of Section 4 (`\section{Example}`, `\label{ExYS=Lee}`, `\label{ExSl=uvw}`,
`\label{ExSl=d}`) of Manev, `arXiv:2212.10982v1`:

1. **Ambient complex Riemannian manifold `(ℝ^{2n+2}, J, G)` and hypersurface `ℳ`**:
   - Ambient vector space `AmbientSpace n := (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)` with canonical
     complex structure `J(λ, μ) = (-μ, λ)` (`J² = -id`) and anti-Hermitian complex Riemannian
     metric `G((λ₁, μ₁), (λ₂, μ₂)) = -∑ᵢ λ₁ᵢ λ₂ᵢ + ∑ᵢ μ₁ᵢ μ₂ᵢ`.
   - Hypersurface `ℳ` determined by `G(Z, JZ) = 0`, `G(Z, Z) = cosh² t` (`t > 0`), time-like unit
     normal `N = (1 / cosh t) JZ` (`G(N, N) = -1`), and Reeb vector field
     `ξ = -JN = (1 / cosh t) Z` (`G(ξ, ξ) = 1`).
   - Lee forms `\label{ExYS=Lee}` (`θ = 0`, `θ^* = (2n / cosh t) η`, `ω = 0`) and `IsF5`
     classification (`F = F⁵`) for any `(2n+1)`-dimensional almost contact B-metric hypersurface
     satisfying the Gauss–Weingarten structure equation.

2. **Coordinate chart, functions `(u, v, w)`, and partial derivatives**:
   - Open coordinate chart `exampleCoordDomain n` in `ℝ^{2n+1}`, functions `(u, v, w)`
     (`\label{ExSl=uvw}`), ODE solution `ℓ(t) = -arctan(sinh t)` to `ℓ'(t) = -1 / cosh t`,
     smoothness, directional derivatives, and partial derivatives (`\label{ExSl=d}`).
   - The concrete B-metric structure and transformed `𝓕₁` characterization continue in
     `Papers.arxiv_2212_10982.CoordinateExample`.

## Main declarations

- `AmbientSpace`, `ambientComplexStructure`, `ambientComplexRiemannianMetric`: `(ℝ^{2n+2}, J, G)`.
- `hypersurfaceUnitNormal`, `hypersurfaceReeb`, `hypersurface_leeForms_and_isF5`: hypersurface
  geometry and `\label{ExYS=Lee}` + `IsF5`.
- `exampleCoordDomain`, `exampleU`, `exampleV`, `exampleW`: coordinate domain and
  `\label{ExSl=uvw}`.
- `hasDerivAt_exampleEll` (`ℓ'(t) = -1 / cosh t`), `contMDiff_exampleUVW`,
  `example_mvfderiv_apply`, and `example_partial_derivatives` (`\label{ExSl=d}`).

## Source correspondence

- `main.tex` (`arXiv:2212.10982v1`, Section 4, lines 773–856).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2212_10982

open TauCeti.Manifold

section AmbientAndHypersurface

/-- Ambient real vector space `ℝ^{2n+2} = ℝ^{n+1} × ℝ^{n+1}` (`main.tex` line 776). -/
abbrev AmbientSpace (n : ℕ) := (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)

/-- Canonical complex structure `J` on `ℝ^{2n+2}` defined by
`J(∂/∂x^i) = ∂/∂x^{n+i+1}`, `J(∂/∂x^{n+i+1}) = -∂/∂x^i`, i.e. `J(λ, μ) = (-μ, λ)`. -/
@[expose] def ambientComplexStructure (n : ℕ) : AmbientSpace n →ₗ[ℝ] AmbientSpace n where
  toFun X := (-X.2, X.1)
  map_add' X Y := by ext i <;> simp [add_comm]
  map_smul' r X := by ext i <;> simp

@[simp, grind =] theorem ambientComplexStructure_apply (n : ℕ) (lam mu : Fin (n + 1) → ℝ) :
    ambientComplexStructure n (lam, mu) = (-mu, lam) := by
  rfl

/-- `J² = -id` on `ℝ^{2n+2}`. -/
@[simp, grind =] theorem ambientComplexStructure_comp_self (n : ℕ) (X : AmbientSpace n) :
    ambientComplexStructure n (ambientComplexStructure n X) = -X := by
  rcases X with ⟨lam, mu⟩
  ext i <;> simp

/-- Canonical complex Riemannian (anti-Hermitian) metric `G` on `ℝ^{2n+2}`:
`G((λ₁, μ₁), (λ₂, μ₂)) = -∑_{i=1}^{n+1} λ₁ⁱ λ₂ⁱ + ∑_{i=1}^{n+1} μ₁ⁱ μ₂ⁱ`. -/
@[expose] def ambientComplexRiemannianMetric (n : ℕ) :
    LinearMap.BilinForm ℝ (AmbientSpace n) :=
  LinearMap.mk₂ ℝ
    (fun X Y ↦ -∑ i : Fin (n + 1), X.1 i * Y.1 i + ∑ i : Fin (n + 1), X.2 i * Y.2 i)
    (fun X₁ X₂ Y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring)
    (fun r X Y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]
      ring)
    (fun X Y₁ Y₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (fun r X Y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        ← Finset.mul_sum]
      ring)

@[simp, grind =] theorem ambientComplexRiemannianMetric_apply (n : ℕ) (X Y : AmbientSpace n) :
    ambientComplexRiemannianMetric n X Y =
      -∑ i : Fin (n + 1), X.1 i * Y.1 i + ∑ i : Fin (n + 1), X.2 i * Y.2 i := by
  rfl

/-- Symmetry of the ambient complex Riemannian metric `G`. -/
theorem ambientComplexRiemannianMetric_symm (n : ℕ) :
    (ambientComplexRiemannianMetric n).IsSymm := by
  refine ⟨fun X Y ↦ ?_⟩
  simp only [ambientComplexRiemannianMetric_apply, mul_comm]

/-- Nondegeneracy of the ambient complex Riemannian metric `G`. -/
theorem ambientComplexRiemannianMetric_nondegenerate (n : ℕ) :
    (ambientComplexRiemannianMetric n).Nondegenerate := by
  have hL : ∀ X : AmbientSpace n, (∀ Y : AmbientSpace n, ambientComplexRiemannianMetric n X Y = 0) →
      X = 0 := by
    intro X hX
    ext i
    · have h1 := hX (Pi.single i 1, 0)
      simp only [ambientComplexRiemannianMetric_apply, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, Pi.single_apply, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_eq_zero] at h1
      exact h1
    · have h2 := hX (0, Pi.single i 1)
      simp only [ambientComplexRiemannianMetric_apply, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, neg_zero, zero_add, Pi.single_apply, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h2
      exact h2
  exact ⟨hL, fun Y hY ↦ hL Y fun X ↦ by rw [(ambientComplexRiemannianMetric_symm n).eq]; exact hY X⟩

/-- Anti-Hermitian (Norden) compatibility `G(JX, JY) = -G(X, Y)` on `(ℝ^{2n+2}, J, G)`. -/
theorem ambientComplexRiemannianMetric_antiHermitian (n : ℕ) (X Y : AmbientSpace n) :
    ambientComplexRiemannianMetric n (ambientComplexStructure n X)
        (ambientComplexStructure n Y) =
      -ambientComplexRiemannianMetric n X Y := by
  rcases X with ⟨lam₁, mu₁⟩
  rcases Y with ⟨lam₂, mu₂⟩
  simp only [ambientComplexStructure_apply, ambientComplexRiemannianMetric_apply,
    Pi.neg_apply, neg_mul, mul_neg, neg_neg]
  ring

/-- `J`-symmetry `G(JX, Y) = G(X, JY)` on `(ℝ^{2n+2}, J, G)`. -/
theorem ambientComplexRiemannianMetric_J_apply (n : ℕ) (X Y : AmbientSpace n) :
    ambientComplexRiemannianMetric n (ambientComplexStructure n X) Y =
      ambientComplexRiemannianMetric n X (ambientComplexStructure n Y) := by
  rcases X with ⟨lam₁, mu₁⟩
  rcases Y with ⟨lam₂, mu₂⟩
  simp only [ambientComplexStructure_apply, ambientComplexRiemannianMetric_apply,
    Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Inner product `G(Z, JZ) = 2 ∑_{i=1}^{n+1} λⁱ μⁱ` for `Z = (λ, μ) ∈ ℝ^{2n+2}`.
The hypersurface `𝓜 ⊂ ℝ^{2n+2}` (`main.tex` line 787) is cut out by `G(Z, JZ) = 0` and
`G(Z, Z) = cosh² t`. -/
theorem ambientComplexRiemannianMetric_self_J_eq (n : ℕ) (Z : AmbientSpace n) :
    ambientComplexRiemannianMetric n Z (ambientComplexStructure n Z) =
      2 * ∑ i : Fin (n + 1), Z.1 i * Z.2 i := by
  rcases Z with ⟨lam, mu⟩
  simp only [ambientComplexStructure_apply, ambientComplexRiemannianMetric_apply,
    Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, mul_comm (mu _)]
  ring

/-- Time-like unit normal `N = (1 / cosh t) JZ` along the hypersurface `G(Z, Z) = cosh² t`
(`main.tex` line 791). -/
@[expose] def hypersurfaceUnitNormal (n : ℕ) (t : ℝ) (Z : AmbientSpace n) : AmbientSpace n :=
  (1 / Real.cosh t) • ambientComplexStructure n Z

/-- Reeb vector field `ξ = -JN` along the hypersurface (`main.tex` line 791). -/
@[expose] def hypersurfaceReeb (n : ℕ) (t : ℝ) (Z : AmbientSpace n) : AmbientSpace n :=
  -ambientComplexStructure n (hypersurfaceUnitNormal n t Z)

/-- `N = (1 / cosh t) JZ` is time-like unit: `G(N, N) = -1` whenever `G(Z, Z) = cosh² t`. -/
theorem hypersurfaceUnitNormal_norm (n : ℕ) (t : ℝ) (Z : AmbientSpace n)
    (hZ : ambientComplexRiemannianMetric n Z Z = Real.cosh t ^ 2) :
    ambientComplexRiemannianMetric n (hypersurfaceUnitNormal n t Z)
        (hypersurfaceUnitNormal n t Z) = -1 := by
  have hcosh : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  simp only [hypersurfaceUnitNormal, map_smul, LinearMap.smul_apply, smul_eq_mul,
    ambientComplexRiemannianMetric_antiHermitian, hZ]
  field_simp [hcosh]

/-- Along `G(Z, JZ) = 0` (`main.tex` line 787), the position vector `Z` is orthogonal to `N`:
`G(Z, N) = 0`. -/
theorem hypersurfaceUnitNormal_orthog_position (n : ℕ) (t : ℝ) (Z : AmbientSpace n)
    (hZJ : ambientComplexRiemannianMetric n Z (ambientComplexStructure n Z) = 0) :
    ambientComplexRiemannianMetric n Z (hypersurfaceUnitNormal n t Z) = 0 := by
  rw [hypersurfaceUnitNormal, map_smul, smul_eq_mul, hZJ, mul_zero]

/-- Explicit expression `ξ = -JN = (1 / cosh t) Z` for the Reeb vector field. -/
theorem hypersurfaceReeb_eq (n : ℕ) (t : ℝ) (Z : AmbientSpace n) :
    hypersurfaceReeb n t Z = (1 / Real.cosh t) • Z := by
  rw [hypersurfaceReeb, hypersurfaceUnitNormal, map_smul, ambientComplexStructure_comp_self,
    smul_neg, neg_neg]

/-- `G(ξ, ξ) = 1` whenever `G(Z, Z) = cosh² t`. -/
theorem hypersurfaceReeb_norm (n : ℕ) (t : ℝ) (Z : AmbientSpace n)
    (hZ : ambientComplexRiemannianMetric n Z Z = Real.cosh t ^ 2) :
    ambientComplexRiemannianMetric n (hypersurfaceReeb n t Z) (hypersurfaceReeb n t Z) = 1 := by
  have hcosh : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  simp only [hypersurfaceReeb_eq, map_smul, LinearMap.smul_apply, smul_eq_mul, hZ]
  field_simp [hcosh]

/-- Tangential hyperplane `N⊥ = {X ∈ ℝ^{2n+2} : G(X, N) = 0}` along the hypersurface
`G(Z, JZ) = 0`, `G(Z, Z) = cosh² t` (`main.tex` lines 787–798). -/
@[expose] def hypersurfaceTangentSubmodule (n : ℕ) (t : ℝ) (Z : AmbientSpace n) :
    Submodule ℝ (AmbientSpace n) where
  carrier := {X | ambientComplexRiemannianMetric n X (hypersurfaceUnitNormal n t Z) = 0}
  add_mem' {X Y} hX hY := by
    change ambientComplexRiemannianMetric n (X + Y) (hypersurfaceUnitNormal n t Z) = 0
    rw [map_add, LinearMap.add_apply, hX, hY, add_zero]
  zero_mem' := by
    change ambientComplexRiemannianMetric n 0 (hypersurfaceUnitNormal n t Z) = 0
    simp
  smul_mem' r {X} hX := by
    change ambientComplexRiemannianMetric n (r • X) (hypersurfaceUnitNormal n t Z) = 0
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hX, mul_zero]

/-- Along `G(Z, JZ) = 0`, the Reeb vector field `ξ = -JN = (1 / cosh t) Z` is tangent to the
hypersurface (`ξ ∈ N⊥`). -/
theorem hypersurfaceReeb_mem_tangentSubmodule (n : ℕ) (t : ℝ) (Z : AmbientSpace n)
    (hZJ : ambientComplexRiemannianMetric n Z (ambientComplexStructure n Z) = 0) :
    hypersurfaceReeb n t Z ∈ hypersurfaceTangentSubmodule n t Z := by
  change ambientComplexRiemannianMetric n (hypersurfaceReeb n t Z)
    (hypersurfaceUnitNormal n t Z) = 0
  rw [hypersurfaceReeb_eq, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hypersurfaceUnitNormal_orthog_position n t Z hZJ, mul_zero]

/-- Tangential `1`-form `η(X) = G(X, ξ)` on `N⊥`. -/
@[expose] def hypersurfaceEta (n : ℕ) (t : ℝ) (Z : AmbientSpace n) :
    Module.Dual ℝ (hypersurfaceTangentSubmodule n t Z) where
  toFun X := ambientComplexRiemannianMetric n X.1 (hypersurfaceReeb n t Z)
  map_add' X Y := by simp [map_add]
  map_smul' r X := by simp [map_smul]

/-- Tangential `(1, 1)`-tensor `φ X = JX - η(X) Jξ` on `N⊥` (`main.tex` line 795). -/
@[expose] def hypersurfacePhi (n : ℕ) (t : ℝ) (Z : AmbientSpace n)
    (hZ : ambientComplexRiemannianMetric n Z Z = Real.cosh t ^ 2) :
    hypersurfaceTangentSubmodule n t Z →ₗ[ℝ] hypersurfaceTangentSubmodule n t Z where
  toFun X :=
    ⟨ambientComplexStructure n X.1 -
        hypersurfaceEta n t Z X • ambientComplexStructure n (hypersurfaceReeb n t Z), by
      have hN : ambientComplexStructure n (hypersurfaceReeb n t Z) =
          hypersurfaceUnitNormal n t Z := by
        rw [hypersurfaceReeb, map_neg, ambientComplexStructure_comp_self, neg_neg]
      change ambientComplexRiemannianMetric n
        (ambientComplexStructure n X.1 -
          hypersurfaceEta n t Z X • ambientComplexStructure n (hypersurfaceReeb n t Z))
        (hypersurfaceUnitNormal n t Z) = 0
      have hJX : ambientComplexRiemannianMetric n (ambientComplexStructure n X.1)
          (hypersurfaceUnitNormal n t Z) = -hypersurfaceEta n t Z X := by
        rw [← hN, ambientComplexRiemannianMetric_antiHermitian]
        rfl
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hJX, hN, hypersurfaceUnitNormal_norm n t Z hZ]
      ring⟩
  map_add' X Y := by
    apply Subtype.ext
    ext i <;> simp [map_add, sub_add_sub_comm, add_smul]
  map_smul' r X := by
    apply Subtype.ext
    ext i <;> simp [map_smul, smul_sub, mul_smul]

/-- Ambient complex structure decomposition `JX = φ X + η(X) Jξ` on `N⊥` (`main.tex` line 795). -/
theorem ambientComplexStructure_eq_hypersurfacePhi_add (n : ℕ) (t : ℝ) (Z : AmbientSpace n)
    (hZ : ambientComplexRiemannianMetric n Z Z = Real.cosh t ^ 2)
    (X : hypersurfaceTangentSubmodule n t Z) :
    ambientComplexStructure n X.1 =
      (hypersurfacePhi n t Z hZ X).1 +
        hypersurfaceEta n t Z X • ambientComplexStructure n (hypersurfaceReeb n t Z) := by
  simp [hypersurfacePhi]

/-- `φ(ξ) = 0` on `N⊥`. -/
theorem hypersurfacePhi_ξ (n : ℕ) (t : ℝ) (Z : AmbientSpace n)
    (hZJ : ambientComplexRiemannianMetric n Z (ambientComplexStructure n Z) = 0)
    (hZ : ambientComplexRiemannianMetric n Z Z = Real.cosh t ^ 2) :
    hypersurfacePhi n t Z hZ
        ⟨hypersurfaceReeb n t Z, hypersurfaceReeb_mem_tangentSubmodule n t Z hZJ⟩ =
      0 := by
  apply Subtype.ext
  have hηξ : hypersurfaceEta n t Z
      ⟨hypersurfaceReeb n t Z, hypersurfaceReeb_mem_tangentSubmodule n t Z hZJ⟩ = 1 :=
    hypersurfaceReeb_norm n t Z hZ
  ext i <;> simp [hypersurfacePhi, hηξ]

/-- `η(φ X) = 0` on `N⊥`. -/
theorem hypersurfaceEta_φ (n : ℕ) (t : ℝ) (Z : AmbientSpace n)
    (hZJ : ambientComplexRiemannianMetric n Z (ambientComplexStructure n Z) = 0)
    (hZ : ambientComplexRiemannianMetric n Z Z = Real.cosh t ^ 2)
    (X : hypersurfaceTangentSubmodule n t Z) :
    hypersurfaceEta n t Z (hypersurfacePhi n t Z hZ X) = 0 := by
  change ambientComplexRiemannianMetric n
    (ambientComplexStructure n X.1 -
      hypersurfaceEta n t Z X • ambientComplexStructure n (hypersurfaceReeb n t Z))
    (hypersurfaceReeb n t Z) = 0
  have hN : ambientComplexStructure n (hypersurfaceReeb n t Z) =
      hypersurfaceUnitNormal n t Z := by
    rw [hypersurfaceReeb, map_neg, ambientComplexStructure_comp_self, neg_neg]
  have h1 : ambientComplexRiemannianMetric n (ambientComplexStructure n X.1)
      (hypersurfaceReeb n t Z) = 0 := by
    rw [ambientComplexRiemannianMetric_J_apply, hN]
    exact X.2
  have h2 : ambientComplexRiemannianMetric n (hypersurfaceUnitNormal n t Z)
      (hypersurfaceReeb n t Z) = 0 := by
    rw [(ambientComplexRiemannianMetric_symm n).eq]
    exact hypersurfaceReeb_mem_tangentSubmodule n t Z hZJ
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, h1, hN, h2]
  ring

/-- `φ² X = -X + η(X) ξ` on `N⊥` (`\label{str}`). -/
theorem hypersurfacePhi_apply_φ (n : ℕ) (t : ℝ) (Z : AmbientSpace n)
    (hZJ : ambientComplexRiemannianMetric n Z (ambientComplexStructure n Z) = 0)
    (hZ : ambientComplexRiemannianMetric n Z Z = Real.cosh t ^ 2)
    (X : hypersurfaceTangentSubmodule n t Z) :
    hypersurfacePhi n t Z hZ (hypersurfacePhi n t Z hZ X) =
      -X + hypersurfaceEta n t Z X •
        ⟨hypersurfaceReeb n t Z, hypersurfaceReeb_mem_tangentSubmodule n t Z hZJ⟩ := by
  apply Subtype.ext
  have hηφ := hypersurfaceEta_φ n t Z hZJ hZ X
  change ambientComplexStructure n
      (ambientComplexStructure n X.1 -
        hypersurfaceEta n t Z X • ambientComplexStructure n (hypersurfaceReeb n t Z)) -
      hypersurfaceEta n t Z (hypersurfacePhi n t Z hZ X) •
        ambientComplexStructure n (hypersurfaceReeb n t Z) =
    -X.1 + hypersurfaceEta n t Z X • hypersurfaceReeb n t Z
  rw [hηφ, zero_smul, sub_zero, map_sub, map_smul, ambientComplexStructure_comp_self,
    ambientComplexStructure_comp_self, smul_neg, sub_neg_eq_add]

/-- Induced B-metric compatibility `G(φ X, φ Y) = -G(X, Y) + η(X) η(Y)` on `N⊥` (`\label{g}`). -/
theorem hypersurfaceMetric_φ_φ (n : ℕ) (t : ℝ) (Z : AmbientSpace n)
    (hZ : ambientComplexRiemannianMetric n Z Z = Real.cosh t ^ 2)
    (X Y : hypersurfaceTangentSubmodule n t Z) :
    ambientComplexRiemannianMetric n
        (hypersurfacePhi n t Z hZ X).1 (hypersurfacePhi n t Z hZ Y).1 =
      -ambientComplexRiemannianMetric n X.1 Y.1 +
        hypersurfaceEta n t Z X * hypersurfaceEta n t Z Y := by
  have hN : ambientComplexStructure n (hypersurfaceReeb n t Z) =
      hypersurfaceUnitNormal n t Z := by
    rw [hypersurfaceReeb, map_neg, ambientComplexStructure_comp_self, neg_neg]
  have hJXN : ambientComplexRiemannianMetric n (ambientComplexStructure n X.1)
      (hypersurfaceUnitNormal n t Z) = -hypersurfaceEta n t Z X := by
    rw [← hN, ambientComplexRiemannianMetric_antiHermitian]
    rfl
  have hJYN : ambientComplexRiemannianMetric n (ambientComplexStructure n Y.1)
      (hypersurfaceUnitNormal n t Z) = -hypersurfaceEta n t Z Y := by
    rw [← hN, ambientComplexRiemannianMetric_antiHermitian]
    rfl
  change ambientComplexRiemannianMetric n
      (ambientComplexStructure n X.1 -
        hypersurfaceEta n t Z X • ambientComplexStructure n (hypersurfaceReeb n t Z))
      (ambientComplexStructure n Y.1 -
        hypersurfaceEta n t Z Y • ambientComplexStructure n (hypersurfaceReeb n t Z)) = _
  simp only [hN, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    ambientComplexRiemannianMetric_antiHermitian,
    (ambientComplexRiemannianMetric_symm n).eq (hypersurfaceUnitNormal n t Z),
    hJXN, hJYN, hypersurfaceUnitNormal_norm n t Z hZ]
  ring

/-- For any `(2n+1)`-dimensional almost contact B-metric hypersurface satisfying the
Gauss–Weingarten equation `(∇_X φ) Y = -(1 / cosh t)(g(X, φ Y) ξ + η(Y) φ X)`, the fundamental
tensor `F` and Lee forms satisfy `\label{ExYS=Lee}` (`θ = 0`, `θ^* = (2n / cosh t) η`, `ω = 0`)
and `IsF5 S` (`F = F⁵`). -/
theorem hypersurface_leeForms_and_isF5
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : AlmostContactBMetricStructure I M) (n : ℕ) (hn : 0 < n) (hdim : S.halfDim = n)
    (t : M → ℝ)
    (hcovPhi : ∀ (x : M) (X Y : TangentSpace I x),
      S.covDerivPhi x X Y =
        -(1 / Real.cosh (t x)) •
          (S.metric x X (S.φ x Y) • S.ξ x + S.η x Y • S.φ x X)) :
    (∀ (x : M) (Z : TangentSpace I x), S.leeFormOmega x Z = 0) ∧
    (∀ (x : M) (Z : TangentSpace I x), S.leeFormTheta x Z = 0) ∧
    (∀ (x : M) (Z : TangentSpace I x),
      S.leeFormThetaStar x Z = ((2 * (n : ℝ)) / Real.cosh (t x)) * S.η x Z) ∧
    S.IsF5 := by
  have hn1 : 1 ≤ S.halfDim := by omega
  have hn_ne : (S.halfDim : ℝ) ≠ 0 := by
    rw [hdim]
    exact Nat.cast_ne_zero.mpr hn.ne'
  have ⟨hF5, _, hθsξ⟩ :=
    S.isF5_of_covDerivPhi_eq hn1 (f := fun x ↦ 1 / Real.cosh (t x)) hcovPhi
  have hF : ∀ (x : M) (X Y W : TangentSpace I x),
      S.tensorF x X Y W =
        -(1 / Real.cosh (t x)) *
          (S.metric x X (S.φ x Y) * S.η x W + S.metric x X (S.φ x W) * S.η x Y) := by
    intro x X Y W
    have h5' := hF5
    rw [S.isF5_iff] at h5'
    rw [h5' x X Y W, S.gmgComponent_four, hθsξ x, hdim]
    field_simp [hn_ne]
  have hω : ∀ (x : M) (Z : TangentSpace I x), S.leeFormOmega x Z = 0 := by
    intro x Z
    rw [S.leeFormOmega_def, hF x (S.ξ x) (S.ξ x) Z]
    simp [S.metric_ξ_apply, S.η_φ]
  have hθ : ∀ (x : M) (Z : TangentSpace I x), S.leeFormTheta x Z = 0 := by
    intro x Z
    rw [S.leeFormTheta_def]
    let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x U V Z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have hcomp : B.comp (S.horizProj x) (S.horizProj x) =
        (-(1 / Real.cosh (t x)) * S.η x Z) • ((S.metric x).toBilinForm.compRight (S.φ x)) := by
      ext U V
      change S.tensorF x (S.horizProj x U) (S.horizProj x V) Z =
        (-(1 / Real.cosh (t x)) * S.η x Z) * S.metric x U (S.φ x V)
      rw [hF, S.η_horizProj, S.φ_horizProj, mul_zero, add_zero,
        S.horizProj_apply, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        S.metric_ξ_apply, S.η_φ, mul_zero, sub_zero]
      ring
    change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (B.comp (S.horizProj x) (S.horizProj x)) = 0
    rw [hcomp, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_compRight (S.metric.symm x), S.φ_def,
      (S.toAlmostContact x).trace_φ_eq_zero, mul_zero]
  have hθs : ∀ (x : M) (Z : TangentSpace I x),
      S.leeFormThetaStar x Z = ((2 * (n : ℝ)) / Real.cosh (t x)) * S.η x Z := by
    intro x Z
    rw [S.leeFormThetaStar_def]
    let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      LinearMap.mk₂ ℝ (fun U V ↦ S.tensorF x U V Z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have hcomp : B.compRight (S.φ x) =
        (-(1 / Real.cosh (t x)) * S.η x Z) •
          ((S.metric x).toBilinForm.compRight (S.φ x ∘ₗ S.φ x)) := by
      ext U V
      change S.tensorF x U (S.φ x V) Z =
        (-(1 / Real.cosh (t x)) * S.η x Z) * S.metric x U (S.φ x (S.φ x V))
      rw [hF, S.η_φ, mul_zero, add_zero]
      ring
    have hφ2 : S.φ x ∘ₗ S.φ x = -LinearMap.id + (S.η x).smulRight (S.ξ x) := by
      ext V
      simp [S.φ_apply_φ]
    have _ : Nonempty M := ⟨x⟩
    have hfin : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 2 * (S.halfDim : ℝ) + 1 := by
      have h := S.finrank_eq_two_mul_halfDim_add_one
      exact_mod_cast h
    have htr : (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
        ((S.metric x).toBilinForm.compRight (S.φ x ∘ₗ S.φ x)) = -(2 * (n : ℝ)) := by
      rw [LinearMap.BilinForm.metricTrace_compRight (S.metric.symm x), hφ2, map_add, map_neg,
        LinearMap.trace_id, LinearMap.trace_smulRight, S.η_ξ, hfin, hdim]
      ring
    change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (B.compRight (S.φ x)) = _
    rw [hcomp, LinearMap.BilinForm.metricTrace_smul, htr]
    ring
  exact ⟨hω, hθ, hθs, hF5⟩

end AmbientAndHypersurface

section CoordinateExample

/-- Coordinate chart model space `ℝ^{2n+1} = ℝ^n × ℝ^n × ℝ` with coordinates
`(x^1, …, x^n; x^{n+1}, …, x^{2n}; t)` (`main.tex` line 809). -/
abbrev ExampleCoordSpace (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × ℝ

/-- Open coordinate domain in `ℝ^{2n+1}` on which `(x^i)^2 + (x^{n+i})^2 > 0` and `x^{n+i} ≠ 0`
for all `i ∈ {1, …, n}`, so `u`, `v`, and `w` in `\label{ExSl=uvw}` are smooth. -/
def exampleCoordDomain (n : ℕ) : TopologicalSpace.Opens (ExampleCoordSpace n) where
  carrier := {p | ∀ i : Fin n, 0 < p.1 i ^ 2 + p.2.1 i ^ 2 ∧ p.2.1 i ≠ 0}
  is_open' := by
    have heq : {p : ExampleCoordSpace n | ∀ i : Fin n, 0 < p.1 i ^ 2 + p.2.1 i ^ 2 ∧ p.2.1 i ≠ 0} =
        ⋂ i : Fin n,
          ({p : ExampleCoordSpace n | 0 < p.1 i ^ 2 + p.2.1 i ^ 2} ∩
            {p : ExampleCoordSpace n | p.2.1 i ≠ 0}) := by
      ext p; simp [Set.mem_iInter]
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ IsOpen.inter ?_ ?_
    · exact isOpen_lt continuous_const
        (((continuous_apply i).comp continuous_fst).pow 2 |>.add
          (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).pow 2))
    · exact isOpen_ne_fun
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd)) continuous_const

/-- `exampleCoordDomain n` is nonempty for every `n : ℕ` (with `t = 1 > 0`). -/
theorem exampleCoordDomain_nonempty (n : ℕ) : Nonempty (exampleCoordDomain n) :=
  ⟨⟨(fun _ ↦ 0, fun _ ↦ 1, 1), fun _ ↦ ⟨by norm_num, one_ne_zero⟩⟩⟩

/-- Coordinate vector field `∂/∂x^i` (`i : Fin n`). -/
@[expose] def coordDx (n : ℕ) (i : Fin n) : ExampleCoordSpace n := (Pi.single i 1, 0, 0)

/-- Coordinate vector field `∂/∂x^{n+i}` (`i : Fin n`). -/
@[expose] def coordDy (n : ℕ) (i : Fin n) : ExampleCoordSpace n := (0, Pi.single i 1, 0)

/-- Vertical coordinate vector field `∂/∂t`. -/
@[expose] def coordDt (n : ℕ) : ExampleCoordSpace n := (0, 0, 1)

@[simp] theorem coordDx_fst (n : ℕ) (i : Fin n) : (coordDx n i).1 = Pi.single i 1 := rfl
@[simp] theorem coordDx_snd_fst (n : ℕ) (i : Fin n) : (coordDx n i).2.1 = 0 := rfl
@[simp] theorem coordDx_snd_snd (n : ℕ) (i : Fin n) : (coordDx n i).2.2 = 0 := rfl

@[simp] theorem coordDy_fst (n : ℕ) (i : Fin n) : (coordDy n i).1 = 0 := rfl
@[simp] theorem coordDy_snd_fst (n : ℕ) (i : Fin n) : (coordDy n i).2.1 = Pi.single i 1 := rfl
@[simp] theorem coordDy_snd_snd (n : ℕ) (i : Fin n) : (coordDy n i).2.2 = 0 := rfl

@[simp] theorem coordDt_fst (n : ℕ) : (coordDt n).1 = 0 := rfl
@[simp] theorem coordDt_snd_fst (n : ℕ) : (coordDt n).2.1 = 0 := rfl
@[simp] theorem coordDt_snd_snd (n : ℕ) : (coordDt n).2.2 = 1 := rfl

/-- Dimension `finrank ℝ (ExampleCoordSpace n) = 2n + 1`. -/
theorem exampleCoordSpace_finrank (n : ℕ) :
    Module.finrank ℝ (ExampleCoordSpace n) = 2 * n + 1 := by
  simp only [ExampleCoordSpace, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Module.finrank_self]
  omega

/-- Function `u = (1/2) ∑_{i=1}^n ln((x^i)^2 + (x^{n+i})^2) + ℓ(t)` (`\label{ExSl=uvw}`). -/
@[expose] def exampleU (n : ℕ) (ℓ : ℝ → ℝ) (p : exampleCoordDomain n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, Real.log (p.1.1 i ^ 2 + p.1.2.1 i ^ 2) + ℓ p.1.2.2

/-- Function `v = ∑_{i=1}^n arctan(x^i / x^{n+i})` (`\label{ExSl=uvw}`). -/
@[expose] def exampleV (n : ℕ) (p : exampleCoordDomain n) : ℝ :=
  ∑ i : Fin n, Real.arctan (p.1.1 i / p.1.2.1 i)

/-- Function `w = h(t)` (`\label{ExSl=uvw}`). -/
@[expose] def exampleW (n : ℕ) (h : ℝ → ℝ) (p : exampleCoordDomain n) : ℝ :=
  h p.1.2.2

private lemma hasDerivAt_sinh_real (t : ℝ) : HasDerivAt Real.sinh (Real.cosh t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (Real.exp s - Real.exp (-s)) / 2)
      ((Real.exp t - Real.exp (-t) * (-1)) / 2) t :=
    ((Real.hasDerivAt_exp t).sub ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).div_const 2
  have heq : (fun s : ℝ ↦ (Real.exp s - Real.exp (-s)) / 2) = Real.sinh := by
    ext s; exact (Real.sinh_eq s).symm
  rw [heq] at h1
  convert h1 using 1
  rw [Real.cosh_eq]
  ring

private lemma contDiff_sinh_real : ContDiff ℝ ∞ Real.sinh := by
  have heq : Real.sinh = fun s : ℝ ↦ (Real.exp s - Real.exp (-s)) / 2 := by
    ext s; exact Real.sinh_eq s
  rw [heq]
  exact (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2

theorem hasDerivAt_cosh_real (t : ℝ) : HasDerivAt Real.cosh (Real.sinh t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (Real.exp s + Real.exp (-s)) / 2)
      ((Real.exp t + Real.exp (-t) * (-1)) / 2) t :=
    ((Real.hasDerivAt_exp t).add ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).div_const 2
  have heq : (fun s : ℝ ↦ (Real.exp s + Real.exp (-s)) / 2) = Real.cosh := by
    ext s; exact (Real.cosh_eq s).symm
  rw [heq] at h1
  convert h1 using 1
  rw [Real.sinh_eq]
  ring

theorem contDiff_cosh_real : ContDiff ℝ ∞ Real.cosh := by
  have heq : Real.cosh = fun s : ℝ ↦ (Real.exp s + Real.exp (-s)) / 2 := by
    ext s; exact Real.cosh_eq s
  rw [heq]
  exact (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).div_const 2

/-- Solution `ℓ(t) = -arctan(sinh t)` to the ODE `ℓ'(t) = -1 / cosh t` (`main.tex` line 855). -/
@[expose] def exampleEll (t : ℝ) : ℝ := -Real.arctan (Real.sinh t)

/-- `ℓ(t) = -arctan(sinh t)` satisfies `ℓ'(t) = -1 / cosh t`. -/
theorem hasDerivAt_exampleEll (t : ℝ) :
    HasDerivAt exampleEll (-(1 / Real.cosh t)) t := by
  have h1 : HasDerivAt (fun s ↦ Real.arctan (Real.sinh s))
      ((1 / (1 + Real.sinh t ^ 2)) * Real.cosh t) t :=
    (Real.hasDerivAt_arctan (Real.sinh t)).comp t (hasDerivAt_sinh_real t)
  have hcosh : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hid : 1 + Real.sinh t ^ 2 = Real.cosh t ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq t]
  have hval : -((1 / (1 + Real.sinh t ^ 2)) * Real.cosh t) = -(1 / Real.cosh t) := by
    rw [hid]
    field_simp [hcosh]
  have h2 : HasDerivAt (fun s ↦ -Real.arctan (Real.sinh s))
      (-((1 / (1 + Real.sinh t ^ 2)) * Real.cosh t)) t := h1.neg
  rw [hval] at h2
  exact h2

/-- Smoothness of `ℓ(t) = -arctan(sinh t)`. -/
theorem contDiff_exampleEll : ContDiff ℝ ∞ exampleEll :=
  (Real.contDiff_arctan.comp contDiff_sinh_real).neg

/-- Smoothness of `exampleU`, `exampleV`, and `exampleW` on `exampleCoordDomain n`. -/
theorem contMDiff_exampleUVW (n : ℕ) {ℓ h : ℝ → ℝ}
    (hℓ : ContDiff ℝ ∞ ℓ) (hh : ContDiff ℝ ∞ h) :
    ContMDiff 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ) ∞ (exampleU n ℓ) ∧
    ContMDiff 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ) ∞ (exampleV n) ∧
    ContMDiff 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ) ∞ (exampleW n h) := by
  have hinc : ContMDiff 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ, ExampleCoordSpace n) ∞
      (Subtype.val : exampleCoordDomain n → ExampleCoordSpace n) :=
    contMDiff_subtype_val
  have hproj (i : Fin n) : ContDiff ℝ ∞ (fun f : Fin n → ℝ ↦ f i) :=
    contDiff_pi.mp contDiff_id i
  have hx (i : Fin n) :
      ContMDiff 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ) ∞ (fun p : exampleCoordDomain n ↦ p.1.1 i) :=
    ((hproj i).comp contDiff_fst).comp_contMDiff hinc
  have hy (i : Fin n) :
      ContMDiff 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ) ∞ (fun p : exampleCoordDomain n ↦ p.1.2.1 i) :=
    ((hproj i).comp (contDiff_fst.comp contDiff_snd)).comp_contMDiff hinc
  have ht :
      ContMDiff 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ) ∞ (fun p : exampleCoordDomain n ↦ p.1.2.2) :=
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hinc
  refine ⟨?_, ?_, ?_⟩
  · refine (contMDiff_const.mul (ContMDiff.sum fun i _ ↦ ?_)).add (hℓ.comp_contMDiff ht)
    intro p
    have hpos : p.1.1 i ^ 2 + p.1.2.1 i ^ 2 ≠ 0 := (p.2 i).1.ne'
    have hsq : ContMDiffAt 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ) ∞
        (fun q : exampleCoordDomain n ↦ q.1.1 i ^ 2 + q.1.2.1 i ^ 2) p :=
      ((hx i).pow 2).add ((hy i).pow 2) p
    change ContMDiffAt 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ) ∞
      (Real.log ∘ fun q : exampleCoordDomain n ↦ q.1.1 i ^ 2 + q.1.2.1 i ^ 2) p
    exact ((Real.contDiffAt_log.mpr hpos).of_le le_rfl).comp_contMDiffAt
      (f := fun q : exampleCoordDomain n ↦ q.1.1 i ^ 2 + q.1.2.1 i ^ 2) hsq
  · refine ContMDiff.sum fun i _ ↦ ?_
    intro p
    exact Real.contDiff_arctan.contDiffAt.comp_contMDiffAt
      ((hx i p).div₀ (hy i p) (p.2 i).2)
  · exact hh.comp_contMDiff ht

lemma mvfderiv_exampleCoord_coe (n : ℕ) (p : exampleCoordDomain n)
    (V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) :
    mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (fun q : exampleCoordDomain n ↦ (q : ExampleCoordSpace n))
      p V = V := by
  refine TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt ?_ V
  refine Filter.Eventually.of_forall fun q ↦ ?_
  simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

private lemma mvfderiv_exampleCoord_clm (n : ℕ)
    (L : ExampleCoordSpace n →L[ℝ] ℝ) (p : exampleCoordDomain n)
    (V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) :
    mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
      (fun q : exampleCoordDomain n ↦ L (q : ExampleCoordSpace n)) p V = L V := by
  have hinc : MDifferentiableAt 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ, ExampleCoordSpace n)
      (fun q : exampleCoordDomain n ↦ (q : ExampleCoordSpace n)) p :=
    (contMDiff_subtype_val.contMDiffAt (n := ∞)).mdifferentiableAt (by simp)
  have h := L.mvfderiv_comp_apply hinc V
  rw [mvfderiv_exampleCoord_coe] at h
  exact h

private lemma mvfderiv_exampleCoord_fst (n : ℕ) (i : Fin n) (p : exampleCoordDomain n)
    (V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) :
    mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (fun q : exampleCoordDomain n ↦ q.1.1 i) p V = V.1 i :=
  mvfderiv_exampleCoord_clm n
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))
    p V

private lemma mvfderiv_exampleCoord_snd_fst (n : ℕ) (i : Fin n) (p : exampleCoordDomain n)
    (V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) :
    mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (fun q : exampleCoordDomain n ↦ q.1.2.1 i) p V =
      V.2.1 i :=
  mvfderiv_exampleCoord_clm n
    ((ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))))
    p V

lemma mvfderiv_exampleCoord_t (n : ℕ) (p : exampleCoordDomain n)
    (V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) :
    mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (fun q : exampleCoordDomain n ↦ q.1.2.2) p V = V.2.2 :=
  mvfderiv_exampleCoord_clm n
    ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))
    p V

private lemma mdifferentiableAt_exampleCoord_fst (n : ℕ) (i : Fin n)
    (p : exampleCoordDomain n) :
    MDifferentiableAt 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ)
      (fun q : exampleCoordDomain n ↦ q.1.1 i) p := by
  let L : ExampleCoordSpace n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))
  exact L.differentiableAt.mdifferentiableAt.comp p
    ((contMDiff_subtype_val.contMDiffAt (n := ∞)).mdifferentiableAt (by simp))

private lemma mdifferentiableAt_exampleCoord_snd_fst (n : ℕ) (i : Fin n)
    (p : exampleCoordDomain n) :
    MDifferentiableAt 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ)
      (fun q : exampleCoordDomain n ↦ q.1.2.1 i) p := by
  let L : ExampleCoordSpace n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))
  exact L.differentiableAt.mdifferentiableAt.comp p
    ((contMDiff_subtype_val.contMDiffAt (n := ∞)).mdifferentiableAt (by simp))

private lemma mdifferentiableAt_exampleCoord_t (n : ℕ) (p : exampleCoordDomain n) :
    MDifferentiableAt 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ)
      (fun q : exampleCoordDomain n ↦ q.1.2.2) p := by
  let L : ExampleCoordSpace n →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))
  exact L.differentiableAt.mdifferentiableAt.comp p
    ((contMDiff_subtype_val.contMDiffAt (n := ∞)).mdifferentiableAt (by simp))

private lemma mvfderiv_example_log_term (n : ℕ) (i : Fin n) (p : exampleCoordDomain n)
    (V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) :
    mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
        (fun q : exampleCoordDomain n ↦ Real.log (q.1.1 i ^ 2 + q.1.2.1 i ^ 2)) p V =
      2 * (p.1.1 i * V.1 i + p.1.2.1 i * V.2.1 i) / (p.1.1 i ^ 2 + p.1.2.1 i ^ 2) := by
  have hx := mdifferentiableAt_exampleCoord_fst n i p
  have hy := mdifferentiableAt_exampleCoord_snd_fst n i p
  have hr : MDifferentiableAt 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ)
      (fun q : exampleCoordDomain n ↦ q.1.1 i ^ 2 + q.1.2.1 i ^ 2) p :=
    (hx.pow 2).add (hy.pow 2)
  have hcomp := TauCeti.mvfderiv_scalar_comp hr (Real.differentiableAt_log (p.2 i).1.ne')
  have hderiv_log : deriv Real.log (p.1.1 i ^ 2 + p.1.2.1 i ^ 2) =
      (p.1.1 i ^ 2 + p.1.2.1 i ^ 2)⁻¹ := Real.deriv_log _
  have hr_val : mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
      (fun q : exampleCoordDomain n ↦ q.1.1 i ^ 2 + q.1.2.1 i ^ 2) p V =
      2 * p.1.1 i * V.1 i + 2 * p.1.2.1 i * V.2.1 i := by
    let f₁ : exampleCoordDomain n → ℝ := fun r ↦ r.1.1 i
    let f₂ : exampleCoordDomain n → ℝ := fun r ↦ r.1.2.1 i
    have h1 : mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (f₁ * f₁) p V = 2 * p.1.1 i * V.1 i := by
      change mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
        (fun q : exampleCoordDomain n ↦ q.1.1 i * q.1.1 i) p V = _
      rw [mvfderiv_fun_mul hx hx, add_apply, smul_apply,
        smul_eq_mul, mvfderiv_exampleCoord_fst]
      ring
    have h2 : mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (f₂ * f₂) p V = 2 * p.1.2.1 i * V.2.1 i := by
      change mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
        (fun q : exampleCoordDomain n ↦ q.1.2.1 i * q.1.2.1 i) p V = _
      rw [mvfderiv_fun_mul hy hy, add_apply, smul_apply,
        smul_eq_mul, mvfderiv_exampleCoord_snd_fst]
      ring
    have hr_eq : (fun q : exampleCoordDomain n ↦ q.1.1 i ^ 2 + q.1.2.1 i ^ 2) =
        fun q ↦ (f₁ * f₁) q + (f₂ * f₂) q := by
      ext q; simp [f₁, f₂, sq]
    rw [hr_eq, mvfderiv_fun_add (hx.mul hx) (hy.mul hy), add_apply, h1, h2]
  change mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
    (Real.log ∘ fun q : exampleCoordDomain n ↦ q.1.1 i ^ 2 + q.1.2.1 i ^ 2) p V = _
  rw [hcomp, smul_apply, smul_eq_mul, hderiv_log, hr_val]
  ring

private lemma mvfderiv_example_arctan_term (n : ℕ) (i : Fin n) (p : exampleCoordDomain n)
    (V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) :
    mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
        (fun q : exampleCoordDomain n ↦ Real.arctan (q.1.1 i / q.1.2.1 i)) p V =
      (p.1.2.1 i * V.1 i - p.1.1 i * V.2.1 i) / (p.1.1 i ^ 2 + p.1.2.1 i ^ 2) := by
  have hx := mdifferentiableAt_exampleCoord_fst n i p
  have hy := mdifferentiableAt_exampleCoord_snd_fst n i p
  have hq : MDifferentiableAt 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ)
      (fun q : exampleCoordDomain n ↦ q.1.1 i / q.1.2.1 i) p :=
    hx.div hy (p.2 i).2
  have hcomp := TauCeti.mvfderiv_scalar_comp hq (Real.differentiableAt_arctan _)
  have hderiv_at : deriv Real.arctan (p.1.1 i / p.1.2.1 i) =
      1 / (1 + (p.1.1 i / p.1.2.1 i) ^ 2) := (Real.hasDerivAt_arctan _).deriv
  have hinv_md : MDifferentiableAt 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ)
      (fun q : exampleCoordDomain n ↦ (q.1.2.1 i)⁻¹) p :=
    ((differentiableAt_inv (p.2 i).2).mdifferentiableAt (E := ℝ) (E' := ℝ)).comp
      (g := Inv.inv) p hy
  have hq_val : mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
      (fun q : exampleCoordDomain n ↦ q.1.1 i / q.1.2.1 i) p V =
      (V.1 i * p.1.2.1 i - p.1.1 i * V.2.1 i) / p.1.2.1 i ^ 2 := by
    have hdiv_eq : (fun q : exampleCoordDomain n ↦ q.1.1 i / q.1.2.1 i) =
        fun q : exampleCoordDomain n ↦ q.1.1 i * (q.1.2.1 i)⁻¹ := by
      ext q; exact div_eq_mul_inv _ _
    rw [hdiv_eq, mvfderiv_fun_mul hx hinv_md, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    have hinv_v : mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
        (fun q : exampleCoordDomain n ↦ (q.1.2.1 i)⁻¹) p V =
        -(p.1.2.1 i ^ 2)⁻¹ * V.2.1 i := by
      change mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
        (Inv.inv ∘ fun q : exampleCoordDomain n ↦ q.1.2.1 i) p V = _
      rw [TauCeti.mvfderiv_scalar_comp hy (differentiableAt_inv (p.2 i).2),
        smul_apply, smul_eq_mul, deriv_inv, mvfderiv_exampleCoord_snd_fst]
    rw [hinv_v, mvfderiv_exampleCoord_fst]
    have hy0 : p.1.2.1 i ≠ 0 := (p.2 i).2
    field_simp [hy0]
    ring
  change mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
    (Real.arctan ∘ fun q : exampleCoordDomain n ↦ q.1.1 i / q.1.2.1 i) p V = _
  rw [hcomp, smul_apply, smul_eq_mul, hderiv_at, hq_val]
  have hy0 : p.1.2.1 i ≠ 0 := (p.2 i).2
  have hr0 : p.1.1 i ^ 2 + p.1.2.1 i ^ 2 ≠ 0 := (p.2 i).1.ne'
  field_simp [hy0, hr0]
  ring

/-- General directional derivative formulas for `u`, `v`, and `w` (`\label{ExSl=uvw}`) along any
tangent vector `V = (V₁, V₂, V_t)` at `p ∈ exampleCoordDomain n`. -/
theorem example_mvfderiv_apply (n : ℕ) {ℓ h : ℝ → ℝ} {ℓ' h' : ℝ}
    (p : exampleCoordDomain n)
    (hℓ : HasDerivAt ℓ ℓ' p.1.2.2) (hh : HasDerivAt h h' p.1.2.2)
    (V : TangentSpace 𝓘(ℝ, ExampleCoordSpace n) p) :
    mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (exampleU n ℓ) p V =
        ∑ i : Fin n,
          (p.1.1 i * V.1 i + p.1.2.1 i * V.2.1 i) / (p.1.1 i ^ 2 + p.1.2.1 i ^ 2) +
          ℓ' * V.2.2 ∧
      mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (exampleV n) p V =
        ∑ i : Fin n,
          (p.1.2.1 i * V.1 i - p.1.1 i * V.2.1 i) / (p.1.1 i ^ 2 + p.1.2.1 i ^ 2) ∧
      mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (exampleW n h) p V = h' * V.2.2 := by
  have ht_md := mdifferentiableAt_exampleCoord_t n p
  have hlog_md (i : Fin n) : MDifferentiableAt 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ)
      (fun q : exampleCoordDomain n ↦ Real.log (q.1.1 i ^ 2 + q.1.2.1 i ^ 2)) p :=
    ((Real.differentiableAt_log (p.2 i).1.ne').mdifferentiableAt).comp p
      (((mdifferentiableAt_exampleCoord_fst n i p).pow 2).add
        ((mdifferentiableAt_exampleCoord_snd_fst n i p).pow 2))
  have harctan_md (i : Fin n) : MDifferentiableAt 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ)
      (fun q : exampleCoordDomain n ↦ Real.arctan (q.1.1 i / q.1.2.1 i)) p :=
    (Real.differentiableAt_arctan _).mdifferentiableAt.comp p
      ((mdifferentiableAt_exampleCoord_fst n i p).div
        (mdifferentiableAt_exampleCoord_snd_fst n i p) (p.2 i).2)
  have hsum_log : MDifferentiableAt 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ)
      (fun q : exampleCoordDomain n ↦ ∑ i : Fin n, Real.log (q.1.1 i ^ 2 + q.1.2.1 i ^ 2)) p := by
    have haux : ∀ s : Finset (Fin n), MDifferentiableAt 𝓘(ℝ, ExampleCoordSpace n) 𝓘(ℝ)
        (fun q : exampleCoordDomain n ↦ ∑ i ∈ s, Real.log (q.1.1 i ^ 2 + q.1.2.1 i ^ 2)) p := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using mdifferentiableAt_const
      | @insert a s ha ih =>
        have hstep : (fun q : exampleCoordDomain n ↦
            ∑ i ∈ insert a s, Real.log (q.1.1 i ^ 2 + q.1.2.1 i ^ 2)) =
            (fun q : exampleCoordDomain n ↦ Real.log (q.1.1 a ^ 2 + q.1.2.1 a ^ 2)) +
            (fun q : exampleCoordDomain n ↦ ∑ i ∈ s, Real.log (q.1.1 i ^ 2 + q.1.2.1 i ^ 2)) := by
          ext q; simp [Finset.sum_insert ha]
        rw [hstep]
        exact (hlog_md a).add ih
    exact haux Finset.univ
  have hℓ_md0 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) ℓ p.1.2.2 := hℓ.differentiableAt.mdifferentiableAt
  refine ⟨?_, ?_, ?_⟩
  · change mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
      (fun q : exampleCoordDomain n ↦
        ((1 / 2 : ℝ) • fun q : exampleCoordDomain n ↦
          ∑ i : Fin n, Real.log (q.1.1 i ^ 2 + q.1.2.1 i ^ 2)) q +
        (ℓ ∘ fun q : exampleCoordDomain n ↦ q.1.2.2) q) p V = _
    rw [mvfderiv_fun_add (hsum_log.const_smul (1 / 2 : ℝ)) (hℓ_md0.comp (g := ℓ) p ht_md),
      add_apply]
    have h1 : mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
        ((1 / 2 : ℝ) • fun q : exampleCoordDomain n ↦
          ∑ i : Fin n, Real.log (q.1.1 i ^ 2 + q.1.2.1 i ^ 2)) p V =
        ∑ i : Fin n, (p.1.1 i * V.1 i + p.1.2.1 i * V.2.1 i) / (p.1.1 i ^ 2 + p.1.2.1 i ^ 2) := by
      change mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
        (fun q : exampleCoordDomain n ↦
          (1 / 2 : ℝ) • ∑ i : Fin n, Real.log (q.1.1 i ^ 2 + q.1.2.1 i ^ 2)) p V = _
      rw [TauCeti.mvfderiv_const_smul hsum_log (1 / 2 : ℝ), smul_apply,
        smul_eq_mul, TauCeti.mvfderiv_fun_sum fun i _ ↦ hlog_md i, sum_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mvfderiv_example_log_term]
      ring
    have h2 : mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
        (ℓ ∘ fun q : exampleCoordDomain n ↦ q.1.2.2) p V = ℓ' * V.2.2 := by
      rw [TauCeti.mvfderiv_scalar_comp ht_md hℓ.differentiableAt,
        smul_apply, smul_eq_mul, hℓ.deriv, mvfderiv_exampleCoord_t]
    rw [h1, h2]
  · unfold exampleV
    rw [TauCeti.mvfderiv_fun_sum fun i _ ↦ harctan_md i, sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mvfderiv_example_arctan_term n i p V
  · change mvfderiv 𝓘(ℝ, ExampleCoordSpace n)
      (h ∘ fun q : exampleCoordDomain n ↦ q.1.2.2) p V = _
    rw [TauCeti.mvfderiv_scalar_comp ht_md hh.differentiableAt,
      smul_apply, smul_eq_mul, hh.deriv, mvfderiv_exampleCoord_t]

/-- Partial derivatives of `u`, `v`, and `w` along `∂/∂x^i`, `∂/∂x^{n+i}`, and `∂/∂t`
(`\label{ExSl=d}`). -/
theorem example_partial_derivatives (n : ℕ) {ℓ h : ℝ → ℝ} {ℓ' h' : ℝ}
    (p : exampleCoordDomain n)
    (hℓ : HasDerivAt ℓ ℓ' p.1.2.2) (hh : HasDerivAt h h' p.1.2.2) :
    (∀ i : Fin n,
      mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (exampleU n ℓ) p (coordDx n i) =
        p.1.1 i / (p.1.1 i ^ 2 + p.1.2.1 i ^ 2)) ∧
    (∀ i : Fin n,
      mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (exampleV n) p (coordDy n i) =
        -(p.1.1 i / (p.1.1 i ^ 2 + p.1.2.1 i ^ 2))) ∧
    (∀ i : Fin n,
      mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (exampleU n ℓ) p (coordDy n i) =
        p.1.2.1 i / (p.1.1 i ^ 2 + p.1.2.1 i ^ 2)) ∧
    (∀ i : Fin n,
      mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (exampleV n) p (coordDx n i) =
        p.1.2.1 i / (p.1.1 i ^ 2 + p.1.2.1 i ^ 2)) ∧
    (mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (exampleU n ℓ) p (coordDt n) = ℓ') ∧
    (mvfderiv 𝓘(ℝ, ExampleCoordSpace n) (exampleW n h) p (coordDt n) = h') := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · have h0 := (example_mvfderiv_apply n p hℓ hh (coordDx n i)).1
    simpa [coordDx, Pi.single_apply, mul_ite, ite_div, zero_div] using h0
  · have h0 := (example_mvfderiv_apply n p hℓ hh (coordDy n i)).2.1
    simpa [coordDy, Pi.single_apply, mul_ite, zero_sub, neg_div, ite_div, zero_div,
      Finset.sum_neg_distrib] using h0
  · have h0 := (example_mvfderiv_apply n p hℓ hh (coordDy n i)).1
    simpa [coordDy, Pi.single_apply, mul_ite, ite_div, zero_div] using h0
  · have h0 := (example_mvfderiv_apply n p hℓ hh (coordDx n i)).2.1
    simpa [coordDx, Pi.single_apply, mul_ite, ite_div, zero_div] using h0
  · have h0 := (example_mvfderiv_apply n p hℓ hh (coordDt n)).1
    simpa [coordDt] using h0
  · have h0 := (example_mvfderiv_apply n p hℓ hh (coordDt n)).2.2
    simpa [coordDt] using h0

end CoordinateExample

end Papers.arxiv_2212_10982

end
