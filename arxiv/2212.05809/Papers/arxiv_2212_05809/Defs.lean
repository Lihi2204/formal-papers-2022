/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Hu, Zhengce Zhang, "Liouville--type
   Theorems for Steady MHD and Hall--MHD Equations in $\R^2 \times \T$", arXiv:2212.05809,
   https://arxiv.org/abs/2212.05809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Definitions for Steady MHD and Hall--MHD Systems in a Periodic Slab

Defines Cartesian differential operators on `EuclideanSpace ℝ (Fin 3)`, the unified stationary
incompressible MHD and Hall--MHD system with parameter `δ ∈ [0, 1]` on `ℝ² × 𝕋`, cylindrical
coordinates `(r, θ, z)`, axisymmetry and radial-weighted boundedness predicates, and the local
Dirichlet integral on slab disks and annuli.

## Main declarations

* `Papers.arxiv_2212_05809.vec3`: constructor for vectors in `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2212_05809.partialDeriv`, `Papers.arxiv_2212_05809.vecPartialDeriv`,
  `Papers.arxiv_2212_05809.gradient3`, `Papers.arxiv_2212_05809.divergence3`,
  `Papers.arxiv_2212_05809.laplacian3`, `Papers.arxiv_2212_05809.vecLaplacian3`,
  `Papers.arxiv_2212_05809.cross3`, `Papers.arxiv_2212_05809.curl3`,
  `Papers.arxiv_2212_05809.convective3`, `Papers.arxiv_2212_05809.gradNormSq3`:
  three-dimensional differential operators on `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2212_05809.IsPeriodicInZ`,
  `Papers.arxiv_2212_05809.IsStationaryHallMHDSolution`,
  `Papers.arxiv_2212_05809.IsStationaryMHDSolution`,
  `Papers.arxiv_2212_05809.IsStationaryNavierStokesSolution`:
  classical smooth bounded periodic solutions in `ℝ² × 𝕋`.
* `Papers.arxiv_2212_05809.cylPoint`, `Papers.arxiv_2212_05809.radialUnit`,
  `Papers.arxiv_2212_05809.swirlUnit`, `Papers.arxiv_2212_05809.axialUnit`,
  `Papers.arxiv_2212_05809.cylRadialComp`, `Papers.arxiv_2212_05809.cylSwirlComp`,
  `Papers.arxiv_2212_05809.cylAxialComp`, `Papers.arxiv_2212_05809.IsAxisymmetricCylComp`,
  `Papers.arxiv_2212_05809.IsBoundedRadialWeighted`:
  cylindrical coordinate decomposition and symmetry/decay predicates.
* `Papers.arxiv_2212_05809.slabDisk`, `Papers.arxiv_2212_05809.slabAnnulus`,
  `Papers.arxiv_2212_05809.localDirichletIntegral`,
  `Papers.arxiv_2212_05809.HasPolyDirichletGrowth`:
  slab regions and polynomial growth bound on the local Dirichlet energy.

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809) Section 1:
* Equations `\eqref{eq: MHD}`, `\eqref{eq: Hall-MHD}`, `\eqref{eq: NS}`,
  `\eqref{eq: MHD_Hall-MHD}`: `IsStationaryMHDSolution`, `IsStationaryHallMHDSolution`,
  `IsStationaryNavierStokesSolution`.
* Cylindrical frame `(e_r, e_θ, e_z)` and components `(u^r, u^θ, u^z)`:
  `cylPoint`, `radialUnit`, `swirlUnit`, `axialUnit`, `cylRadialComp`, `cylSwirlComp`,
  `cylAxialComp`.
* Theorem 1.1 hypotheses `\eqref{eq: |Du|2+|Db|2<=Ralpha}` and
  conditions (i)--(iii): `HasPolyDirichletGrowth`, `IsAxisymmetricCylComp`,
  `IsBoundedRadialWeighted`.
* Slab sets `B_R × 𝕋` and `O_R = (B_R \ B_{R-1}) × 𝕋`: `slabDisk`, `slabAnnulus`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

section Euclidean3

/-- Construct a point or vector in `EuclideanSpace ℝ (Fin 3)` from its three Cartesian
coordinates. -/
def vec3 (x₁ x₂ x₃ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x₁, x₂, x₃]

lemma vec3_def (x₁ x₂ x₃ : ℝ) :
    vec3 x₁ x₂ x₃ = WithLp.toLp 2 ![x₁, x₂, x₃] := rfl

lemma vec3_apply (x₁ x₂ x₃ : ℝ) (i : Fin 3) :
    vec3 x₁ x₂ x₃ i = ![x₁, x₂, x₃] i := rfl

@[simp]
lemma vec3_zero (x₁ x₂ x₃ : ℝ) : vec3 x₁ x₂ x₃ 0 = x₁ := rfl

@[simp]
lemma vec3_one (x₁ x₂ x₃ : ℝ) : vec3 x₁ x₂ x₃ 1 = x₂ := rfl

@[simp]
lemma vec3_two (x₁ x₂ x₃ : ℝ) : vec3 x₁ x₂ x₃ 2 = x₃ := rfl

lemma vec3_eta (x : EuclideanSpace ℝ (Fin 3)) : vec3 (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

lemma vec3_add (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    vec3 x₁ x₂ x₃ + vec3 y₁ y₂ y₃ = vec3 (x₁ + y₁) (x₂ + y₂) (x₃ + y₃) := by
  ext i
  fin_cases i <;> rfl

lemma vec3_sub (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    vec3 x₁ x₂ x₃ - vec3 y₁ y₂ y₃ = vec3 (x₁ - y₁) (x₂ - y₂) (x₃ - y₃) := by
  ext i
  fin_cases i <;> rfl

lemma smul_vec3 (c x₁ x₂ x₃ : ℝ) :
    c • vec3 x₁ x₂ x₃ = vec3 (c * x₁) (c * x₂) (c * x₃) := by
  ext i
  fin_cases i <;> rfl

@[simp]
lemma vec3_eq_zero_iff (x₁ x₂ x₃ : ℝ) :
    vec3 x₁ x₂ x₃ = 0 ↔ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using congrFun (congrArg WithLp.ofLp h) 0
    · simpa using congrFun (congrArg WithLp.ofLp h) 1
    · simpa using congrFun (congrArg WithLp.ofLp h) 2
  · rintro ⟨rfl, rfl, rfl⟩
    ext i
    fin_cases i <;> rfl

lemma norm_sq_vec3 (x₁ x₂ x₃ : ℝ) :
    ‖vec3 x₁ x₂ x₃‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

lemma inner_vec3 (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) :
    ⟪vec3 x₁ x₂ x₃, vec3 y₁ y₂ y₃⟫_ℝ = x₁ * y₁ + x₂ * y₂ + x₃ * y₃ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_three, dotProduct]
  ring

end Euclidean3

section DifferentialOperators

/-- Coordinate partial derivative `∂_{x_i} f(x)` of a scalar function on
`EuclideanSpace ℝ (Fin 3)`. -/
def partialDeriv (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

lemma partialDeriv_def (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

/-- Coordinate partial derivative `∂_{x_i} u(x)` of a vector field on
`EuclideanSpace ℝ (Fin 3)`. -/
def vecPartialDeriv (i : Fin 3) (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

lemma vecPartialDeriv_def (i : Fin 3) (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    vecPartialDeriv i u x = fderiv ℝ u x (EuclideanSpace.single i 1) := rfl

/-- Gradient `∇p = (∂₁p, ∂₂p, ∂₃p)` of a scalar function on `EuclideanSpace ℝ (Fin 3)`. -/
def gradient3 (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (partialDeriv 0 p x) (partialDeriv 1 p x) (partialDeriv 2 p x)

lemma gradient3_def (p : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    gradient3 p x =
      vec3 (partialDeriv 0 p x) (partialDeriv 1 p x) (partialDeriv 2 p x) := rfl

/-- Divergence `∇ · u = ∂₁u¹ + ∂₂u² + ∂₃u³` of a vector field on `EuclideanSpace ℝ (Fin 3)`. -/
def divergence3 (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, vecPartialDeriv i u x i

lemma divergence3_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    divergence3 u x = ∑ i : Fin 3, vecPartialDeriv i u x i := rfl

/-- Scalar Laplacian `Δf = ∂₁²f + ∂₂²f + ∂₃²f` on `EuclideanSpace ℝ (Fin 3)`. -/
def laplacian3 (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, partialDeriv i (partialDeriv i f) x

lemma laplacian3_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    laplacian3 f x = ∑ i : Fin 3, partialDeriv i (partialDeriv i f) x := rfl

/-- Componentwise vector Laplacian `Δu = (Δu¹, Δu², Δu³)` on `EuclideanSpace ℝ (Fin 3)`. -/
def vecLaplacian3 (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (laplacian3 (fun y ↦ u y 0) x)
    (laplacian3 (fun y ↦ u y 1) x)
    (laplacian3 (fun y ↦ u y 2) x)

lemma vecLaplacian3_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    vecLaplacian3 u x = vec3 (laplacian3 (fun y ↦ u y 0) x)
      (laplacian3 (fun y ↦ u y 1) x) (laplacian3 (fun y ↦ u y 2) x) := rfl

/-- Three-dimensional Euclidean cross product `a × b` on `EuclideanSpace ℝ (Fin 3)`. -/
def cross3 (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

lemma cross3_def (a b : EuclideanSpace ℝ (Fin 3)) :
    cross3 a b =
      vec3 (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0) := rfl

/-- Three-dimensional curl `∇ × b` on `EuclideanSpace ℝ (Fin 3)`. -/
def curl3 (b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (partialDeriv 1 (fun y ↦ b y 2) x - partialDeriv 2 (fun y ↦ b y 1) x)
    (partialDeriv 2 (fun y ↦ b y 0) x - partialDeriv 0 (fun y ↦ b y 2) x)
    (partialDeriv 0 (fun y ↦ b y 1) x - partialDeriv 1 (fun y ↦ b y 0) x)

lemma curl3_def (b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    curl3 b x =
      vec3 (partialDeriv 1 (fun y ↦ b y 2) x - partialDeriv 2 (fun y ↦ b y 1) x)
        (partialDeriv 2 (fun y ↦ b y 0) x - partialDeriv 0 (fun y ↦ b y 2) x)
        (partialDeriv 0 (fun y ↦ b y 1) x - partialDeriv 1 (fun y ↦ b y 0) x) := rfl

/-- Directional advection term `(u · ∇)v = ∑ᵢ uⁱ ∂ᵢv` on `EuclideanSpace ℝ (Fin 3)`. -/
def convective3 (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ∑ i : Fin 3, u x i • vecPartialDeriv i v x

lemma convective3_def (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    convective3 u v x = ∑ i : Fin 3, u x i • vecPartialDeriv i v x := rfl

/-- Squared Frobenius norm `|∇u(x)|² = ∑_{i,j} (∂ᵢuʲ(x))²` of the Jacobian of `u`. -/
def gradNormSq3 (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (vecPartialDeriv i u x j) ^ 2

lemma gradNormSq3_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    gradNormSq3 u x = ∑ i : Fin 3, ∑ j : Fin 3, (vecPartialDeriv i u x j) ^ 2 := rfl

lemma vecPartialDeriv_coord {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (i j : Fin 3) :
    vecPartialDeriv i u x j = partialDeriv i (fun y ↦ u y j) x := by
  have hproj : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j)
      (EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousLinearMap (u x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).toContinuousLinearMap.hasFDerivAt
  have hcomp := (hproj.comp x hu.hasFDerivAt).fderiv
  change ((fderiv ℝ u x) (EuclideanSpace.single i 1)).ofLp j =
    (fderiv ℝ ((fun v ↦ v.ofLp j) ∘ u) x) (EuclideanSpace.single i 1)
  rw [hcomp]
  rfl

lemma gradNormSq3_nonneg (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ gradNormSq3 u x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma gradNormSq3_eq_zero_iff (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    gradNormSq3 u x = 0 ↔ ∀ i j : Fin 3, vecPartialDeriv i u x j = 0 := by
  simp only [gradNormSq3]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

lemma fderiv_eq_zero_of_gradNormSq3_eq_zero
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (h : gradNormSq3 u x = 0) :
    fderiv ℝ u x = 0 := by
  rw [gradNormSq3_eq_zero_iff] at h
  ext v j
  have hv : v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_three, EuclideanSpace.single]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, zero_apply, PiLp.zero_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact mul_eq_zero_of_right (v i) (h i j)

end DifferentialOperators

section StationaryHallMHD

/-- Periodicity of a function on `ℝ³` with period `1` in the third coordinate `x₃`. -/
def IsPeriodicInZ {α : Type*} (f : EuclideanSpace ℝ (Fin 3) → α) : Prop :=
  ∀ x₁ x₂ x₃ : ℝ, f (vec3 x₁ x₂ (x₃ + 1)) = f (vec3 x₁ x₂ x₃)

lemma IsPeriodicInZ.add_nat {α : Type*} {f : EuclideanSpace ℝ (Fin 3) → α}
    (hf : IsPeriodicInZ f) (x₁ x₂ x₃ : ℝ) (n : ℕ) :
    f (vec3 x₁ x₂ (x₃ + n)) = f (vec3 x₁ x₂ x₃) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [← add_assoc, hf, ih]

lemma IsPeriodicInZ.sub_one {α : Type*} {f : EuclideanSpace ℝ (Fin 3) → α}
    (hf : IsPeriodicInZ f) (x₁ x₂ x₃ : ℝ) :
    f (vec3 x₁ x₂ (x₃ - 1)) = f (vec3 x₁ x₂ x₃) := by
  have h := hf x₁ x₂ (x₃ - 1)
  rw [sub_add_cancel] at h
  exact h.symm

/-- A smooth bounded classical solution `(u, b, p)` to the unified stationary incompressible
MHD / Hall--MHD system `\eqref{eq: MHD_Hall-MHD}` with Hall parameter `δ` in the periodic slab
`ℝ² × 𝕋`. -/
def IsStationaryHallMHDSolution (δ : ℝ)
    (u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ p ∧
    Bornology.IsBounded (Set.range u) ∧ Bornology.IsBounded (Set.range b) ∧
    IsPeriodicInZ u ∧ IsPeriodicInZ b ∧
    (∀ x, convective3 u u x + gradient3 p x - convective3 b b x - vecLaplacian3 u x = 0) ∧
    (∀ x, convective3 u b x - convective3 b u x - vecLaplacian3 b x =
      δ • curl3 (fun y ↦ cross3 (curl3 b y) (b y)) x) ∧
    (∀ x, divergence3 u x = 0 ∧ divergence3 b x = 0)

/-- Stationary incompressible MHD equations (`δ = 0`, `\eqref{eq: MHD}`) in `ℝ² × 𝕋`. -/
def IsStationaryMHDSolution
    (u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  IsStationaryHallMHDSolution 0 u b p

/-- Stationary incompressible Navier--Stokes equations (`δ = 0, b = 0`, `\eqref{eq: NS}`) in
`ℝ² × 𝕋`. -/
def IsStationaryNavierStokesSolution
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  IsStationaryHallMHDSolution 0 u 0 p

end StationaryHallMHD

section CylindricalCoordinates

/-- Cylindrical-to-Cartesian coordinate map `(r, θ, z) ↦ (r cos θ, r sin θ, z)`. -/
def cylPoint (r θ z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (r * Real.cos θ) (r * Real.sin θ) z

lemma cylPoint_def (r θ z : ℝ) :
    cylPoint r θ z = vec3 (r * Real.cos θ) (r * Real.sin θ) z := rfl

/-- Cylindrical radial unit basis vector `e_r(θ) = (cos θ, sin θ, 0)`. -/
def radialUnit (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (Real.cos θ) (Real.sin θ) 0

lemma radialUnit_def (θ : ℝ) :
    radialUnit θ = vec3 (Real.cos θ) (Real.sin θ) 0 := rfl

/-- Cylindrical azimuthal (swirl) unit basis vector `e_θ(θ) = (-sin θ, cos θ, 0)`. -/
def swirlUnit (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (-Real.sin θ) (Real.cos θ) 0

lemma swirlUnit_def (θ : ℝ) :
    swirlUnit θ = vec3 (-Real.sin θ) (Real.cos θ) 0 := rfl

/-- Cylindrical axial unit basis vector `e_z = (0, 0, 1)`. -/
def axialUnit : EuclideanSpace ℝ (Fin 3) :=
  vec3 0 0 1

lemma axialUnit_def :
    axialUnit = vec3 0 0 1 := rfl

/-- Radial cylindrical component `u^r(r, θ, z) = u(r cos θ, r sin θ, z) · e_r(θ)`. -/
def cylRadialComp (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r θ z : ℝ) : ℝ :=
  u (cylPoint r θ z) 0 * Real.cos θ + u (cylPoint r θ z) 1 * Real.sin θ

lemma cylRadialComp_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r θ z : ℝ) :
    cylRadialComp u r θ z =
      u (cylPoint r θ z) 0 * Real.cos θ + u (cylPoint r θ z) 1 * Real.sin θ := rfl

/-- Swirl cylindrical component `u^θ(r, θ, z) = u(r cos θ, r sin θ, z) · e_θ(θ)`. -/
def cylSwirlComp (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r θ z : ℝ) : ℝ :=
  -u (cylPoint r θ z) 0 * Real.sin θ + u (cylPoint r θ z) 1 * Real.cos θ

lemma cylSwirlComp_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r θ z : ℝ) :
    cylSwirlComp u r θ z =
      -u (cylPoint r θ z) 0 * Real.sin θ + u (cylPoint r θ z) 1 * Real.cos θ := rfl

/-- Axial cylindrical component `u^z(r, θ, z) = u(r cos θ, r sin θ, z) · e_z`. -/
def cylAxialComp (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r θ z : ℝ) : ℝ :=
  u (cylPoint r θ z) 2

lemma cylAxialComp_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r θ z : ℝ) :
    cylAxialComp u r θ z = u (cylPoint r θ z) 2 := rfl

lemma cylRadialComp_eq_inner (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r θ z : ℝ) :
    cylRadialComp u r θ z = ⟪u (cylPoint r θ z), radialUnit θ⟫_ℝ := by
  rw [← vec3_eta (u (cylPoint r θ z)), radialUnit, inner_vec3]
  simp [cylRadialComp]

lemma cylSwirlComp_eq_inner (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r θ z : ℝ) :
    cylSwirlComp u r θ z = ⟪u (cylPoint r θ z), swirlUnit θ⟫_ℝ := by
  rw [← vec3_eta (u (cylPoint r θ z)), swirlUnit, inner_vec3]
  simp [cylSwirlComp]

lemma cylAxialComp_eq_inner (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r θ z : ℝ) :
    cylAxialComp u r θ z = ⟪u (cylPoint r θ z), axialUnit⟫_ℝ := by
  rw [← vec3_eta (u (cylPoint r θ z)), axialUnit, inner_vec3]
  simp [cylAxialComp]

lemma cylRadialComp_sq_add_cylSwirlComp_sq
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (r θ z : ℝ) :
    (cylRadialComp u r θ z) ^ 2 + (cylSwirlComp u r θ z) ^ 2 =
      (u (cylPoint r θ z) 0) ^ 2 + (u (cylPoint r θ z) 1) ^ 2 := by
  simp only [cylRadialComp, cylSwirlComp]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  calc
    (u (cylPoint r θ z) 0 * Real.cos θ + u (cylPoint r θ z) 1 * Real.sin θ) ^ 2 +
        (-u (cylPoint r θ z) 0 * Real.sin θ + u (cylPoint r θ z) 1 * Real.cos θ) ^ 2
      = ((u (cylPoint r θ z) 0) ^ 2 + (u (cylPoint r θ z) 1) ^ 2) *
          (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = (u (cylPoint r θ z) 0) ^ 2 + (u (cylPoint r θ z) 1) ^ 2 := by rw [hsc, mul_one]

lemma norm_sq_at_cylPoint (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r θ z : ℝ) :
    ‖u (cylPoint r θ z)‖ ^ 2 =
      (cylRadialComp u r θ z) ^ 2 + (cylSwirlComp u r θ z) ^ 2 +
        (cylAxialComp u r θ z) ^ 2 := by
  rw [← vec3_eta (u (cylPoint r θ z)), norm_sq_vec3, cylRadialComp_sq_add_cylSwirlComp_sq]
  rfl

/-- Axisymmetry of a scalar cylindrical component `f(r, θ, z)`: independence of `θ` for `r > 0`. -/
def IsAxisymmetricCylComp (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ θ₁ θ₂ z : ℝ, f r θ₁ z = f r θ₂ z

/-- Uniform boundedness of `r f(r, θ, z)` on `(0, ∞) × ℝ × ℝ`, corresponding to
`r u^r, r b^r ∈ L^∞(ℝ² × 𝕋)` in Theorem 1.1(iii). -/
def IsBoundedRadialWeighted (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → ∀ θ z : ℝ, |r * f r θ z| ≤ M

end CylindricalCoordinates

section SlabEnergy

/-- Cylindrical disk `B_R × [0, 1] ⊂ ℝ³` of radius `R` and unit height. -/
def slabDisk (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 ∧ x 2 ∈ Set.Icc 0 1}

lemma slabDisk_def (R : ℝ) :
    slabDisk R = {x | x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 ∧ x 2 ∈ Set.Icc 0 1} := rfl

/-- Cylindrical annular shell `O_R = (B_R \ B_{R-1}) × [0, 1] ⊂ ℝ³`. -/
def slabAnnulus (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (R - 1) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 ∧ x 2 ∈ Set.Icc 0 1}

lemma slabAnnulus_def (R : ℝ) :
    slabAnnulus R =
      {x | (R - 1) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ R ^ 2 ∧ x 2 ∈ Set.Icc 0 1} :=
  rfl

/-- Local Dirichlet energy `∫_0^1 ∫_{|x'| ≤ R} (|∇u|² + |∇b|²) dx` on the slab disk of
radius `R`. -/
def localDirichletIntegral
    (u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) : ℝ :=
  ∫ x in slabDisk R, (gradNormSq3 u x + gradNormSq3 b x)

lemma localDirichletIntegral_def
    (u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    localDirichletIntegral u b R =
      ∫ x in slabDisk R, (gradNormSq3 u x + gradNormSq3 b x) := rfl

/-- Polynomial growth hypothesis `\eqref{eq: |Du|2+|Db|2<=Ralpha}` on the local Dirichlet
integral: `localDirichletIntegral u b R ≤ C * R ^ α` for all `R ≥ 1`. -/
def HasPolyDirichletGrowth
    (u b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → localDirichletIntegral u b R ≤ C * R ^ α

end SlabEnergy

end Papers.arxiv_2212_05809
