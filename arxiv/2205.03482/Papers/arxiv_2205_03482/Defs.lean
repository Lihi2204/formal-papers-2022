module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael I. Tribelsky, Boris Y. Rubinstein,
   "Nature of the Poynting Vector Field Singularities in Resonant Light Scattering by
   Nanoparticles", arXiv:2205.03482 (v2), https://arxiv.org/abs/2205.03482, DOI:
   https://doi.org/10.3390/nano12111878. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Poynting Vector Field Singularities in Resonant Light Scattering

This module defines the electromagnetic, dynamical-systems, vector-calculus, and geometric objects
used in the formalization of `arXiv:2205.03482v2` (M. I. Tribelsky and B. Y. Rubinstein, *Nature of
the Poynting Vector Field Singularities in Resonant Light Scattering by Nanoparticles*,
*Nanomaterials* 2022, 12(11), 1878) on canonical `Mathlib` and `PaperLib` carriers
(`EuclideanSpace ℝ (Fin 3)`, `EuclideanSpace ℂ (Fin 3)`, `EuclideanSpace ℝ (Fin 2)`, and
`Matrix`).

## Main declarations

* `Papers.arxiv_2205_03482.poyntingVecAt`, `Papers.arxiv_2205_03482.poyntingField`,
  `Papers.arxiv_2205_03482.IsMonochromaticMaxwell`: time-averaged Poynting vector
  $\mathrm{Re}(\mathbf{E} \times \overline{\mathbf{H}})$ and monochromatic Maxwell curl system.
* `Papers.arxiv_2205_03482.IsStreamlineDim`, `Papers.arxiv_2205_03482.IsStreamline3D`,
  `Papers.arxiv_2205_03482.IsStreamline2D`, `Papers.arxiv_2205_03482.rescalePos`,
  `Papers.arxiv_2205_03482.rescaleTime`, `Papers.arxiv_2205_03482.rescaleField`: streamline ODE
  and dimensionless scale transformations.
* `Papers.arxiv_2205_03482.IsPoincareSingularity3D`,
  `Papers.arxiv_2205_03482.IsGeometricSingularity3D`,
  `Papers.arxiv_2205_03482.IsFieldInduced`, `Papers.arxiv_2205_03482.IsEFieldInduced`,
  `Papers.arxiv_2205_03482.IsHFieldInduced`, `Papers.arxiv_2205_03482.IsPolarizationInduced`:
  Poincaré vs. geometric singularity criteria and field-induced vs. polarization-induced classes.
* `Papers.arxiv_2205_03482.div3D`, `Papers.arxiv_2205_03482.jacobian3D`,
  `Papers.arxiv_2205_03482.div2D`, `Papers.arxiv_2205_03482.jacobian2D`,
  `Papers.arxiv_2205_03482.gamma3D`, `Papers.arxiv_2205_03482.inPlaneDiscriminant3D`,
  `Papers.arxiv_2205_03482.alpha3DReal`, `Papers.arxiv_2205_03482.alpha3DComplex`,
  `Papers.arxiv_2205_03482.streamline3DInPlaneX`,
  `Papers.arxiv_2205_03482.streamline3DInPlaneZ`,
  `Papers.arxiv_2205_03482.kappa2DComplex`, `Papers.arxiv_2205_03482.streamline2DCurve`:
  3D and 2D Jacobians, spectral parameters, topological singularity predicates, and exact
  integrated streamline trajectories.
* `Papers.arxiv_2205_03482.meanBaseSy`, `Papers.arxiv_2205_03482.meanSideSr`: cylinder base and
  side-wall surface averages around a 3D singular point.
* `Papers.arxiv_2205_03482.IsEOscillationMirrorField`,
  `Papers.arxiv_2205_03482.IsHOscillationMirrorField`,
  `Papers.arxiv_2205_03482.IsCylinderTEField`, `Papers.arxiv_2205_03482.IsCylinderTMField`:
  3D invariant-plane reflection symmetries and 2D TE/TM polarization geometries.

## Source correspondence

- `nanomaterials.tex`:
  - Methods (lines 180–182): `IsMonochromaticMaxwell`, `poyntingVecAt`, `poyntingField`.
  - Section 3.1,  and dimensionless scaling (lines 186–206):
    `IsPoincareSingularity3D`, `IsGeometricSingularity3D`, `IsStreamlineDim`, `IsStreamline3D`,
    `rescalePos`, `rescaleTime`, `rescaleField`.
  - Section 3.1, – (lines 208–248): `div3D`, `jacobian3D`,
    `IsInvariantPlaneYZero`, `inPlaneSubmatrix`, `gamma3D`, `inPlaneDiscriminant3D`,
    `alpha3DReal`, `alpha3DComplex`, `streamline3DInPlaneX`, `streamline3DInPlaneZ`,
    `IsFocusSaddle3D`.
  - Section 3.1, field-induced vs. polarization-induced classification (lines 259–265):
    `IsEFieldInduced`, `IsHFieldInduced`, `IsFieldInduced`, `IsPolarizationInduced`.
  - Section 3.1, – (lines 266–280): `embedXZ`,
    `radialComponent`, `meanBaseSy`, `meanSideSr`.
  - Section 3.2,  and – (lines 284–329):
    `Euclid2`, `embedXY`, `projXY`, `planarSliceField`, `partialDeriv2D`, `div2D`, `jacobian2D`,
    `planarDiscriminant`, `IsPlanarSaddle`, `IsPlanarNode`, `IsPlanarFocus`, `IsPlanarCenter`,
    `kappa2DComplex`, `streamline2DCurve`, `IsCylinderTEField`, `IsCylinderTMField`,
    `incidentCylinderTE`, `incidentCylinderTM`.

## Formalization Notes

See `README.md#formalization-notes`, `Papers/arxiv_2205_03482/Cylinder2D.lean`, and
`Papers/arxiv_2205_03482/MaxwellClassification3D.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03482

open Complex Filter Matrix MeasureTheory Metric Set
open scoped Topology

/-! ### 1. Euclidean & Complex Vector Field Primitives -/

/-- Two-dimensional real Euclidean space $\mathbb{R}^2$ equipped with the $L^2$ norm. -/
abbrev Euclid2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Coordinatewise complex conjugation on `Vec3C` ($\mathbb{C}^3$ with the $L^2$ norm). -/
def conjVec3C (v : Vec3C) : Vec3C :=
  WithLp.toLp 2 fun i ↦ starRingEnd ℂ (v i)

@[simp]
lemma conjVec3C_apply (v : Vec3C) (i : Fin 3) :
    conjVec3C v i = starRingEnd ℂ (v i) := by rfl

/-- Coordinatewise real part of a complex 3-vector in `Euclid3`. -/
def reVec3C (v : Vec3C) : Euclid3 :=
  WithLp.toLp 2 fun i ↦ (v i).re

@[simp]
lemma reVec3C_apply (v : Vec3C) (i : Fin 3) : reVec3C v i = (v i).re := by rfl

/-- Time-averaged monochromatic Poynting vector
$\mathrm{Re}(\mathbf{E} \times \overline{\mathbf{H}})$ of complex field amplitudes `E, H : Vec3C`
(normalized to unit prefactor). -/
def poyntingVecAt (E H : Vec3C) : Euclid3 :=
  reVec3C (crossVec3C E (conjVec3C H))

lemma poyntingVecAt_def (E H : Vec3C) :
    poyntingVecAt E H = reVec3C (crossVec3C E (conjVec3C H)) := by rfl

@[simp]
lemma poyntingVecAt_apply_zero (E H : Vec3C) :
    poyntingVecAt E H 0 =
      (E 1 * starRingEnd ℂ (H 2) - E 2 * starRingEnd ℂ (H 1)).re := by
  simp [poyntingVecAt, crossVec3C_apply_zero]

@[simp]
lemma poyntingVecAt_apply_one (E H : Vec3C) :
    poyntingVecAt E H 1 =
      (E 2 * starRingEnd ℂ (H 0) - E 0 * starRingEnd ℂ (H 2)).re := by
  simp [poyntingVecAt, crossVec3C_apply_one]

@[simp]
lemma poyntingVecAt_apply_two (E H : Vec3C) :
    poyntingVecAt E H 2 =
      (E 0 * starRingEnd ℂ (H 1) - E 1 * starRingEnd ℂ (H 0)).re := by
  simp [poyntingVecAt, crossVec3C_apply_two]

@[simp]
lemma poyntingVecAt_zero_left (H : Vec3C) : poyntingVecAt 0 H = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
lemma poyntingVecAt_zero_right (E : Vec3C) : poyntingVecAt E 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Spatial Poynting vector field associated to complex field profiles `E, H : Euclid3 → Vec3C`. -/
def poyntingField (E H : Euclid3 → Vec3C) (r : Euclid3) : Euclid3 :=
  poyntingVecAt (E r) (H r)

@[simp]
lemma poyntingField_apply (E H : Euclid3 → Vec3C) (r : Euclid3) :
    poyntingField E H r = poyntingVecAt (E r) (H r) := by rfl

/-- Source-free time-harmonic Maxwell curl equations with $\exp(-i\omega t)$ temporal convention,
wavenumber $k = \omega / c$, complex permittivity $\varepsilon$, and complex permeability $\mu$ on
a region $U \subseteq \mathbb{R}^3$:
$\nabla \times \mathbf{E} = i k \mu \mathbf{H}$ and
$\nabla \times \mathbf{H} = -i k \varepsilon \mathbf{E}$. -/
def IsMonochromaticMaxwell (k : ℝ) (ε μ : ℂ) (E H : Euclid3 → Vec3C)
    (U : Set Euclid3) : Prop :=
  ContDiffOn ℝ 1 E U ∧ ContDiffOn ℝ 1 H U ∧
    (∀ r ∈ U, classicalCurlVec3C E r = (Complex.I * (k : ℂ) * μ) • H r) ∧
    (∀ r ∈ U, classicalCurlVec3C H r = -(Complex.I * (k : ℂ) * ε) • E r)

@[simp]
lemma isMonochromaticMaxwell_iff {k : ℝ} {ε μ : ℂ} {E H : Euclid3 → Vec3C}
    {U : Set Euclid3} :
    IsMonochromaticMaxwell k ε μ E H U ↔
      ContDiffOn ℝ 1 E U ∧ ContDiffOn ℝ 1 H U ∧
        (∀ r ∈ U, classicalCurlVec3C E r = (Complex.I * (k : ℂ) * μ) • H r) ∧
        (∀ r ∈ U, classicalCurlVec3C H r = -(Complex.I * (k : ℂ) * ε) • E r) := by
  rfl

/-! ### 2. Streamlines, Dimensionless Scaling, and Singularity Classes -/

/-- Dimensional streamline trajectory satisfying
$(S_0 / c)\, d\mathbf{r}/dt = \mathbf{S}(\mathbf{r})$ on a time set `I`. -/
def IsStreamlineDim (S₀ c : ℝ) (S : Euclid3 → Euclid3) (r : ℝ → Euclid3)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∃ v : Euclid3, HasDerivAt r v t ∧ (S₀ / c) • v = S (r t)

@[simp]
lemma isStreamlineDim_iff {S₀ c : ℝ} {S : Euclid3 → Euclid3} {r : ℝ → Euclid3}
    {I : Set ℝ} :
    IsStreamlineDim S₀ c S r I ↔
      ∀ t ∈ I, ∃ v : Euclid3, HasDerivAt r v t ∧ (S₀ / c) • v = S (r t) := by
  rfl

/-- Dimensionless 3D autonomous streamline trajectory satisfying
$d\mathbf{r}/dt = \mathbf{S}(\mathbf{r})$ on a time set `I`. -/
def IsStreamline3D (S : Euclid3 → Euclid3) (r : ℝ → Euclid3) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt r (S (r t)) t

@[simp]
lemma isStreamline3D_iff {S : Euclid3 → Euclid3} {r : ℝ → Euclid3} {I : Set ℝ} :
    IsStreamline3D S r I ↔ ∀ t ∈ I, HasDerivAt r (S (r t)) t := by rfl

/-- Dimensionless 2D autonomous streamline trajectory satisfying
$d\mathbf{r}/dt = \mathbf{S}(\mathbf{r})$ on a time set `I`. -/
def IsStreamline2D (S : Euclid2 → Euclid2) (r : ℝ → Euclid2) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt r (S (r t)) t

@[simp]
lemma isStreamline2D_iff {S : Euclid2 → Euclid2} {r : ℝ → Euclid2} {I : Set ℝ} :
    IsStreamline2D S r I ↔ ∀ t ∈ I, HasDerivAt r (S (r t)) t := by rfl

/-- Dimensionless spatial coordinate rescaling $\mathbf{r}_{\mathrm{new}} = \mathbf{r} / R$. -/
def rescalePos (R : ℝ) (r : Euclid3) : Euclid3 :=
  (1 / R) • r

@[simp]
lemma rescalePos_apply (R : ℝ) (r : Euclid3) : rescalePos R r = (1 / R) • r := by rfl

/-- Dimensionless effective-time rescaling $t_{\mathrm{new}} = t c / R$. -/
def rescaleTime (c R : ℝ) (t : ℝ) : ℝ :=
  t * c / R

@[simp]
lemma rescaleTime_apply (c R t : ℝ) : rescaleTime c R t = t * c / R := by rfl

/-- Dimensionless Poynting-field rescaling
$\mathbf{S}_{\mathrm{new}}(\mathbf{r}_{\mathrm{new}}) =
\mathbf{S}(R\,\mathbf{r}_{\mathrm{new}}) / S_0$. -/
def rescaleField (R S₀ : ℝ) (S : Euclid3 → Euclid3) (rNew : Euclid3) : Euclid3 :=
  (1 / S₀) • S (R • rNew)

@[simp]
lemma rescaleField_apply (R S₀ : ℝ) (S : Euclid3 → Euclid3) (rNew : Euclid3) :
    rescaleField R S₀ S rNew = (1 / S₀) • S (R • rNew) := by rfl

/-- Poincaré equilibrium criterion for a 3D singular point: $\mathbf{S}(\mathbf{r}_0) = 0$. -/
def IsPoincareSingularity3D (S : Euclid3 → Euclid3) (r₀ : Euclid3) : Prop :=
  S r₀ = 0

@[simp]
lemma isPoincareSingularity3D_iff {S : Euclid3 → Euclid3} {r₀ : Euclid3} :
    IsPoincareSingularity3D S r₀ ↔ S r₀ = 0 := by rfl

/-- Poincaré equilibrium criterion for a 2D singular point: $\mathbf{S}(\mathbf{r}_0) = 0$. -/
def IsPoincareSingularity2D (S : Euclid2 → Euclid2) (r₀ : Euclid2) : Prop :=
  S r₀ = 0

@[simp]
lemma isPoincareSingularity2D_iff {S : Euclid2 → Euclid2} {r₀ : Euclid2} :
    IsPoincareSingularity2D S r₀ ↔ S r₀ = 0 := by rfl

/-- Geometric singularity criterion at $\mathbf{r}_0 \in \mathbb{R}^3$: either streamlines approach
$\mathbf{r}_0$ along two distinct limiting unit tangent directions (covering saddles, nodes, and
foci where tangent directions become undefined at $\mathbf{r}_0$), or arbitrarily small non-constant
closed streamline loops surround $\mathbf{r}_0$ (covering centers). -/
def IsGeometricSingularity3D (S : Euclid3 → Euclid3) (r₀ : Euclid3) : Prop :=
  (∃ (r₁ r₂ : ℝ → Euclid3) (I₁ I₂ : Set ℝ) (t₁ t₂ : ℕ → ℝ) (u₁ u₂ : Euclid3),
      IsStreamline3D S r₁ I₁ ∧ IsStreamline3D S r₂ I₂ ∧
      (∀ n, t₁ n ∈ I₁ ∧ S (r₁ (t₁ n)) ≠ 0) ∧
      (∀ n, t₂ n ∈ I₂ ∧ S (r₂ (t₂ n)) ≠ 0) ∧
      Tendsto (fun n ↦ r₁ (t₁ n)) atTop (𝓝 r₀) ∧
      Tendsto (fun n ↦ r₂ (t₂ n)) atTop (𝓝 r₀) ∧
      Tendsto (fun n ↦ ‖S (r₁ (t₁ n))‖⁻¹ • S (r₁ (t₁ n))) atTop (𝓝 u₁) ∧
      Tendsto (fun n ↦ ‖S (r₂ (t₂ n))‖⁻¹ • S (r₂ (t₂ n))) atTop (𝓝 u₂) ∧
      u₁ ≠ u₂) ∨
  (∀ δ > 0, ∃ (r : ℝ → Euclid3) (T : ℝ),
      0 < T ∧ IsStreamline3D S r univ ∧ Function.Periodic r T ∧
      (∃ s₁ s₂, r s₁ ≠ r s₂) ∧ (∀ t, r t ∈ ball r₀ δ))

lemma isGeometricSingularity3D_def (S : Euclid3 → Euclid3) (r₀ : Euclid3) :
    IsGeometricSingularity3D S r₀ ↔
      (∃ (r₁ r₂ : ℝ → Euclid3) (I₁ I₂ : Set ℝ) (t₁ t₂ : ℕ → ℝ) (u₁ u₂ : Euclid3),
          IsStreamline3D S r₁ I₁ ∧ IsStreamline3D S r₂ I₂ ∧
          (∀ n, t₁ n ∈ I₁ ∧ S (r₁ (t₁ n)) ≠ 0) ∧
          (∀ n, t₂ n ∈ I₂ ∧ S (r₂ (t₂ n)) ≠ 0) ∧
          Tendsto (fun n ↦ r₁ (t₁ n)) atTop (𝓝 r₀) ∧
          Tendsto (fun n ↦ r₂ (t₂ n)) atTop (𝓝 r₀) ∧
          Tendsto (fun n ↦ ‖S (r₁ (t₁ n))‖⁻¹ • S (r₁ (t₁ n))) atTop (𝓝 u₁) ∧
          Tendsto (fun n ↦ ‖S (r₂ (t₂ n))‖⁻¹ • S (r₂ (t₂ n))) atTop (𝓝 u₂) ∧
          u₁ ≠ u₂) ∨
      (∀ δ > 0, ∃ (r : ℝ → Euclid3) (T : ℝ),
          0 < T ∧ IsStreamline3D S r univ ∧ Function.Periodic r T ∧
          (∃ s₁ s₂, r s₁ ≠ r s₂) ∧ (∀ t, r t ∈ ball r₀ δ)) := by
  rfl

/-- An E-field-induced Poynting singularity: $\mathbf{S}(\mathbf{r}_0) = 0$ caused by
$\mathbf{E}(\mathbf{r}_0) = 0$. -/
def IsEFieldInduced (E H : Euclid3 → Vec3C) (r₀ : Euclid3) : Prop :=
  poyntingField E H r₀ = 0 ∧ E r₀ = 0

@[simp]
lemma isEFieldInduced_iff {E H : Euclid3 → Vec3C} {r₀ : Euclid3} :
    IsEFieldInduced E H r₀ ↔ poyntingField E H r₀ = 0 ∧ E r₀ = 0 := by rfl

/-- An H-field-induced Poynting singularity: $\mathbf{S}(\mathbf{r}_0) = 0$ caused by
$\mathbf{H}(\mathbf{r}_0) = 0$. -/
def IsHFieldInduced (E H : Euclid3 → Vec3C) (r₀ : Euclid3) : Prop :=
  poyntingField E H r₀ = 0 ∧ H r₀ = 0

@[simp]
lemma isHFieldInduced_iff {E H : Euclid3 → Vec3C} {r₀ : Euclid3} :
    IsHFieldInduced E H r₀ ↔ poyntingField E H r₀ = 0 ∧ H r₀ = 0 := by rfl

/-- A field-induced Poynting singularity: $\mathbf{S}(\mathbf{r}_0) = 0$ with
$\mathbf{E}(\mathbf{r}_0) = 0$ or $\mathbf{H}(\mathbf{r}_0) = 0$. -/
def IsFieldInduced (E H : Euclid3 → Vec3C) (r₀ : Euclid3) : Prop :=
  poyntingField E H r₀ = 0 ∧ (E r₀ = 0 ∨ H r₀ = 0)

@[simp]
lemma isFieldInduced_iff {E H : Euclid3 → Vec3C} {r₀ : Euclid3} :
    IsFieldInduced E H r₀ ↔ poyntingField E H r₀ = 0 ∧ (E r₀ = 0 ∨ H r₀ = 0) := by
  rfl

/-- A polarization-induced Poynting singularity: $\mathbf{S}(\mathbf{r}_0) = 0$ while both
$\mathbf{E}(\mathbf{r}_0) \neq 0$ and $\mathbf{H}(\mathbf{r}_0) \neq 0$. -/
def IsPolarizationInduced (E H : Euclid3 → Vec3C) (r₀ : Euclid3) : Prop :=
  poyntingField E H r₀ = 0 ∧ E r₀ ≠ 0 ∧ H r₀ ≠ 0

@[simp]
lemma isPolarizationInduced_iff {E H : Euclid3 → Vec3C} {r₀ : Euclid3} :
    IsPolarizationInduced E H r₀ ↔
      poyntingField E H r₀ = 0 ∧ E r₀ ≠ 0 ∧ H r₀ ≠ 0 := by rfl

/-! ### 3. 3D & 2D Divergence, Jacobians, Spectral Parameters, and Trajectories -/

/-- Classical 3D divergence $\mathrm{div}\,\mathbf{S} = \sum_{i=0}^2 \partial_i S_i$
on `Euclid3`. -/
def div3D (S : Euclid3 → Euclid3) (r : Euclid3) : ℝ :=
  ∑ i : Fin 3, partialDerivReal i (fun p ↦ S p i) r

lemma div3D_def (S : Euclid3 → Euclid3) (r : Euclid3) :
    div3D S r =
      partialDerivReal 0 (fun p ↦ S p 0) r +
      partialDerivReal 1 (fun p ↦ S p 1) r +
      partialDerivReal 2 (fun p ↦ S p 2) r := by
  simp only [div3D, Fin.sum_univ_three]

/-- 3D Jacobian matrix $s_{nm} = \partial S_n / \partial x_m$ at a point `r`. -/
def jacobian3D (S : Euclid3 → Euclid3) (r : Euclid3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun n m ↦ partialDerivReal m (fun p ↦ S p n) r

@[simp]
lemma jacobian3D_apply (S : Euclid3 → Euclid3) (r : Euclid3) (n m : Fin 3) :
    jacobian3D S r n m = partialDerivReal m (fun p ↦ S p n) r := by rfl

@[simp]
lemma trace_jacobian3D (S : Euclid3 → Euclid3) (r : Euclid3) :
    (jacobian3D S r).trace = div3D S r := by rfl

/-- Coordinate partial derivative on `Euclid2` along standard basis vector `j`. -/
def partialDeriv2D (j : Fin 2) (φ : Euclid2 → ℝ) (p : Euclid2) : ℝ :=
  fderiv ℝ φ p (EuclideanSpace.single j 1)

@[simp]
lemma partialDeriv2D_apply (j : Fin 2) (φ : Euclid2 → ℝ) (p : Euclid2) :
    partialDeriv2D j φ p = fderiv ℝ φ p (EuclideanSpace.single j 1) := by rfl

/-- Classical 2D divergence $\partial_x S_x + \partial_y S_y$ on `Euclid2`. -/
def div2D (S : Euclid2 → Euclid2) (p : Euclid2) : ℝ :=
  partialDeriv2D 0 (fun q ↦ S q 0) p + partialDeriv2D 1 (fun q ↦ S q 1) p

@[simp]
lemma div2D_apply (S : Euclid2 → Euclid2) (p : Euclid2) :
    div2D S p =
      partialDeriv2D 0 (fun q ↦ S q 0) p + partialDeriv2D 1 (fun q ↦ S q 1) p := by rfl

/-- 2D Jacobian matrix $s_{nm} = \partial S_n / \partial x_m$ at `p : Euclid2`. -/
def jacobian2D (S : Euclid2 → Euclid2) (p : Euclid2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun n m ↦ partialDeriv2D m (fun q ↦ S q n) p

@[simp]
lemma jacobian2D_apply (S : Euclid2 → Euclid2) (p : Euclid2) (n m : Fin 2) :
    jacobian2D S p n m = partialDeriv2D m (fun q ↦ S q n) p := by rfl

@[simp]
lemma trace_jacobian2D (S : Euclid2 → Euclid2) (p : Euclid2) :
    (jacobian2D S p).trace = div2D S p := by
  simp [Matrix.trace, Fin.sum_univ_two, div2D]

/-- Planar discriminant $(M_{00} - M_{11})^2 + 4 M_{01} M_{10}$ of a $2 \times 2$ real matrix. -/
def planarDiscriminant (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0

@[simp]
lemma planarDiscriminant_apply (M : Matrix (Fin 2) (Fin 2) ℝ) :
    planarDiscriminant M = (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0 := by rfl

/-- A non-degenerate planar saddle: $\det M < 0$ (two real eigenvalues of opposite signs). -/
def IsPlanarSaddle (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  M.det < 0

@[simp]
lemma isPlanarSaddle_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    IsPlanarSaddle M ↔ M.det < 0 := by rfl

/-- A generic planar node with distinct real eigenvalues of identical sign:
$0 < \det M$ and $0 < \mathrm{planarDiscriminant}(M)$. -/
def IsPlanarNode (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  0 < M.det ∧ 0 < planarDiscriminant M

@[simp]
lemma isPlanarNode_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    IsPlanarNode M ↔ 0 < M.det ∧ 0 < planarDiscriminant M := by rfl

/-- A planar focus (spiral): $\mathrm{tr}(M) \neq 0$ and $\mathrm{planarDiscriminant}(M) < 0$. -/
def IsPlanarFocus (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  M.trace ≠ 0 ∧ planarDiscriminant M < 0

@[simp]
lemma isPlanarFocus_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    IsPlanarFocus M ↔ M.trace ≠ 0 ∧ planarDiscriminant M < 0 := by rfl

/-- A linear planar center: $\mathrm{tr}(M) = 0$ and $\mathrm{planarDiscriminant}(M) < 0$. -/
def IsPlanarCenter (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  M.trace = 0 ∧ planarDiscriminant M < 0

@[simp]
lemma isPlanarCenter_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    IsPlanarCenter M ↔ M.trace = 0 ∧ planarDiscriminant M < 0 := by rfl

/-- Invariance of the coordinate plane $y = 0$ for a 3D vector field: $S_y(x, 0, z) = 0$ for all
$x, z \in \mathbb{R}$. -/
def IsInvariantPlaneYZero (S : Euclid3 → Euclid3) : Prop :=
  ∀ x z : ℝ, S (WithLp.toLp 2 ![x, 0, z]) 1 = 0

@[simp]
lemma isInvariantPlaneYZero_iff {S : Euclid3 → Euclid3} :
    IsInvariantPlaneYZero S ↔ ∀ x z : ℝ, S (WithLp.toLp 2 ![x, 0, z]) 1 = 0 := by rfl

/-- The $2 \times 2$ in-plane $(x, z)$ Jacobian submatrix
$\begin{pmatrix} J_{00} & J_{02} \\ J_{20} & J_{22} \end{pmatrix}$ on $y = 0$. -/
def inPlaneSubmatrix (J : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![J 0 0, J 0 2], ![J 2 0, J 2 2]]

@[simp]
lemma inPlaneSubmatrix_zero_zero (J : Matrix (Fin 3) (Fin 3) ℝ) :
    inPlaneSubmatrix J 0 0 = J 0 0 := by rfl

@[simp]
lemma inPlaneSubmatrix_zero_one (J : Matrix (Fin 3) (Fin 3) ℝ) :
    inPlaneSubmatrix J 0 1 = J 0 2 := by rfl

@[simp]
lemma inPlaneSubmatrix_one_zero (J : Matrix (Fin 3) (Fin 3) ℝ) :
    inPlaneSubmatrix J 1 0 = J 2 0 := by rfl

@[simp]
lemma inPlaneSubmatrix_one_one (J : Matrix (Fin 3) (Fin 3) ℝ) :
    inPlaneSubmatrix J 1 1 = J 2 2 := by rfl

/-- In-plane expansion/contraction index $\gamma = (s_{xx} + s_{zz}) / 2$. -/
def gamma3D (J : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (J 0 0 + J 2 2) / 2

@[simp]
lemma gamma3D_apply (J : Matrix (Fin 3) (Fin 3) ℝ) :
    gamma3D J = (J 0 0 + J 2 2) / 2 := by rfl

/-- In-plane discriminant $(s_{xx} - s_{zz})^2 + 4 s_{xz} s_{zx}$ of a 3D Jacobian on $y = 0$. -/
def inPlaneDiscriminant3D (J : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (J 0 0 - J 2 2) ^ 2 + 4 * J 0 2 * J 2 0

@[simp]
lemma inPlaneDiscriminant3D_apply (J : Matrix (Fin 3) (Fin 3) ℝ) :
    inPlaneDiscriminant3D J = (J 0 0 - J 2 2) ^ 2 + 4 * J 0 2 * J 2 0 := by rfl

/-- Real spectral half-splitting $\alpha = \sqrt{(s_{xx} - s_{zz})^2 + 4 s_{xz} s_{zx}} / 2$ for
nonnegative in-plane discriminant. -/
def alpha3DReal (J : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt (inPlaneDiscriminant3D J) / 2

@[simp]
lemma alpha3DReal_apply (J : Matrix (Fin 3) (Fin 3) ℝ) :
    alpha3DReal J = Real.sqrt (inPlaneDiscriminant3D J) / 2 := by rfl

/-- Complex spectral half-splitting $\alpha \in \mathbb{C}$ satisfying
$\alpha^2 = ((s_{xx} - s_{zz})^2 + 4 s_{xz} s_{zx}) / 4$ unconditionally for both positive and
negative in-plane discriminants. -/
def alpha3DComplex (J : Matrix (Fin 3) (Fin 3) ℝ) : ℂ :=
  if 0 ≤ inPlaneDiscriminant3D J then
    ((Real.sqrt (inPlaneDiscriminant3D J) / 2 : ℝ) : ℂ)
  else
    Complex.I * ((Real.sqrt (-inPlaneDiscriminant3D J) / 2 : ℝ) : ℂ)

lemma alpha3DComplex_def (J : Matrix (Fin 3) (Fin 3) ℝ) :
    alpha3DComplex J =
      if 0 ≤ inPlaneDiscriminant3D J then
        ((Real.sqrt (inPlaneDiscriminant3D J) / 2 : ℝ) : ℂ)
      else
        Complex.I * ((Real.sqrt (-inPlaneDiscriminant3D J) / 2 : ℝ) : ℂ) := by rfl

/-- A 3D focus-saddle singularity with invariant plane $y = 0$: decoupled transversal row
($J_{10} = J_{12} = 0$), an in-plane focus on $(x, z)$, and transversal eigenvalue $J_{11}$ of
strictly opposite sign to the in-plane index $\gamma$. -/
def IsFocusSaddle3D (J : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  J 1 0 = 0 ∧ J 1 2 = 0 ∧ IsPlanarFocus (inPlaneSubmatrix J) ∧ J 1 1 * gamma3D J < 0

@[simp]
lemma isFocusSaddle3D_iff {J : Matrix (Fin 3) (Fin 3) ℝ} :
    IsFocusSaddle3D J ↔
      J 1 0 = 0 ∧ J 1 2 = 0 ∧ IsPlanarFocus (inPlaneSubmatrix J) ∧ J 1 1 * gamma3D J < 0 := by
  rfl

/-- Exact complex-unified $x(t)$ component of the linearized streamline on $y = 0$:
$\mathrm{Re}\!\left(e^{\gamma t}\left[\frac{2 c_2 s_{xz} + c_1 (s_{xx} - s_{zz})}{2\alpha}
\sinh(\alpha t) + c_1 \cosh(\alpha t)\right]\right)$. -/
def streamline3DInPlaneX (J : Matrix (Fin 3) (Fin 3) ℝ) (α : ℂ) (c₁ c₂ t : ℝ) : ℝ :=
  Real.exp (gamma3D J * t) *
    ((((2 * c₂ * J 0 2 + c₁ * (J 0 0 - J 2 2) : ℝ) : ℂ) / (2 * α) *
        Complex.sinh (α * (t : ℂ)) +
      (c₁ : ℂ) * Complex.cosh (α * (t : ℂ)))).re

lemma streamline3DInPlaneX_def (J : Matrix (Fin 3) (Fin 3) ℝ) (α : ℂ) (c₁ c₂ t : ℝ) :
    streamline3DInPlaneX J α c₁ c₂ t =
      Real.exp (gamma3D J * t) *
        ((((2 * c₂ * J 0 2 + c₁ * (J 0 0 - J 2 2) : ℝ) : ℂ) / (2 * α) *
            Complex.sinh (α * (t : ℂ)) +
          (c₁ : ℂ) * Complex.cosh (α * (t : ℂ)))).re := by rfl

/-- Exact complex-unified $z(t)$ component of the linearized streamline on $y = 0$:
$\mathrm{Re}\!\left(e^{\gamma t}\left[\frac{2 c_1 s_{zx} + c_2 (s_{zz} - s_{xx})}{2\alpha}
\sinh(\alpha t) + c_2 \cosh(\alpha t)\right]\right)$. -/
def streamline3DInPlaneZ (J : Matrix (Fin 3) (Fin 3) ℝ) (α : ℂ) (c₁ c₂ t : ℝ) : ℝ :=
  Real.exp (gamma3D J * t) *
    ((((2 * c₁ * J 2 0 + c₂ * (J 2 2 - J 0 0) : ℝ) : ℂ) / (2 * α) *
        Complex.sinh (α * (t : ℂ)) +
      (c₂ : ℂ) * Complex.cosh (α * (t : ℂ)))).re

lemma streamline3DInPlaneZ_def (J : Matrix (Fin 3) (Fin 3) ℝ) (α : ℂ) (c₁ c₂ t : ℝ) :
    streamline3DInPlaneZ J α c₁ c₂ t =
      Real.exp (gamma3D J * t) *
        ((((2 * c₁ * J 2 0 + c₂ * (J 2 2 - J 0 0) : ℝ) : ℂ) / (2 * α) *
            Complex.sinh (α * (t : ℂ)) +
          (c₂ : ℂ) * Complex.cosh (α * (t : ℂ)))).re := by rfl

/-- Complex 2D eigenvalue $\kappa = \sqrt{s_{xx}^2 + s_{xy} s_{yx}} \in \mathbb{C}$ satisfying
$\kappa^2 = s_{xx}^2 + s_{xy} s_{yx}$ unconditionally for both saddles and centers. -/
def kappa2DComplex (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  let d := M 0 0 ^ 2 + M 0 1 * M 1 0
  if 0 ≤ d then ((Real.sqrt d : ℝ) : ℂ) else Complex.I * ((Real.sqrt (-d) : ℝ) : ℂ)

lemma kappa2DComplex_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    kappa2DComplex M =
      if 0 ≤ M 0 0 ^ 2 + M 0 1 * M 1 0 then
        ((Real.sqrt (M 0 0 ^ 2 + M 0 1 * M 1 0) : ℝ) : ℂ)
      else
        Complex.I * ((Real.sqrt (-(M 0 0 ^ 2 + M 0 1 * M 1 0)) : ℝ) : ℂ) := by rfl

/-- Exact 2D linearized divergence-free streamline trajectory $(x(t), y(t)) \in \mathbb{R}^2$:
$x(t) = \mathrm{Re}\!\left(c_1 \cosh(\kappa t) + \frac{c_1 s_{xx} + c_2 s_{xy}}{\kappa}
\sinh(\kappa t)\right)$ and
$y(t) = \mathrm{Re}\!\left(c_2 \cosh(\kappa t) + \frac{c_1 s_{yx} - c_2 s_{xx}}{\kappa}
\sinh(\kappa t)\right)$. -/
def streamline2DCurve (M : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℂ) (c₁ c₂ t : ℝ) : Euclid2 :=
  WithLp.toLp 2
    ![(((c₁ : ℂ) * Complex.cosh (κ * (t : ℂ)) +
          ((c₁ * M 0 0 + c₂ * M 0 1 : ℝ) : ℂ) / κ * Complex.sinh (κ * (t : ℂ)))).re,
      (((c₂ : ℂ) * Complex.cosh (κ * (t : ℂ)) +
          ((c₁ * M 1 0 - c₂ * M 0 0 : ℝ) : ℂ) / κ * Complex.sinh (κ * (t : ℂ)))).re]

@[simp]
lemma streamline2DCurve_apply_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℂ) (c₁ c₂ t : ℝ) :
    streamline2DCurve M κ c₁ c₂ t 0 =
      (((c₁ : ℂ) * Complex.cosh (κ * (t : ℂ)) +
          ((c₁ * M 0 0 + c₂ * M 0 1 : ℝ) : ℂ) / κ * Complex.sinh (κ * (t : ℂ)))).re := by rfl

@[simp]
lemma streamline2DCurve_apply_one (M : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℂ) (c₁ c₂ t : ℝ) :
    streamline2DCurve M κ c₁ c₂ t 1 =
      (((c₂ : ℂ) * Complex.cosh (κ * (t : ℂ)) +
          ((c₁ * M 1 0 - c₂ * M 0 0 : ℝ) : ℂ) / κ * Complex.sinh (κ * (t : ℂ)))).re := by rfl

/-! ### 4. Cylinder Surface Averages Around a 3D Singular Point -/

/-- Cylindrical slice embedding
$(y, w) \mapsto \mathbf{r}_0 + (\mathrm{Re}\,w,\, y,\, \mathrm{Im}\,w)$ parallel to the $(x, z)$
plane around $\mathbf{r}_0 \in \mathbb{R}^3$. -/
def embedXZ (r₀ : Euclid3) (y : ℝ) (w : ℂ) : Euclid3 :=
  r₀ + WithLp.toLp 2 ![w.re, y, w.im]

@[simp]
lemma embedXZ_apply_zero (r₀ : Euclid3) (y : ℝ) (w : ℂ) :
    embedXZ r₀ y w 0 = r₀ 0 + w.re := by rfl

@[simp]
lemma embedXZ_apply_one (r₀ : Euclid3) (y : ℝ) (w : ℂ) :
    embedXZ r₀ y w 1 = r₀ 1 + y := by rfl

@[simp]
lemma embedXZ_apply_two (r₀ : Euclid3) (y : ℝ) (w : ℂ) :
    embedXZ r₀ y w 2 = r₀ 2 + w.im := by rfl

/-- Outward radial component $S_r = S_x \cos\varphi + S_z \sin\varphi$ on the side wall of the
right circular cylinder of radius `r` centered at `r₀` at height offset `y` and angle `φ`. -/
def radialComponent (S : Euclid3 → Euclid3) (r₀ : Euclid3) (r y φ : ℝ) : ℝ :=
  S (embedXZ r₀ y (circleMap 0 r φ)) 0 * Real.cos φ +
    S (embedXZ r₀ y (circleMap 0 r φ)) 2 * Real.sin φ

@[simp]
lemma radialComponent_apply (S : Euclid3 → Euclid3) (r₀ : Euclid3) (r y φ : ℝ) :
    radialComponent S r₀ r y φ =
      S (embedXZ r₀ y (circleMap 0 r φ)) 0 * Real.cos φ +
        S (embedXZ r₀ y (circleMap 0 r φ)) 2 * Real.sin φ := by rfl

/-- Mean value $\langle S_y \rangle$ of the transversal component $S_y$ over the circular base disk
of radius `r` at height offset `y` from `r₀`. -/
def meanBaseSy (S : Euclid3 → Euclid3) (r₀ : Euclid3) (r y : ℝ) : ℝ :=
  ⨍ w in ball (0 : ℂ) r, S (embedXZ r₀ y w) 1

lemma meanBaseSy_def (S : Euclid3 → Euclid3) (r₀ : Euclid3) (r y : ℝ) :
    meanBaseSy S r₀ r y = ⨍ w in ball (0 : ℂ) r, S (embedXZ r₀ y w) 1 := by rfl

/-- Mean value $\langle S_r \rangle$ of the outward radial component $S_r$ over the side wall of
the right circular cylinder of base radius `r` and height `2 * h` (`y' ∈ [-h, h]`) around `r₀`
(with area element $r\,d\varphi\,dy'$ divided by side-wall area $4\pi r h$). -/
def meanSideSr (S : Euclid3 → Euclid3) (r₀ : Euclid3) (r h : ℝ) : ℝ :=
  (1 / (4 * Real.pi * h)) *
    ∫ y' in (-h)..h, ∫ φ in (0 : ℝ)..(2 * Real.pi), radialComponent S r₀ r y' φ

lemma meanSideSr_def (S : Euclid3 → Euclid3) (r₀ : Euclid3) (r h : ℝ) :
    meanSideSr S r₀ r h =
      (1 / (4 * Real.pi * h)) *
        ∫ y' in (-h)..h, ∫ φ in (0 : ℝ)..(2 * Real.pi), radialComponent S r₀ r y' φ := by rfl

/-! ### 5. Invariant-Plane Mirror Symmetries and 2D Cylinder TE/TM Geometries -/

/-- Mirror reflection $(x, y, z) \mapsto (x, -y, z)$ across the plane $y = 0$. -/
def reflectY (r : Euclid3) : Euclid3 :=
  WithLp.toLp 2 ![r 0, -r 1, r 2]

@[simp]
lemma reflectY_apply_zero (r : Euclid3) : reflectY r 0 = r 0 := by rfl

@[simp]
lemma reflectY_apply_one (r : Euclid3) : reflectY r 1 = -r 1 := by rfl

@[simp]
lemma reflectY_apply_two (r : Euclid3) : reflectY r 2 = r 2 := by rfl

@[simp]
lemma reflectY_reflectY (r : Euclid3) : reflectY (reflectY r) = r := by
  ext i; fin_cases i <;> simp

/-- Mirror-symmetry condition across $y = 0$ when $y = 0$ is parallel to the plane of
electric-field oscillations ($\mathbf{E}$ polar-even, $\mathbf{H}$ axial-even under
$y \mapsto -y$). -/
def IsEOscillationMirrorField (E H : Euclid3 → Vec3C) : Prop :=
  ∀ r : Euclid3,
    E (reflectY r) 0 = E r 0 ∧ E (reflectY r) 1 = -E r 1 ∧ E (reflectY r) 2 = E r 2 ∧
    H (reflectY r) 0 = -H r 0 ∧ H (reflectY r) 1 = H r 1 ∧ H (reflectY r) 2 = -H r 2

@[simp]
lemma isEOscillationMirrorField_iff {E H : Euclid3 → Vec3C} :
    IsEOscillationMirrorField E H ↔
      ∀ r : Euclid3,
        E (reflectY r) 0 = E r 0 ∧ E (reflectY r) 1 = -E r 1 ∧ E (reflectY r) 2 = E r 2 ∧
        H (reflectY r) 0 = -H r 0 ∧ H (reflectY r) 1 = H r 1 ∧ H (reflectY r) 2 = -H r 2 := by
  rfl

/-- Mirror-symmetry condition across $y = 0$ when $y = 0$ is parallel to the plane of
magnetic-field oscillations ($\mathbf{H}$ tangential, $\mathbf{E}$ normal on $y = 0$). -/
def IsHOscillationMirrorField (E H : Euclid3 → Vec3C) : Prop :=
  ∀ r : Euclid3,
    E (reflectY r) 0 = -E r 0 ∧ E (reflectY r) 1 = E r 1 ∧ E (reflectY r) 2 = -E r 2 ∧
    H (reflectY r) 0 = H r 0 ∧ H (reflectY r) 1 = -H r 1 ∧ H (reflectY r) 2 = H r 2

@[simp]
lemma isHOscillationMirrorField_iff {E H : Euclid3 → Vec3C} :
    IsHOscillationMirrorField E H ↔
      ∀ r : Euclid3,
        E (reflectY r) 0 = -E r 0 ∧ E (reflectY r) 1 = E r 1 ∧ E (reflectY r) 2 = -E r 2 ∧
        H (reflectY r) 0 = H r 0 ∧ H (reflectY r) 1 = -H r 1 ∧ H (reflectY r) 2 = H r 2 := by
  rfl

/-- Inclusion of `Euclid2` into the $z = 0$ cross-section plane of a cylinder along the $z$-axis. -/
def embedXY (p : Euclid2) : Euclid3 :=
  WithLp.toLp 2 ![p 0, p 1, 0]

@[simp]
lemma embedXY_apply_zero (p : Euclid2) : embedXY p 0 = p 0 := by rfl

@[simp]
lemma embedXY_apply_one (p : Euclid2) : embedXY p 1 = p 1 := by rfl

@[simp]
lemma embedXY_apply_two (p : Euclid2) : embedXY p 2 = 0 := by rfl

/-- Orthogonal projection of `Euclid3` onto the $(x, y)$ cylinder cross-section `Euclid2`. -/
def projXY (r : Euclid3) : Euclid2 :=
  WithLp.toLp 2 ![r 0, r 1]

@[simp]
lemma projXY_apply_zero (r : Euclid3) : projXY r 0 = r 0 := by rfl

@[simp]
lemma projXY_apply_one (r : Euclid3) : projXY r 1 = r 1 := by rfl

/-- Planar 2D vector field induced on the $z = 0$ cross-section of a 3D vector field. -/
def planarSliceField (S : Euclid3 → Euclid3) (p : Euclid2) : Euclid2 :=
  projXY (S (embedXY p))

@[simp]
lemma planarSliceField_apply_zero (S : Euclid3 → Euclid3) (p : Euclid2) :
    planarSliceField S p 0 = S (embedXY p) 0 := by rfl

@[simp]
lemma planarSliceField_apply_one (S : Euclid3 → Euclid3) (p : Euclid2) :
    planarSliceField S p 1 = S (embedXY p) 1 := by rfl

/-- Transverse-electric (TE) 2D cylinder field configuration (cylinder axis along $z$):
fields are $z$-translation invariant, $\mathbf{E}$ lies in the $(x, y)$ plane ($E_z = 0$), and
$\mathbf{H}$ is parallel to the cylinder axis ($H_x = H_y = 0$). -/
def IsCylinderTEField (E H : Euclid3 → Vec3C) : Prop :=
  (∀ r : Euclid3, E r = E (WithLp.toLp 2 ![r 0, r 1, 0]) ∧
      H r = H (WithLp.toLp 2 ![r 0, r 1, 0])) ∧
  (∀ r : Euclid3, E r 2 = 0 ∧ H r 0 = 0 ∧ H r 1 = 0)

@[simp]
lemma isCylinderTEField_iff {E H : Euclid3 → Vec3C} :
    IsCylinderTEField E H ↔
      (∀ r : Euclid3, E r = E (WithLp.toLp 2 ![r 0, r 1, 0]) ∧
          H r = H (WithLp.toLp 2 ![r 0, r 1, 0])) ∧
      (∀ r : Euclid3, E r 2 = 0 ∧ H r 0 = 0 ∧ H r 1 = 0) := by rfl

/-- Transverse-magnetic (TM) 2D cylinder field configuration (cylinder axis along $z$):
fields are $z$-translation invariant, $\mathbf{H}$ lies in the $(x, y)$ plane ($H_z = 0$), and
$\mathbf{E}$ is parallel to the cylinder axis ($E_x = E_y = 0$). -/
def IsCylinderTMField (E H : Euclid3 → Vec3C) : Prop :=
  (∀ r : Euclid3, E r = E (WithLp.toLp 2 ![r 0, r 1, 0]) ∧
      H r = H (WithLp.toLp 2 ![r 0, r 1, 0])) ∧
  (∀ r : Euclid3, E r 0 = 0 ∧ E r 1 = 0 ∧ H r 2 = 0)

@[simp]
lemma isCylinderTMField_iff {E H : Euclid3 → Vec3C} :
    IsCylinderTMField E H ↔
      (∀ r : Euclid3, E r = E (WithLp.toLp 2 ![r 0, r 1, 0]) ∧
          H r = H (WithLp.toLp 2 ![r 0, r 1, 0])) ∧
      (∀ r : Euclid3, E r 0 = 0 ∧ E r 1 = 0 ∧ H r 2 = 0) := by rfl

/-- Incident TE plane wave propagating antiparallel to the $x$-axis ($\mathbf{k} = (-k, 0, 0)$),
with $\mathbf{E}_{\mathrm{inc}} = (0, -E_0 e^{-ikx}, 0)$ in the $(x, y)$ plane and
$\mathbf{H}_{\mathrm{inc}} = (0, 0, E_0 e^{-ikx})$ along the cylinder axis $z$. -/
def incidentCylinderTE (k E₀ : ℝ) : (Euclid3 → Vec3C) × (Euclid3 → Vec3C) :=
  (fun r ↦ WithLp.toLp 2 ![0, -(E₀ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r 0 : ℂ)), 0],
   fun r ↦ WithLp.toLp 2 ![0, 0, (E₀ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r 0 : ℂ))])

@[simp]
lemma incidentCylinderTE_fst_apply (k E₀ : ℝ) (r : Euclid3) :
    (incidentCylinderTE k E₀).1 r =
      WithLp.toLp 2 ![0, -(E₀ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r 0 : ℂ)), 0] := by
  rfl

@[simp]
lemma incidentCylinderTE_snd_apply (k E₀ : ℝ) (r : Euclid3) :
    (incidentCylinderTE k E₀).2 r =
      WithLp.toLp 2 ![0, 0, (E₀ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r 0 : ℂ))] := by
  rfl

/-- Incident TM plane wave propagating antiparallel to the $x$-axis ($\mathbf{k} = (-k, 0, 0)$),
with $\mathbf{E}_{\mathrm{inc}} = (0, 0, E_0 e^{-ikx})$ along the cylinder axis $z$ and
$\mathbf{H}_{\mathrm{inc}} = (0, E_0 e^{-ikx}, 0)$ in the $(x, y)$ plane. -/
def incidentCylinderTM (k E₀ : ℝ) : (Euclid3 → Vec3C) × (Euclid3 → Vec3C) :=
  (fun r ↦ WithLp.toLp 2 ![0, 0, (E₀ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r 0 : ℂ))],
   fun r ↦ WithLp.toLp 2 ![0, (E₀ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r 0 : ℂ)), 0])

@[simp]
lemma incidentCylinderTM_fst_apply (k E₀ : ℝ) (r : Euclid3) :
    (incidentCylinderTM k E₀).1 r =
      WithLp.toLp 2 ![0, 0, (E₀ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r 0 : ℂ))] := by
  rfl

@[simp]
lemma incidentCylinderTM_snd_apply (k E₀ : ℝ) (r : Euclid3) :
    (incidentCylinderTM k E₀).2 r =
      WithLp.toLp 2 ![0, (E₀ : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (r 0 : ℂ)), 0] := by
  rfl

end Papers.arxiv_2205_03482
