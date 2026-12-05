module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Panayotaros, R. M. Vargas-Magaña, "Water
   wave problem with inclined walls", arXiv:2205.01585 (v1), https://arxiv.org/abs/2205.01585,
   DOI: https://doi.org/10.1016/j.euromechflu.2022.07.008. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Geometry and Potentials for the $45^\circ$ Inclined-Wall Water-Wave Problem

Foundational definitions and planar potential-calculus API for P. Panayotaros and
R. M. Vargas-Magaña, *Water wave problem with inclined walls* (`arXiv:2205.01585v1`), §2, §2.2,
§2.3, §2.4, and §2.5.

## Main declarations

- `Papers.arxiv_2205_01585.Plane`, `Papers.arxiv_2205_01585.point2`: canonical Euclidean plane
  `EuclideanSpace ℝ (Fin 2)` and coordinate constructor `[x, y]`.
- `Papers.arxiv_2205_01585.partialX`, `Papers.arxiv_2205_01585.partialY`,
  `Papers.arxiv_2205_01585.partialXX`, `Papers.arxiv_2205_01585.partialXY`,
  `Papers.arxiv_2205_01585.partialYY`: coordinate partial derivatives bridged to Mathlib's
  `gradient` and `Laplacian.laplacian` (`Δ`).
- `Papers.arxiv_2205_01585.wedgeDomain`, `Papers.arxiv_2205_01585.wedgeInterior`,
  `Papers.arxiv_2205_01585.wedgeBoundary`, `Papers.arxiv_2205_01585.rightWall`,
  `Papers.arxiv_2205_01585.leftWall`, `Papers.arxiv_2205_01585.restSurface`,
  `Papers.arxiv_2205_01585.restTriangle`: $45^\circ$ channel geometry.
- `Papers.arxiv_2205_01585.SatisfiesWallNeumann`, `Papers.arxiv_2205_01585.IsWedgePotential`:
  homogeneous Neumann wall condition $\hat n \cdot \nabla V = 0$ at $\partial\mathcal{W}$ and
  harmonicity in $\mathcal{W}$.
- `Papers.arxiv_2205_01585.fluidVolume`, `Papers.arxiv_2205_01585.eulerSurface`,
  `Papers.arxiv_2205_01585.SatisfiesKinematicTransport`,
  `Papers.arxiv_2205_01585.SatisfiesBernoulliEq`,
  `Papers.arxiv_2205_01585.SatisfiesLinearizedEvolution`,
  `Papers.arxiv_2205_01585.IsNormalModeEigenpair`: fluid area functional, Euler surface map,
  gravity water-wave equations of motion, and linearized eigenvalue problem.

## Source correspondence

- `Beach-Model-1-May19-2022-Text.tex`,  (lines 257--264):
  `wedgeDomain`, `wedgeBoundary`, `wedgeInterior`, `rightWall`, `leftWall`, `restSurface`,
  `restTriangle`.
- `Beach-Model-1-May19-2022-Text.tex`,  (lines 272--276):
  `fluidVolume`, `fluidVolume_restSurface`.
- `Beach-Model-1-May19-2022-Text.tex`, §2.1--§2.2 (lines 296--301, 461--480):
  `SatisfiesWallNeumann`, `IsWedgePotential`, `IsWedgePotential.gradient_zero`.
- `Beach-Model-1-May19-2022-Text.tex`, --
  (lines 508--519): `SatisfiesKinematicTransport`, `SatisfiesBernoulliEq`.
- `Beach-Model-1-May19-2022-Text.tex`,  (lines 553--556): `eulerSurface`.
- `Beach-Model-1-May19-2022-Text.tex`, --
  (lines 634--672): `SatisfiesLinearizedEvolution`, `IsNormalModeEigenpair`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01585

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Real InnerProductSpace Topology

/-! ### Planar Euclidean coordinates and partial derivatives -/

/-- The canonical Euclidean plane $\mathbb{R}^2$ carrying the fluid domain. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Construct the planar point $[x, y] \in \mathbb{R}^2$. -/
def point2 (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

theorem point2_def (x y : ℝ) : point2 x y = WithLp.toLp 2 ![x, y] := by rfl

@[simp, grind =]
theorem point2_zero_apply (x y : ℝ) : point2 x y 0 = x := by rfl

@[simp, grind =]
theorem point2_one_apply (x y : ℝ) : point2 x y 1 = y := by rfl

@[simp]
theorem point2_eta (r : Plane) : point2 (r 0) (r 1) = r := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem point2_zero_zero : point2 0 0 = (0 : Plane) := by
  ext i; fin_cases i <;> rfl

theorem point2_eq_iff {x₁ y₁ x₂ y₂ : ℝ} :
    point2 x₁ y₁ = point2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congr_arg (fun r : Plane ↦ r 0) h,
      by simpa using congr_arg (fun r : Plane ↦ r 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem point2_add (x₁ y₁ x₂ y₂ : ℝ) :
    point2 (x₁ + x₂) (y₁ + y₂) = point2 x₁ y₁ + point2 x₂ y₂ := by
  ext i; fin_cases i <;> rfl

theorem point2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    point2 (x₁ - x₂) (y₁ - y₂) = point2 x₁ y₁ - point2 x₂ y₂ := by
  ext i; fin_cases i <;> rfl

theorem point2_neg (x y : ℝ) : point2 (-x) (-y) = -point2 x y := by
  ext i; fin_cases i <;> rfl

theorem point2_smul (c x y : ℝ) : point2 (c * x) (c * y) = c • point2 x y := by
  ext i; fin_cases i <;> rfl

theorem point2_eq_add_single (x y : ℝ) :
    point2 x y = x • EuclideanSpace.single 0 (1 : ℝ) + y • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

theorem inner_point2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪point2 x₁ y₁, point2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

theorem norm_sq_point2 (x y : ℝ) : ‖point2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_point2, sq, sq]

theorem norm_point2_le (x y : ℝ) : ‖point2 x y‖ ≤ |x| + |y| := by
  have hsq : ‖point2 x y‖ ^ 2 ≤ (|x| + |y|) ^ 2 := by
    rw [norm_sq_point2, add_sq, sq_abs, sq_abs]
    nlinarith [abs_nonneg x, abs_nonneg y]
  nlinarith [norm_nonneg (point2 x y), abs_nonneg x, abs_nonneg y]

theorem norm_e0_plane : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
  have he : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Plane) = point2 1 0 := by
    ext i; fin_cases i <;> simp [point2_zero_apply, point2_one_apply]
  have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [he, norm_sq_point2]; norm_num
  nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))]

theorem norm_e1_plane : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by
  have he : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : Plane) = point2 0 1 := by
    ext i; fin_cases i <;> simp [point2_zero_apply, point2_one_apply]
  have hsq : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [he, norm_sq_point2]; norm_num
  nlinarith [norm_nonneg (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))]

/-- Continuity of `[f z, g z]` from continuity of its two scalar components. -/
theorem continuous_point2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z ↦ point2 (f z) (g z)) := by
  have heq : (fun z ↦ point2 (f z) (g z)) =
      fun z ↦ f z • EuclideanSpace.single 0 (1 : ℝ) + g z • EuclideanSpace.single 1 (1 : ℝ) := by
    funext z
    exact point2_eq_add_single (f z) (g z)
  rw [heq]
  exact (hf.smul continuous_const).add (hg.smul continuous_const)

/-- Smoothness of `[f z, g z]` from smoothness of its two scalar components. -/
theorem contDiff_point2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun z ↦ point2 (f z) (g z)) := by
  have heq : (fun z ↦ point2 (f z) (g z)) =
      fun z ↦ f z • EuclideanSpace.single 0 (1 : ℝ) + g z • EuclideanSpace.single 1 (1 : ℝ) := by
    funext z
    exact point2_eq_add_single (f z) (g z)
  rw [heq]
  exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

/-- Smoothness of the first coordinate projection `r ↦ r 0` on `Plane`. -/
theorem contDiff_coord0 {n : WithTop ℕ∞} : ContDiff ℝ n (fun r : Plane ↦ r 0) := by
  have heq : (fun r : Plane ↦ r 0) =
      fun r : Plane ↦ ⟪r, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ := by
    funext r
    simp [EuclideanSpace.inner_single_right]
  rw [heq]
  exact contDiff_id.inner ℝ contDiff_const

/-- Smoothness of the second coordinate projection `r ↦ r 1` on `Plane`. -/
theorem contDiff_coord1 {n : WithTop ℕ∞} : ContDiff ℝ n (fun r : Plane ↦ r 1) := by
  have heq : (fun r : Plane ↦ r 1) =
      fun r : Plane ↦ ⟪r, EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ := by
    funext r
    simp [EuclideanSpace.inner_single_right]
  rw [heq]
  exact contDiff_id.inner ℝ contDiff_const

/-- Derivative of a planar curve constructed via `point2`. -/
theorem hasDerivAt_point2 {X Y : ℝ → ℝ} {X' Y' t : ℝ}
    (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s ↦ point2 (X s) (Y s)) (point2 X' Y') t := by
  have heq : (fun s ↦ point2 (X s) (Y s)) =
      fun s ↦ X s • EuclideanSpace.single 0 (1 : ℝ) + Y s • EuclideanSpace.single 1 (1 : ℝ) := by
    funext s
    exact point2_eq_add_single (X s) (Y s)
  rw [heq, point2_eq_add_single]
  exact (hX.smul_const (EuclideanSpace.single 0 (1 : ℝ))).add
    (hY.smul_const (EuclideanSpace.single 1 (1 : ℝ)))

/-- Horizontal partial derivative $\partial_x u(r)$ on $\mathbb{R}^2$. -/
def partialX (u : Plane → ℝ) (r : Plane) : ℝ := fderiv ℝ u r (EuclideanSpace.single 0 1)

theorem partialX_def (u : Plane → ℝ) (r : Plane) :
    partialX u r = fderiv ℝ u r (EuclideanSpace.single 0 1) := by rfl

/-- Vertical partial derivative $\partial_y u(r)$ on $\mathbb{R}^2$. -/
def partialY (u : Plane → ℝ) (r : Plane) : ℝ := fderiv ℝ u r (EuclideanSpace.single 1 1)

theorem partialY_def (u : Plane → ℝ) (r : Plane) :
    partialY u r = fderiv ℝ u r (EuclideanSpace.single 1 1) := by rfl

/-- Second horizontal partial derivative $\partial_x^2 u(r)$. -/
def partialXX (u : Plane → ℝ) (r : Plane) : ℝ := partialX (partialX u) r

theorem partialXX_def (u : Plane → ℝ) (r : Plane) :
    partialXX u r = partialX (partialX u) r := by rfl

/-- Mixed partial derivative $\partial_x \partial_y u(r)$. -/
def partialXY (u : Plane → ℝ) (r : Plane) : ℝ := partialX (partialY u) r

theorem partialXY_def (u : Plane → ℝ) (r : Plane) :
    partialXY u r = partialX (partialY u) r := by rfl

/-- Mixed partial derivative $\partial_y \partial_x u(r)$. -/
def partialYX (u : Plane → ℝ) (r : Plane) : ℝ := partialY (partialX u) r

theorem partialYX_def (u : Plane → ℝ) (r : Plane) :
    partialYX u r = partialY (partialX u) r := by rfl

/-- Second vertical partial derivative $\partial_y^2 u(r)$. -/
def partialYY (u : Plane → ℝ) (r : Plane) : ℝ := partialY (partialY u) r

theorem partialYY_def (u : Plane → ℝ) (r : Plane) :
    partialYY u r = partialY (partialY u) r := by rfl

@[simp]
theorem gradient_zero_apply (u : Plane → ℝ) (r : Plane) :
    gradient u r 0 = partialX u r := by
  have h : ⟪gradient u r, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ =
      fderiv ℝ u r (EuclideanSpace.single 0 1) :=
    inner_gradient_left
  rw [EuclideanSpace.inner_single_right] at h
  simpa [partialX_def] using h

@[simp]
theorem gradient_one_apply (u : Plane → ℝ) (r : Plane) :
    gradient u r 1 = partialY u r := by
  have h : ⟪gradient u r, EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫_ℝ =
      fderiv ℝ u r (EuclideanSpace.single 1 1) :=
    inner_gradient_left
  rw [EuclideanSpace.inner_single_right] at h
  simpa [partialY_def] using h

theorem gradient_eq_point2 (u : Plane → ℝ) (r : Plane) :
    gradient u r = point2 (partialX u r) (partialY u r) := by
  rw [← gradient_zero_apply, ← gradient_one_apply, point2_eta]

theorem norm_sq_gradient (u : Plane → ℝ) (r : Plane) :
    ‖gradient u r‖ ^ 2 = partialX u r ^ 2 + partialY u r ^ 2 := by
  rw [gradient_eq_point2, norm_sq_point2]

theorem fderiv_apply_point2 (u : Plane → ℝ) (r : Plane) (dx dy : ℝ) :
    fderiv ℝ u r (point2 dx dy) = partialX u r * dx + partialY u r * dy := by
  rw [point2_eq_add_single, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialX_def, ← partialY_def]
  ring

/-- Chain rule for differentiating $t \mapsto u([X(t), Y(t)])$. -/
theorem hasDerivAt_comp_point2 {u : Plane → ℝ} {X Y : ℝ → ℝ} {X' Y' t : ℝ}
    (hu : DifferentiableAt ℝ u (point2 (X t) (Y t)))
    (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s ↦ u (point2 (X s) (Y s)))
      (partialX u (point2 (X t) (Y t)) * X' + partialY u (point2 (X t) (Y t)) * Y') t := by
  have hcomp := hu.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_point2 hX hY)
  rw [fderiv_apply_point2] at hcomp
  exact hcomp

theorem hasDerivAt_slice_x {u : Plane → ℝ} {x y : ℝ}
    (hu : DifferentiableAt ℝ u (point2 x y)) :
    HasDerivAt (fun s ↦ u (point2 s y)) (partialX u (point2 x y)) x := by
  simpa using hasDerivAt_comp_point2 hu (hasDerivAt_id' x) (hasDerivAt_const x y)

theorem hasDerivAt_slice_y {u : Plane → ℝ} {x y : ℝ}
    (hu : DifferentiableAt ℝ u (point2 x y)) :
    HasDerivAt (fun s ↦ u (point2 x s)) (partialY u (point2 x y)) y := by
  simpa using hasDerivAt_comp_point2 hu (hasDerivAt_const y x) (hasDerivAt_id' y)

theorem deriv_slice_x {u : Plane → ℝ} {x y : ℝ}
    (hu : DifferentiableAt ℝ u (point2 x y)) :
    deriv (fun s ↦ u (point2 s y)) x = partialX u (point2 x y) :=
  (hasDerivAt_slice_x hu).deriv

theorem deriv_slice_y {u : Plane → ℝ} {x y : ℝ}
    (hu : DifferentiableAt ℝ u (point2 x y)) :
    deriv (fun s ↦ u (point2 x s)) y = partialY u (point2 x y) :=
  (hasDerivAt_slice_y hu).deriv

@[simp]
theorem partialX_const (c : ℝ) (r : Plane) : partialX (fun _ ↦ c) r = 0 := by
  simp [partialX_def]

@[simp]
theorem partialY_const (c : ℝ) (r : Plane) : partialY (fun _ ↦ c) r = 0 := by
  simp [partialY_def]

theorem partialX_add {u v : Plane → ℝ} {r : Plane}
    (hu : DifferentiableAt ℝ u r) (hv : DifferentiableAt ℝ v r) :
    partialX (fun p ↦ u p + v p) r = partialX u r + partialX v r := by
  change fderiv ℝ (u + v) r (EuclideanSpace.single 0 1) = _
  rw [fderiv_add hu hv]
  rfl

theorem partialY_add {u v : Plane → ℝ} {r : Plane}
    (hu : DifferentiableAt ℝ u r) (hv : DifferentiableAt ℝ v r) :
    partialY (fun p ↦ u p + v p) r = partialY u r + partialY v r := by
  change fderiv ℝ (u + v) r (EuclideanSpace.single 1 1) = _
  rw [fderiv_add hu hv]
  rfl

theorem partialX_sub {u v : Plane → ℝ} {r : Plane}
    (hu : DifferentiableAt ℝ u r) (hv : DifferentiableAt ℝ v r) :
    partialX (fun p ↦ u p - v p) r = partialX u r - partialX v r := by
  change fderiv ℝ (u - v) r (EuclideanSpace.single 0 1) = _
  rw [fderiv_sub hu hv]
  rfl

theorem partialY_sub {u v : Plane → ℝ} {r : Plane}
    (hu : DifferentiableAt ℝ u r) (hv : DifferentiableAt ℝ v r) :
    partialY (fun p ↦ u p - v p) r = partialY u r - partialY v r := by
  change fderiv ℝ (u - v) r (EuclideanSpace.single 1 1) = _
  rw [fderiv_sub hu hv]
  rfl

theorem partialX_const_mul (c : ℝ) {u : Plane → ℝ} {r : Plane}
    (hu : DifferentiableAt ℝ u r) :
    partialX (fun p ↦ c * u p) r = c * partialX u r := by
  simp [partialX_def, fderiv_const_mul hu]

theorem partialY_const_mul (c : ℝ) {u : Plane → ℝ} {r : Plane}
    (hu : DifferentiableAt ℝ u r) :
    partialY (fun p ↦ c * u p) r = c * partialY u r := by
  simp [partialY_def, fderiv_const_mul hu]

theorem partialX_mul {u v : Plane → ℝ} {r : Plane}
    (hu : DifferentiableAt ℝ u r) (hv : DifferentiableAt ℝ v r) :
    partialX (fun p ↦ u p * v p) r = partialX u r * v r + u r * partialX v r := by
  have hmul : fderiv ℝ (fun p ↦ u p * v p) r = u r • fderiv ℝ v r + v r • fderiv ℝ u r :=
    (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv
  simp only [partialX_def, hmul, add_apply, smul_apply, smul_eq_mul]
  ring

theorem partialY_mul {u v : Plane → ℝ} {r : Plane}
    (hu : DifferentiableAt ℝ u r) (hv : DifferentiableAt ℝ v r) :
    partialY (fun p ↦ u p * v p) r = partialY u r * v r + u r * partialY v r := by
  have hmul : fderiv ℝ (fun p ↦ u p * v p) r = u r • fderiv ℝ v r + v r • fderiv ℝ u r :=
    (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv
  simp only [partialY_def, hmul, add_apply, smul_apply, smul_eq_mul]
  ring

theorem contDiffAt_partialX {u : Plane → ℝ} {r : Plane} {k : ℕ}
    (hu : ContDiffAt ℝ (k + 1) u r) : ContDiffAt ℝ k (partialX u) r := by
  have hdf : ContDiffAt ℝ k (fderiv ℝ u) r := hu.fderiv_right le_rfl
  let L : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  exact L.contDiff.contDiffAt.comp r hdf

theorem contDiffAt_partialY {u : Plane → ℝ} {r : Plane} {k : ℕ}
    (hu : ContDiffAt ℝ (k + 1) u r) : ContDiffAt ℝ k (partialY u) r := by
  have hdf : ContDiffAt ℝ k (fderiv ℝ u) r := hu.fderiv_right le_rfl
  let L : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  exact L.contDiff.contDiffAt.comp r hdf

theorem contDiff_partialX {u : Plane → ℝ} {n : ℕ}
    (hu : ContDiff ℝ (n + 1) u) : ContDiff ℝ n (partialX u) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_partialX hu.contDiffAt

theorem contDiff_partialY {u : Plane → ℝ} {n : ℕ}
    (hu : ContDiff ℝ (n + 1) u) : ContDiff ℝ n (partialY u) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_partialY hu.contDiffAt

theorem contDiffAt_gradient_of_contDiffAt {u : Plane → ℝ} {p : Plane}
    (hu : ContDiffAt ℝ 2 u p) : ContDiffAt ℝ 1 (gradient u) p := by
  rw [funext (gradient_eq_point2 u)]
  exact (contDiff_point2 contDiff_fst contDiff_snd).contDiffAt.comp p
    ((contDiffAt_partialX (k := 1) hu).prodMk (contDiffAt_partialY (k := 1) hu))

theorem partialXY_const_mul (c : ℝ) {u : Plane → ℝ} {r : Plane} (hu : ContDiffAt ℝ 2 u r) :
    partialXY (fun p ↦ c * u p) r = c * partialXY u r := by
  have hev : (fun p ↦ partialY (fun q ↦ c * u q) p) =ᶠ[𝓝 r] fun p ↦ c * partialY u p := by
    filter_upwards [hu.eventually (by norm_num)] with p hp
    exact partialY_const_mul c (hp.differentiableAt (by norm_num))
  rw [partialXY_def, partialX_def, hev.fderiv_eq, ← partialX_def,
    partialX_const_mul c ((contDiffAt_partialY (k := 1) hu).differentiableAt one_ne_zero),
    ← partialXY_def]

theorem partialYY_const_mul (c : ℝ) {u : Plane → ℝ} {r : Plane} (hu : ContDiffAt ℝ 2 u r) :
    partialYY (fun p ↦ c * u p) r = c * partialYY u r := by
  have hev : (fun p ↦ partialY (fun q ↦ c * u q) p) =ᶠ[𝓝 r] fun p ↦ c * partialY u p := by
    filter_upwards [hu.eventually (by norm_num)] with p hp
    exact partialY_const_mul c (hp.differentiableAt (by norm_num))
  rw [partialYY_def, partialY_def, hev.fderiv_eq, ← partialY_def,
    partialY_const_mul c ((contDiffAt_partialY (k := 1) hu).differentiableAt one_ne_zero),
    ← partialYY_def]

theorem partialX_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Plane → ℝ)
    {r : Plane} (hf : ∀ n ∈ S, DifferentiableAt ℝ (f n) r) :
    partialX (fun p ↦ ∑ n ∈ S, f n p) r = ∑ n ∈ S, partialX (f n) r := by
  simp_rw [partialX_def]
  rw [show (fun p ↦ ∑ n ∈ S, f n p) = ∑ n ∈ S, f n from by ext p; simp,
    fderiv_sum hf, sum_apply]

theorem partialY_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Plane → ℝ)
    {r : Plane} (hf : ∀ n ∈ S, DifferentiableAt ℝ (f n) r) :
    partialY (fun p ↦ ∑ n ∈ S, f n p) r = ∑ n ∈ S, partialY (f n) r := by
  simp_rw [partialY_def]
  rw [show (fun p ↦ ∑ n ∈ S, f n p) = ∑ n ∈ S, f n from by ext p; simp,
    fderiv_sum hf, sum_apply]

private lemma partialY_finset_sum_ev {ι : Type*} (S : Finset ι) (f : ι → Plane → ℝ) {r : Plane}
    (hf : ∀ n ∈ S, ContDiffAt ℝ 2 (f n) r) :
    (fun p ↦ partialY (fun q ↦ ∑ n ∈ S, f n q) p) =ᶠ[𝓝 r] fun p ↦ ∑ n ∈ S, partialY (f n) p := by
  filter_upwards [S.eventually_all.mpr fun n hn ↦ (hf n hn).eventually (by norm_num)] with p hp
  exact partialY_finset_sum S f fun n hn ↦ (hp n hn).differentiableAt (by norm_num)

theorem partialXY_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Plane → ℝ)
    {r : Plane} (hf : ∀ n ∈ S, ContDiffAt ℝ 2 (f n) r) :
    partialXY (fun p ↦ ∑ n ∈ S, f n p) r = ∑ n ∈ S, partialXY (f n) r := by
  simp_rw [partialXY_def]; rw [partialX_def, (partialY_finset_sum_ev S f hf).fderiv_eq,
    ← partialX_def, partialX_finset_sum S _ fun n hn ↦
      (contDiffAt_partialY (k := 1) (hf n hn)).differentiableAt one_ne_zero]

theorem partialYY_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Plane → ℝ)
    {r : Plane} (hf : ∀ n ∈ S, ContDiffAt ℝ 2 (f n) r) :
    partialYY (fun p ↦ ∑ n ∈ S, f n p) r = ∑ n ∈ S, partialYY (f n) r := by
  simp_rw [partialYY_def]; rw [partialY_def, (partialY_finset_sum_ev S f hf).fderiv_eq,
    ← partialY_def, partialY_finset_sum S _ fun n hn ↦
      (contDiffAt_partialY (k := 1) (hf n hn)).differentiableAt one_ne_zero]

/-- Symmetry of mixed second partial derivatives $\partial_x \partial_y u = \partial_y \partial_x u$
at any $C^2$ point. -/
theorem partialXY_eq_partialYX {u : Plane → ℝ} {r : Plane} (hu : ContDiffAt ℝ 2 u r) :
    partialXY u r = partialYX u r := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) r :=
    (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  let e₀ : Plane := EuclideanSpace.single 0 1
  let e₁ : Plane := EuclideanSpace.single 1 1
  let L₀ : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e₀
  let L₁ : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e₁
  have h0 : partialYX u r = (fderiv ℝ (fderiv ℝ u) r e₁) e₀ := by
    change fderiv ℝ (L₀ ∘ fderiv ℝ u) r e₁ = _
    rw [(L₀.hasFDerivAt.comp r hdf.hasFDerivAt).fderiv]
    rfl
  have h1 : partialXY u r = (fderiv ℝ (fderiv ℝ u) r e₀) e₁ := by
    change fderiv ℝ (L₁ ∘ fderiv ℝ u) r e₀ = _
    rw [(L₁.hasFDerivAt.comp r hdf.hasFDerivAt).fderiv]
    rfl
  rw [h1, h0]
  exact hu.isSymmSndFDerivAt (by simp) e₀ e₁

/-- Coordinate expression $\Delta u(r) = \partial_x^2 u(r) + \partial_y^2 u(r)$ for Mathlib's
Laplacian on $\mathbb{R}^2$. -/
theorem laplacian_eq_partialXX_add_partialYY {u : Plane → ℝ} {r : Plane}
    (hu : ContDiffAt ℝ 2 u r) :
    Δ u r = partialXX u r + partialYY u r := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) r :=
    (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdf,
    Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply]
  rfl

/-- If $u \in C^2(\mathbb{R}^2)$ satisfies $\partial_x^2 u + \partial_y^2 u = 0$ everywhere, then
$u$ is harmonic on $\mathbb{R}^2$ in Mathlib's `HarmonicOnNhd` sense. -/
theorem harmonicOnNhd_univ_of_partialXX_add_partialYY_eq_zero {u : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (hΔ : ∀ r : Plane, partialXX u r + partialYY u r = 0) :
    HarmonicOnNhd u univ := by
  intro r _
  refine ⟨hu.contDiffAt, Filter.Eventually.of_forall fun p ↦ ?_⟩
  rw [Pi.zero_apply, laplacian_eq_partialXX_add_partialYY hu.contDiffAt, hΔ p]

/-- At a harmonic point, $\partial_x^2 u(r) + \partial_y^2 u(r) = 0$. -/
theorem partialXX_add_partialYY_eq_zero_of_harmonicAt {u : Plane → ℝ} {r : Plane}
    (hu : HarmonicAt u r) : partialXX u r + partialYY u r = 0 := by
  rw [← laplacian_eq_partialXX_add_partialYY hu.1]
  exact hu.2.self_of_nhds

/-! ### $45^\circ$ inclined-wall channel geometry and Neumann potential condition -/

/-- The closed $45^\circ$ wedge channel $\mathcal{W} = \{[x, y] \in \mathbb{R}^2 : |x| \le y\}$. -/
def wedgeDomain : Set Plane := {r | |r 0| ≤ r 1}

@[simp, grind =]
theorem mem_wedgeDomain_iff (r : Plane) : r ∈ wedgeDomain ↔ |r 0| ≤ r 1 := by rfl

/-- The open interior $\{[x, y] \in \mathbb{R}^2 : |x| < y\}$ of the $45^\circ$ wedge. -/
def wedgeInterior : Set Plane := {r | |r 0| < r 1}

@[simp, grind =]
theorem mem_wedgeInterior_iff (r : Plane) : r ∈ wedgeInterior ↔ |r 0| < r 1 := by rfl

/-- The rigid inclined walls $\partial\mathcal{W} = \{[x, y] \in \mathbb{R}^2 : y = |x|\}$. -/
def wedgeBoundary : Set Plane := {r | r 1 = |r 0|}

@[simp, grind =]
theorem mem_wedgeBoundary_iff (r : Plane) : r ∈ wedgeBoundary ↔ r 1 = |r 0| := by rfl

theorem wedgeBoundary_subset_wedgeDomain : wedgeBoundary ⊆ wedgeDomain := by
  intro r hr; rw [mem_wedgeDomain_iff]; rw [mem_wedgeBoundary_iff] at hr; exact hr.symm.le

theorem wedgeInterior_subset_wedgeDomain : wedgeInterior ⊆ wedgeDomain := by
  intro r hr; rw [mem_wedgeDomain_iff]; rw [mem_wedgeInterior_iff] at hr; exact le_of_lt hr

theorem disjoint_wedgeInterior_wedgeBoundary : Disjoint wedgeInterior wedgeBoundary := by
  rw [Set.disjoint_left]
  intro r hin hbd
  rw [mem_wedgeInterior_iff] at hin; rw [mem_wedgeBoundary_iff] at hbd
  exact ne_of_gt hin hbd

/-- The open right rigid wall $\{[x, y] \in \mathbb{R}^2 : y > 0 \land x = y\}$. -/
def rightWall : Set Plane := {r | 0 < r 1 ∧ r 0 = r 1}

@[simp, grind =]
theorem mem_rightWall_iff (r : Plane) : r ∈ rightWall ↔ 0 < r 1 ∧ r 0 = r 1 := by rfl

/-- The open left rigid wall $\{[x, y] \in \mathbb{R}^2 : y > 0 \land x = -y\}$. -/
def leftWall : Set Plane := {r | 0 < r 1 ∧ r 0 = -r 1}

@[simp, grind =]
theorem mem_leftWall_iff (r : Plane) : r ∈ leftWall ↔ 0 < r 1 ∧ r 0 = -r 1 := by rfl

theorem wedgeBoundary_eq_zero_union_walls :
    wedgeBoundary = {(0 : Plane)} ∪ rightWall ∪ leftWall := by
  ext r
  simp only [mem_wedgeBoundary_iff, Set.mem_union, Set.mem_singleton_iff,
    mem_rightWall_iff, mem_leftWall_iff]
  constructor
  · intro hr
    rcases lt_trichotomy (r 0) 0 with hx | hx | hx
    · right
      refine ⟨by rw [hr, abs_of_neg hx]; linarith, by rw [hr, abs_of_neg hx]; ring⟩
    · left; left; rw [← point2_eta r, hr, hx, abs_zero, point2_zero_zero]
    · left; right
      refine ⟨by rw [hr, abs_of_pos hx]; exact hx, by rw [hr, abs_of_pos hx]⟩
  · rintro ((rfl | ⟨hy, hx⟩) | ⟨hy, hx⟩)
    · simp
    · rw [hx, abs_of_pos hy]
    · rw [hx, abs_neg, abs_of_pos hy]

/-- The flat free surface at rest $\{[s, B] : s \in [-B, B]\}$ for rest height $B > 0$. -/
def restSurface (B : ℝ) : Set Plane := {r | |r 0| ≤ B ∧ r 1 = B}

@[simp, grind =]
theorem mem_restSurface_iff (B : ℝ) (r : Plane) :
    r ∈ restSurface B ↔ |r 0| ≤ B ∧ r 1 = B := by rfl

/-- The fluid domain at rest $T_B = \{[x, y] \in \mathbb{R}^2 : |x| \le y \le B\}$. -/
def restTriangle (B : ℝ) : Set Plane := {r | |r 0| ≤ r 1 ∧ r 1 ≤ B}

@[simp, grind =]
theorem mem_restTriangle_iff (B : ℝ) (r : Plane) :
    r ∈ restTriangle B ↔ |r 0| ≤ r 1 ∧ r 1 ≤ B := by rfl

theorem restTriangle_subset_wedgeDomain (B : ℝ) : restTriangle B ⊆ wedgeDomain :=
  fun _ hr ↦ hr.1

theorem restSurface_subset_restTriangle (B : ℝ) : restSurface B ⊆ restTriangle B := by
  intro r ⟨hs, hy⟩
  exact ⟨hy ▸ hs, hy.le⟩

/-- Unit outward normal $\frac{1}{\sqrt{2}}[1, -1]$ on the right rigid wall $y = x > 0$. -/
def rightWallNormal : Plane :=
  point2 (1 / Real.sqrt 2) (-1 / Real.sqrt 2)

/-- Unit outward normal $\frac{1}{\sqrt{2}}[-1, -1]$ on the left rigid wall $y = -x > 0$. -/
def leftWallNormal : Plane :=
  point2 (-1 / Real.sqrt 2) (-1 / Real.sqrt 2)

@[simp]
theorem norm_rightWallNormal : ‖rightWallNormal‖ = 1 := by
  have hsq : ‖rightWallNormal‖ ^ 2 = 1 := by
    rw [rightWallNormal, norm_sq_point2]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
    linarith
  nlinarith [norm_nonneg rightWallNormal]

@[simp]
theorem norm_leftWallNormal : ‖leftWallNormal‖ = 1 := by
  have hsq : ‖leftWallNormal‖ ^ 2 = 1 := by
    rw [leftWallNormal, norm_sq_point2]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
    linarith
  nlinarith [norm_nonneg leftWallNormal]

/-- Homogeneous Neumann boundary condition $\hat n \cdot \nabla V = 0$ on the two inclined rigid
walls of $\partial\mathcal{W}$. -/
def SatisfiesWallNeumann (V : Plane → ℝ) : Prop :=
  (∀ r ∈ rightWall, ⟪rightWallNormal, gradient V r⟫_ℝ = 0) ∧
    (∀ r ∈ leftWall, ⟪leftWallNormal, gradient V r⟫_ℝ = 0)

theorem satisfiesWallNeumann_iff (V : Plane → ℝ) :
    SatisfiesWallNeumann V ↔
      (∀ y > 0, partialX V (point2 y y) = partialY V (point2 y y)) ∧
        (∀ y > 0, partialX V (point2 (-y) y) = -partialY V (point2 (-y) y)) := by
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  constructor
  · rintro ⟨hR, hL⟩
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have h := hR (point2 y y) ⟨hy, rfl⟩
      rw [rightWallNormal, gradient_eq_point2, inner_point2] at h
      have hmul : (1 / Real.sqrt 2 * partialX V (point2 y y) +
          -1 / Real.sqrt 2 * partialY V (point2 y y)) * Real.sqrt 2 = 0 := by
        rw [h, zero_mul]
      have hsimp : (1 / Real.sqrt 2 * partialX V (point2 y y) +
          -1 / Real.sqrt 2 * partialY V (point2 y y)) * Real.sqrt 2 =
          partialX V (point2 y y) - partialY V (point2 y y) := by
        field_simp
        ring
      linarith
    · have h := hL (point2 (-y) y) ⟨hy, by simp⟩
      rw [leftWallNormal, gradient_eq_point2, inner_point2] at h
      have hmul : (-1 / Real.sqrt 2 * partialX V (point2 (-y) y) +
          -1 / Real.sqrt 2 * partialY V (point2 (-y) y)) * Real.sqrt 2 = 0 := by
        rw [h, zero_mul]
      have hsimp : (-1 / Real.sqrt 2 * partialX V (point2 (-y) y) +
          -1 / Real.sqrt 2 * partialY V (point2 (-y) y)) * Real.sqrt 2 =
          -partialX V (point2 (-y) y) - partialY V (point2 (-y) y) := by
        field_simp
        ring
      linarith
  · rintro ⟨hR, hL⟩
    refine ⟨fun r ⟨hy, hx⟩ ↦ ?_, fun r ⟨hy, hx⟩ ↦ ?_⟩
    · have hr : r = point2 (r 1) (r 1) := by
        conv_lhs => rw [← point2_eta r]
        rw [hx]
      rw [hr, rightWallNormal, gradient_eq_point2, inner_point2, hR (r 1) hy]
      ring
    · have hr : r = point2 (-(r 1)) (r 1) := by
        conv_lhs => rw [← point2_eta r]
        rw [hx]
      rw [hr, leftWallNormal, gradient_eq_point2, inner_point2, hL (r 1) hy]
      ring

theorem SatisfiesWallNeumann.partialX_eq_partialY {V : Plane → ℝ}
    (hV : SatisfiesWallNeumann V) {y : ℝ} (hy : 0 < y) :
    partialX V (point2 y y) = partialY V (point2 y y) :=
  (satisfiesWallNeumann_iff V).mp hV |>.1 y hy

theorem SatisfiesWallNeumann.partialX_neg_eq_neg_partialY {V : Plane → ℝ}
    (hV : SatisfiesWallNeumann V) {y : ℝ} (hy : 0 < y) :
    partialX V (point2 (-y) y) = -partialY V (point2 (-y) y) :=
  (satisfiesWallNeumann_iff V).mp hV |>.2 y hy

/-- An admissible potential in the $45^\circ$ channel: harmonic on (a neighborhood of)
$\mathcal{W}$ and satisfying the homogeneous Neumann boundary condition at $\partial\mathcal{W}$. -/
def IsWedgePotential (V : Plane → ℝ) : Prop :=
  HarmonicOnNhd V wedgeDomain ∧ SatisfiesWallNeumann V

theorem isWedgePotential_def (V : Plane → ℝ) :
    IsWedgePotential V ↔ HarmonicOnNhd V wedgeDomain ∧ SatisfiesWallNeumann V := by
  rfl

theorem isWedgePotential_const (c : ℝ) : IsWedgePotential (fun _ ↦ c) := by
  refine ⟨harmonicOnNhd_const (s := wedgeDomain) c, ?_⟩
  rw [satisfiesWallNeumann_iff]
  simp

theorem IsWedgePotential.harmonicOnNhd {V : Plane → ℝ} (hV : IsWedgePotential V) :
    HarmonicOnNhd V wedgeDomain :=
  hV.1

theorem IsWedgePotential.harmonicAt {V : Plane → ℝ} (hV : IsWedgePotential V)
    {r : Plane} (hr : r ∈ wedgeDomain) : HarmonicAt V r :=
  hV.1 r hr

theorem IsWedgePotential.wallNeumann {V : Plane → ℝ} (hV : IsWedgePotential V) :
    SatisfiesWallNeumann V :=
  hV.2

theorem IsWedgePotential.contDiffAt {V : Plane → ℝ} (hV : IsWedgePotential V)
    {r : Plane} (hr : r ∈ wedgeDomain) : ContDiffAt ℝ 2 V r :=
  (hV.1 r hr).1

theorem IsWedgePotential.differentiableAt {V : Plane → ℝ} (hV : IsWedgePotential V)
    {r : Plane} (hr : r ∈ wedgeDomain) : DifferentiableAt ℝ V r :=
  (hV.contDiffAt hr).differentiableAt (by norm_num)

theorem IsWedgePotential.partialXX_add_partialYY_eq_zero {V : Plane → ℝ}
    (hV : IsWedgePotential V) {r : Plane} (hr : r ∈ wedgeDomain) :
    partialXX V r + partialYY V r = 0 :=
  partialXX_add_partialYY_eq_zero_of_harmonicAt (hV.1 r hr)

/-- At the apex $(0, 0)$ of the $45^\circ$ wedge, continuity of $\nabla V$ together with
tangency to both orthogonal walls forces $\nabla V(0, 0) = 0$. -/
theorem IsWedgePotential.gradient_zero {V : Plane → ℝ} (hV : IsWedgePotential V) :
    gradient V 0 = 0 := by
  have h0 : (0 : Plane) ∈ wedgeDomain := by simp
  have hcX : ContinuousAt (partialX V) 0 :=
    (contDiffAt_partialX (k := 1) (hV.contDiffAt h0)).continuousAt
  have hcY : ContinuousAt (partialY V) 0 :=
    (contDiffAt_partialY (k := 1) (hV.contDiffAt h0)).continuousAt
  have hRpath : Tendsto (fun y : ℝ ↦ point2 y y) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun y : ℝ ↦ point2 y y) :=
      continuous_point2 continuous_id continuous_id
    have hca : ContinuousAt (fun y : ℝ ↦ point2 y y) 0 := hcont.continuousAt
    simpa [point2_zero_zero] using hca.tendsto.mono_left nhdsWithin_le_nhds
  have hLpath : Tendsto (fun y : ℝ ↦ point2 (-y) y) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun y : ℝ ↦ point2 (-y) y) :=
      continuous_point2 continuous_id.neg continuous_id
    have hca : ContinuousAt (fun y : ℝ ↦ point2 (-y) y) 0 := hcont.continuousAt
    simpa [point2_zero_zero] using hca.tendsto.mono_left nhdsWithin_le_nhds
  have hReq : (fun y : ℝ ↦ partialX V (point2 y y)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun y : ℝ ↦ partialY V (point2 y y) :=
    eventually_nhdsWithin_of_forall fun y hy ↦ hV.2.partialX_eq_partialY hy
  have hLeq : (fun y : ℝ ↦ partialX V (point2 (-y) y)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun y : ℝ ↦ -partialY V (point2 (-y) y) :=
    eventually_nhdsWithin_of_forall fun y hy ↦ hV.2.partialX_neg_eq_neg_partialY hy
  have hXY : partialX V 0 = partialY V 0 :=
    tendsto_nhds_unique (hcX.tendsto.comp hRpath) ((hcY.tendsto.comp hRpath).congr' hReq.symm)
  have hXnegY : partialX V 0 = -partialY V 0 :=
    tendsto_nhds_unique (hcX.tendsto.comp hLpath)
      ((hcY.tendsto.neg.comp hLpath).congr' hLeq.symm)
  rw [gradient_eq_point2]
  have hx0 : partialX V 0 = 0 := by linarith
  have hy0 : partialY V 0 = 0 := by linarith
  rw [hx0, hy0, point2_zero_zero]

@[simp]
theorem IsWedgePotential.partialX_zero {V : Plane → ℝ} (hV : IsWedgePotential V) :
    partialX V 0 = 0 := by
  simpa using congr_arg (fun r : Plane ↦ r 0) hV.gradient_zero

@[simp]
theorem IsWedgePotential.partialY_zero {V : Plane → ℝ} (hV : IsWedgePotential V) :
    partialY V 0 = 0 := by
  simpa using congr_arg (fun r : Plane ↦ r 1) hV.gradient_zero

/-- The endpoint tangency equations extend down to $y = 0$ for any `IsWedgePotential`. -/
theorem IsWedgePotential.partialX_eq_partialY_nonneg {V : Plane → ℝ}
    (hV : IsWedgePotential V) {y : ℝ} (hy : 0 ≤ y) :
    partialX V (point2 y y) = partialY V (point2 y y) := by
  rcases eq_or_lt_of_le hy with rfl | hpos
  · simp [point2_zero_zero, hV.partialX_zero, hV.partialY_zero]
  · exact hV.2.partialX_eq_partialY hpos

theorem IsWedgePotential.partialX_neg_eq_neg_partialY_nonneg {V : Plane → ℝ}
    (hV : IsWedgePotential V) {y : ℝ} (hy : 0 ≤ y) :
    partialX V (point2 (-y) y) = -partialY V (point2 (-y) y) := by
  rcases eq_or_lt_of_le hy with rfl | hpos
  · simp [point2_zero_zero, hV.partialX_zero, hV.partialY_zero]
  · exact hV.2.partialX_neg_eq_neg_partialY hpos

/-- Scalar multiple of an admissible wedge potential is an admissible wedge potential. -/
theorem isWedgePotential_const_mul {V : Plane → ℝ} (hV : IsWedgePotential V) (c : ℝ) :
    IsWedgePotential (fun r ↦ c * V r) := by
  rw [isWedgePotential_def, satisfiesWallNeumann_iff]
  refine ⟨hV.harmonicOnNhd.const_smul (c := c), fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hd := hV.differentiableAt (by simp [abs_of_pos hy] : point2 y y ∈ wedgeDomain)
    rw [partialX_const_mul c hd, partialY_const_mul c hd, hV.wallNeumann.partialX_eq_partialY hy]
  · have hd := hV.differentiableAt (by simp [abs_of_pos hy] : point2 (-y) y ∈ wedgeDomain)
    rw [partialX_const_mul c hd, partialY_const_mul c hd,
      hV.wallNeumann.partialX_neg_eq_neg_partialY hy, mul_neg]

/-- Sum of two admissible wedge potentials is an admissible wedge potential. -/
theorem isWedgePotential_add {u v : Plane → ℝ} (hu : IsWedgePotential u)
    (hv : IsWedgePotential v) : IsWedgePotential (fun r ↦ u r + v r) := by
  rw [isWedgePotential_def, satisfiesWallNeumann_iff]
  refine ⟨hu.harmonicOnNhd.add hv.harmonicOnNhd, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hdu := hu.differentiableAt (by simp [abs_of_pos hy] : point2 y y ∈ wedgeDomain)
    have hdv := hv.differentiableAt (by simp [abs_of_pos hy] : point2 y y ∈ wedgeDomain)
    rw [partialX_add hdu hdv, partialY_add hdu hdv,
      hu.wallNeumann.partialX_eq_partialY hy, hv.wallNeumann.partialX_eq_partialY hy]
  · have hdu := hu.differentiableAt (by simp [abs_of_pos hy] : point2 (-y) y ∈ wedgeDomain)
    have hdv := hv.differentiableAt (by simp [abs_of_pos hy] : point2 (-y) y ∈ wedgeDomain)
    rw [partialX_add hdu hdv, partialY_add hdu hdv,
      hu.wallNeumann.partialX_neg_eq_neg_partialY hy,
      hv.wallNeumann.partialX_neg_eq_neg_partialY hy]; ring

/-! ### Fluid volume functional, Euler surface map, and water-wave equations of motion -/

/-- Fluid area functional $\frac{1}{2} \int_{-h}^h (Y(s) X'(s) - X(s) Y'(s))\,ds$. -/
def fluidVolume (h : ℝ) (X Y : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (-h)..h, (Y s * deriv X s - X s * deriv Y s)

theorem fluidVolume_def (h : ℝ) (X Y : ℝ → ℝ) :
    fluidVolume h X Y =
      (1 / 2 : ℝ) * ∫ s in (-h)..h, (Y s * deriv X s - X s * deriv Y s) := by rfl

/-- At rest ($[X(s), Y(s)] = [s, B]$ on $[-B, B]$), the fluid volume equals $B^2$. -/
@[simp]
theorem fluidVolume_restSurface (B : ℝ) :
    fluidVolume B id (fun _ ↦ B) = B ^ 2 := by
  simp [fluidVolume_def]; ring

/-- First-order Euler surface approximation
$\mathcal{G}_E^\epsilon(s) =
  [s + \epsilon\,\partial_x V(s, B),\, B + \epsilon\,\partial_y V(s, B)]$. -/
def eulerSurface (ε B : ℝ) (V : Plane → ℝ) (s : ℝ) : Plane :=
  point2 (s + ε * partialX V (point2 s B)) (B + ε * partialY V (point2 s B))

theorem eulerSurface_def (ε B : ℝ) (V : Plane → ℝ) (s : ℝ) :
    eulerSurface ε B V s =
      point2 (s + ε * partialX V (point2 s B)) (B + ε * partialY V (point2 s B)) := by rfl

@[simp, grind =]
theorem eulerSurface_zero_apply (ε B : ℝ) (V : Plane → ℝ) (s : ℝ) :
    eulerSurface ε B V s 0 = s + ε * partialX V (point2 s B) := by rfl

@[simp, grind =]
theorem eulerSurface_one_apply (ε B : ℝ) (V : Plane → ℝ) (s : ℝ) :
    eulerSurface ε B V s 1 = B + ε * partialY V (point2 s B) := by rfl

@[simp]
theorem eulerSurface_at_zero (B : ℝ) (V : Plane → ℝ) (s : ℝ) :
    eulerSurface 0 B V s = point2 s B := by simp [eulerSurface_def]

/-- Kinematic free-surface transport equation
$\partial_t \mathcal{G}(s, t) = \nabla \phi(\mathcal{G}(s, t), t)$ for $s \in [-B, B]$. -/
def SatisfiesKinematicTransport (G : ℝ → ℝ → Plane) (φ : Plane → ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ t : ℝ, ∀ s ∈ Icc (-B) B,
    deriv (fun τ ↦ G s τ) t = gradient (fun r ↦ φ r t) (G s t)

theorem satisfiesKinematicTransport_def (G : ℝ → ℝ → Plane) (φ : Plane → ℝ → ℝ) (B : ℝ) :
    SatisfiesKinematicTransport G φ B ↔
      ∀ t : ℝ, ∀ s ∈ Icc (-B) B,
        deriv (fun τ ↦ G s τ) t = gradient (fun r ↦ φ r t) (G s t) := by rfl

/-- Dynamic Bernoulli equation at the free surface
$\partial_t \phi(z, t) + \frac{1}{2} \|\nabla \phi(z, t)\|^2 + g (y - B) = 0$ at
$z = [x, y] = \mathcal{G}(s, t)$. -/
def SatisfiesBernoulliEq (G : ℝ → ℝ → Plane) (φ : Plane → ℝ → ℝ) (B g : ℝ) : Prop :=
  ∀ t : ℝ, ∀ s ∈ Icc (-B) B,
    (deriv (fun τ ↦ φ (G s t) τ) t) +
      (1 / 2 : ℝ) * ‖gradient (fun r ↦ φ r t) (G s t)‖ ^ 2 +
      g * (G s t 1 - B) = 0

theorem satisfiesBernoulliEq_def (G : ℝ → ℝ → Plane) (φ : Plane → ℝ → ℝ) (B g : ℝ) :
    SatisfiesBernoulliEq G φ B g ↔
      ∀ t : ℝ, ∀ s ∈ Icc (-B) B,
        (deriv (fun τ ↦ φ (G s t) τ) t) +
          (1 / 2 : ℝ) * ‖gradient (fun r ↦ φ r t) (G s t)‖ ^ 2 +
          g * (G s t 1 - B) = 0 := by rfl

/-- Linearized water-wave evolution system
$\partial_{tt} \tilde\phi([s, B], t) + g\,\partial_y \tilde\phi([s, B], t) = 0$ with
$\tilde\phi(\cdot, t)$ harmonic in $\mathcal{W}$ and Neumann on $\partial\mathcal{W}$. -/
def SatisfiesLinearizedEvolution (φ : Plane → ℝ → ℝ) (B g : ℝ) : Prop :=
  (∀ t : ℝ, IsWedgePotential (fun r ↦ φ r t)) ∧
    ∀ t : ℝ, ∀ s ∈ Icc (-B) B,
      deriv (deriv (fun τ ↦ φ (point2 s B) τ)) t +
        g * partialY (fun r ↦ φ r t) (point2 s B) = 0

theorem satisfiesLinearizedEvolution_def (φ : Plane → ℝ → ℝ) (B g : ℝ) :
    SatisfiesLinearizedEvolution φ B g ↔
      (∀ t : ℝ, IsWedgePotential (fun r ↦ φ r t)) ∧
        ∀ t : ℝ, ∀ s ∈ Icc (-B) B,
          deriv (deriv (fun τ ↦ φ (point2 s B) τ)) t +
            g * partialY (fun r ↦ φ r t) (point2 s B) = 0 := by rfl

/-- Normal-mode eigenvalue problem $\omega^2 \psi([s, B]) = g\,\partial_y \psi([s, B])$ for a wedge
potential $\psi$. -/
def IsNormalModeEigenpair (B g : ℝ) (ψ : Plane → ℝ) (ωSq : ℝ) : Prop :=
  IsWedgePotential ψ ∧
    ∀ s ∈ Icc (-B) B, ωSq * ψ (point2 s B) = g * partialY ψ (point2 s B)

theorem isNormalModeEigenpair_def (B g : ℝ) (ψ : Plane → ℝ) (ωSq : ℝ) :
    IsNormalModeEigenpair B g ψ ωSq ↔
      IsWedgePotential ψ ∧
        ∀ s ∈ Icc (-B) B, ωSq * ψ (point2 s B) = g * partialY ψ (point2 s B) := by rfl

end Papers.arxiv_2205_01585
