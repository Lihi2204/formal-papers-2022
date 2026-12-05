/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Filonov, Michael Levitin, Iosif
   Polterovich, David A. Sher, "Pólya’s conjecture for Euclidean balls", arXiv:2203.07696 (v4),
   https://arxiv.org/abs/2203.07696, DOI: https://doi.org/10.1007/s00222-023-01198-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FourierBessel.HilbertBasis
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2203_07696.FreqCounting
public import TauCeti.MeasureTheory.Function.Lp.Product

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Geometry, Polar Calculus, Angular Hilbert Bases, and Congruent Tilings of Circular Sectors

Geometric, measure-theoretic, differential, spectral-basis, and tiling foundations for planar open
unit circular sectors $S_\alpha \subset \mathbb{R}^2$ ($0 < \alpha \le 2\pi$), supporting Section 1
and Section 9 of N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, *Pólya's conjecture for
Euclidean balls* (`arXiv:2203.07696v4`):

1. Complex identification `planeToComplex`, polar angle `sectorAngle`, polar maps `sectorUnpolar`
   and `sectorPolar`, and open unit sectors `sectorOpen α` (round-trip, image, $\alpha = \pi$,
   $\alpha = 2\pi$).
2. Polar measure preservation (`measurePreserving_sectorUnpolar`, `measurePreserving_sectorPolar`),
   exact area `volume.real (sectorOpen α) = α / 2`, and Weyl term evaluation `weylTerm_sectorOpen`.
3. Smooth polar calculus: `rot90`, smoothness/gradient/harmonicity of `sectorAngle`, separable
   gradient, squared-gradient norm, Laplacian, and angular-flux divergence identity.
4. Orthonormal Dirichlet sine (`sectorSinHilbertBasis`) and Neumann cosine (`sectorCosHilbertBasis`)
   Hilbert bases on $L^2((0, \alpha))$ and dependent polar Hilbert bases on $L^2(S_\alpha)$.
5. Planar rotations `rot2D φ`, congruent sector-to-sector and sector-to-disk open tilings, and
   `[Nontrivial]` witnesses.

## Main declarations (`namespace Papers.«arxiv-2203.07696»`)

* `planeToComplex`, `sectorAngle`, `sectorUnpolar`, `sectorPolar`, `sectorOpen` (+ `_def` and
  round-trip/image lemmas).
* `measurePreserving_sectorUnpolar`, `measurePreserving_sectorPolar`, `volume_sectorOpen`,
  `volume_real_sectorOpen`, `weylTerm_sectorOpen`.
* `rot90`, `contDiffAt_sectorAngle`, `hasGradientAt_sectorAngle`, `laplacian_sectorAngle`,
  `hasGradientAt_polarSeparable`, `norm_sq_gradient_polarSeparable`, `laplacian_polarSeparable`,
  `sum_lineDeriv_polarAngularField`.
* `sectorSinMode`, `sectorCosMode`, `sectorSinHilbertBasis`, `sectorCosHilbertBasis`,
  `coeFn_compSectorPolar_prodMul`, `exists_sector_polar_hilbertBasis`.
* `rot2D`, `isCongruentOpenTiling_sectorOpen_mul`, `isCongruentOpenTiling_sectorOpen_unitDiskOpen`,
  `sectorOpen_pi_nonempty`, `not_isCongruentOpenTiling_sectorOpen_pi_three`.

## Source correspondence

Corresponds to `polya_balls_journal_arXiv_v4.tex`:
* Section 1 (`\label{cor:polyasector}`, `\label{thm:polyasector}`, lines 398–412): `sectorOpen`,
  `rot2D`, `volume_sectorOpen`, `weylTerm_sectorOpen`, `sectorOpen_pi_eq`, `sectorOpen_two_pi_eq`,
  `isCongruentOpenTiling_sectorOpen_unitDiskOpen`.
* Section 9 (`\label{sec:sectors}`, lines 1655–1669, 1735–1739): polar calculus, angular and polar
  Hilbert bases, and congruent sector tilings.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_07696

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric PDE Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Real Topology

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Complex Identification, Polar Angle, and Open Unit Circular Sectors -/

section SectorDefinition

/-- Canonical real-linear isometric equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` identifying
a planar vector $x = (x_0, x_1)$ with $x_0 + x_1 i$. -/
def planeToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- Pointwise coordinate unfolding of `planeToComplex`. -/
theorem planeToComplex_def (x : EuclideanSpace ℝ (Fin 2)) : planeToComplex x = ⟨x 0, x 1⟩ := by
  apply Complex.ext <;> simp [planeToComplex, Complex.orthonormalBasisOneI_repr_symm_apply]

@[simp, grind =] theorem planeToComplex_re (x : EuclideanSpace ℝ (Fin 2)) :
    (planeToComplex x).re = x 0 := by rw [planeToComplex_def]
@[simp, grind =] theorem planeToComplex_im (x : EuclideanSpace ℝ (Fin 2)) :
    (planeToComplex x).im = x 1 := by rw [planeToComplex_def]
@[simp, grind =] theorem planeToComplex_symm_zero (z : ℂ) : planeToComplex.symm z 0 = z.re := by
  change (Complex.orthonormalBasisOneI.repr z) 0 = z.re
  simp [Complex.orthonormalBasisOneI_repr_apply]
@[simp, grind =] theorem planeToComplex_symm_one (z : ℂ) : planeToComplex.symm z 1 = z.im := by
  change (Complex.orthonormalBasisOneI.repr z) 1 = z.im
  simp [Complex.orthonormalBasisOneI_repr_apply]

/-- Norm preservation of `planeToComplex`. -/
theorem norm_planeToComplex (x : EuclideanSpace ℝ (Fin 2)) : ‖planeToComplex x‖ = ‖x‖ :=
  planeToComplex.norm_map x

/-- Polar angle $\theta(x) = \arg(-z) + \pi \in (0, 2\pi)$ for $z = x_0 + x_1 i$ off the closed
nonnegative real axis $[0, \infty) \times \{0\}$. -/
def sectorAngle (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Complex.arg (-planeToComplex x) + Real.pi

/-- Definitional unfolding of `sectorAngle`. -/
theorem sectorAngle_def (x : EuclideanSpace ℝ (Fin 2)) :
    sectorAngle x = Complex.arg (-planeToComplex x) + Real.pi := by unfold sectorAngle; rfl

/-- Logarithm imaginary-part formula `sectorAngle x = (Complex.log (-planeToComplex x)).im + π`. -/
theorem sectorAngle_eq_log_im_add_pi (x : EuclideanSpace ℝ (Fin 2)) :
    sectorAngle x = (Complex.log (-planeToComplex x)).im + Real.pi := by
  rw [sectorAngle_def, Complex.log_im]

/-- Whenever `-planeToComplex x ∈ Complex.slitPlane`, `sectorAngle x ∈ (0, 2π)`. -/
theorem sectorAngle_mem_Ioo {x : EuclideanSpace ℝ (Fin 2)}
    (hx : -planeToComplex x ∈ Complex.slitPlane) : sectorAngle x ∈ Set.Ioo 0 (2 * Real.pi) := by
  rw [sectorAngle_def, Set.mem_Ioo]
  have h1 := Complex.neg_pi_lt_arg (-planeToComplex x)
  have h2 := lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hx)
  exact ⟨by linarith, by linarith⟩

/-- Polar-to-Cartesian map sending $(\theta, r) \mapsto (r \cos \theta, r \sin \theta)$ in
$\mathbb{R}^2$. -/
def sectorUnpolar (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeToComplex.symm ⟨p.2 * Real.cos p.1, p.2 * Real.sin p.1⟩

/-- Definitional unfolding of `sectorUnpolar`. -/
theorem sectorUnpolar_def (p : ℝ × ℝ) :
    sectorUnpolar p = planeToComplex.symm ⟨p.2 * Real.cos p.1, p.2 * Real.sin p.1⟩ := by
  unfold sectorUnpolar; rfl

@[simp, grind =] theorem sectorUnpolar_apply_zero (p : ℝ × ℝ) :
    sectorUnpolar p 0 = p.2 * Real.cos p.1 := by rw [sectorUnpolar_def, planeToComplex_symm_zero]
@[simp, grind =] theorem sectorUnpolar_apply_one (p : ℝ × ℝ) :
    sectorUnpolar p 1 = p.2 * Real.sin p.1 := by rw [sectorUnpolar_def, planeToComplex_symm_one]

/-- Complex coordinate evaluation of `sectorUnpolar`. -/
@[simp, grind =] theorem planeToComplex_sectorUnpolar (p : ℝ × ℝ) :
    planeToComplex (sectorUnpolar p) = ⟨p.2 * Real.cos p.1, p.2 * Real.sin p.1⟩ := by
  rw [sectorUnpolar_def, LinearIsometryEquiv.apply_symm_apply]

/-- Complex exponential representation of `planeToComplex (sectorUnpolar p)`. -/
theorem planeToComplex_sectorUnpolar_eq_exp (p : ℝ × ℝ) :
    planeToComplex (sectorUnpolar p) = (p.2 : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I) := by
  rw [planeToComplex_sectorUnpolar, Complex.exp_mul_I]
  apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Norm of `sectorUnpolar (θ, r)` for nonnegative radius $r \ge 0$. -/
theorem norm_sectorUnpolar {θ r : ℝ} (hr : 0 ≤ r) : ‖sectorUnpolar (θ, r)‖ = r := by
  rw [← norm_planeToComplex, planeToComplex_sectorUnpolar_eq_exp, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For $\theta \in (0, 2\pi)$ and $r > 0$, `-planeToComplex (sectorUnpolar (θ, r))` lies in
`Complex.slitPlane`. -/
theorem neg_planeToComplex_sectorUnpolar_mem_slitPlane {θ r : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (hr : 0 < r) :
    -planeToComplex (sectorUnpolar (θ, r)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, planeToComplex_sectorUnpolar]
  dsimp only
  by_cases hsin : Real.sin θ = 0
  · left
    have hsub : θ - Real.pi ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hθ_pi : θ = Real.pi := by
      have hs : Real.sin (θ - Real.pi) = 0 := by rw [Real.sin_sub_pi, hsin, neg_zero]
      linarith [(Real.sin_eq_zero_iff_of_lt_of_lt hsub.1 hsub.2).mp hs]
    rw [hθ_pi, Real.cos_pi]; linarith
  · exact Or.inr (neg_ne_zero.mpr (mul_ne_zero hr.ne' hsin))

/-- Cartesian-to-polar map sending $x \mapsto (\theta(x), \|x\|)$. -/
def sectorPolar (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (sectorAngle x, ‖x‖)

/-- Definitional unfolding of `sectorPolar`. -/
theorem sectorPolar_def (x : EuclideanSpace ℝ (Fin 2)) :
    sectorPolar x = (sectorAngle x, ‖x‖) := by unfold sectorPolar; rfl
@[simp, grind =] theorem sectorPolar_fst (x : EuclideanSpace ℝ (Fin 2)) :
    (sectorPolar x).1 = sectorAngle x := by rw [sectorPolar_def]
@[simp, grind =] theorem sectorPolar_snd (x : EuclideanSpace ℝ (Fin 2)) :
    (sectorPolar x).2 = ‖x‖ := by rw [sectorPolar_def]

/-- Right-inverse round-trip `sectorPolar (sectorUnpolar (θ, r)) = (θ, r)` for
$\theta \in (0, 2\pi)$ and $r > 0$. -/
theorem sectorPolar_sectorUnpolar {θ r : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (hr : 0 < r) :
    sectorPolar (sectorUnpolar (θ, r)) = (θ, r) := by
  refine Prod.ext ?_ (by rw [sectorPolar_snd, norm_sectorUnpolar hr.le])
  rw [sectorPolar_fst, sectorAngle_def]
  have hneg : -planeToComplex (sectorUnpolar (θ, r)) =
      (r : ℂ) * (Complex.cos ((θ - Real.pi : ℝ) : ℂ) +
        Complex.sin ((θ - Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi, Real.sin_sub_pi]
    apply Complex.ext <;>
      simp [planeToComplex_sectorUnpolar, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [hneg, Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
    sub_add_cancel]

/-- Left-inverse round-trip `sectorUnpolar (sectorPolar x) = x` across all
$x \in \mathbb{R}^2$. -/
@[simp, grind =]
theorem sectorUnpolar_sectorPolar (x : EuclideanSpace ℝ (Fin 2)) :
    sectorUnpolar (sectorPolar x) = x := by
  apply planeToComplex.injective
  rw [planeToComplex_sectorUnpolar, sectorPolar_fst, sectorPolar_snd, sectorAngle_def,
    Real.cos_add_pi, Real.sin_add_pi]
  have hnorm : ‖x‖ = ‖-planeToComplex x‖ := by rw [norm_neg, norm_planeToComplex]
  apply Complex.ext <;> dsimp only
  · rw [mul_neg, hnorm, Complex.norm_mul_cos_arg, Complex.neg_re, neg_neg]
  · rw [mul_neg, hnorm, Complex.norm_mul_sin_arg, Complex.neg_im, neg_neg]

private lemma continuousAt_sectorAngle {x : Plane2}
    (hx : -planeToComplex x ∈ Complex.slitPlane) : ContinuousAt sectorAngle x := by
  rw [show sectorAngle = fun y ↦ (Complex.log (-planeToComplex y)).im + Real.pi from
    funext sectorAngle_eq_log_im_add_pi]
  exact (Complex.continuous_im.continuousAt.comp (ContinuousAt.comp (g := Complex.log)
    (f := fun y : Plane2 ↦ -planeToComplex y) (continuousAt_clog hx)
    (continuous_neg.comp planeToComplex.continuous).continuousAt)).add continuousAt_const

/-- The open unit circular sector $S_\alpha = \{x \in \mathbb{R}^2 : \|x\| < 1,\;
-z \in \mathbb{C} \setminus (-\infty, 0],\; \theta(x) < \alpha\}$ of aperture $\alpha$. -/
def sectorOpen (α : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 2) |
      ‖x‖ < 1 ∧ -planeToComplex x ∈ Complex.slitPlane ∧ sectorAngle x < α}, by
    rw [isOpen_iff_mem_nhds]; intro x ⟨hx1, hxs, hxa⟩
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx1,
      (Complex.isOpen_slitPlane.preimage (continuous_neg.comp planeToComplex.continuous)).mem_nhds
        hxs,
      (continuousAt_sectorAngle hxs).tendsto.eventually (isOpen_Iio.mem_nhds hxa)] with
      y hy1 hys hya using ⟨hy1, hys, hya⟩⟩

/-- Definitional unfolding of `sectorOpen`. -/
theorem sectorOpen_def (α : ℝ) :
    (sectorOpen α : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) |
        ‖x‖ < 1 ∧ -planeToComplex x ∈ Complex.slitPlane ∧ sectorAngle x < α} := by
  unfold sectorOpen; rfl

@[simp, grind =]
theorem mem_sectorOpen_iff {α : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sectorOpen α ↔ ‖x‖ < 1 ∧ -planeToComplex x ∈ Complex.slitPlane ∧ sectorAngle x < α := by
  rw [← SetLike.mem_coe, sectorOpen_def]; rfl

/-- Every open unit sector `sectorOpen α` is contained in `unitDiskOpen`. -/
theorem sectorOpen_le_unitDiskOpen (α : ℝ) : sectorOpen α ≤ unitDiskOpen :=
  fun _ hx ↦ mem_unitBallOpen_iff.mpr (mem_sectorOpen_iff.mp hx).1

/-- Boundedness of `sectorOpen α` in $\mathbb{R}^2$. -/
theorem isBounded_sectorOpen (α : ℝ) :
    IsBounded (sectorOpen α : Set (EuclideanSpace ℝ (Fin 2))) :=
  Metric.isBounded_ball.subset (SetLike.coe_subset_coe.mpr (sectorOpen_le_unitDiskOpen α))

/-- `sectorOpen α` is nonempty if and only if $0 < \alpha$. -/
@[simp, grind =]
theorem nonempty_sectorOpen_iff {α : ℝ} :
    (sectorOpen α : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ↔ 0 < α := by
  refine ⟨fun ⟨x, hx⟩ ↦ (sectorAngle_mem_Ioo (mem_sectorOpen_iff.mp hx).2.1).1.trans
      (mem_sectorOpen_iff.mp hx).2.2, fun hα ↦ ?_⟩
  let θ : ℝ := min (α / 2) Real.pi
  have hθ_mem : θ ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨lt_min (half_pos hα) Real.pi_pos, (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])⟩
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨sectorUnpolar (θ, 1 / 2), mem_sectorOpen_iff.mpr
    ⟨by rw [norm_sectorUnpolar hr.le]; norm_num,
      neg_planeToComplex_sectorUnpolar_mem_slitPlane hθ_mem hr, ?_⟩⟩
  rw [show sectorAngle (sectorUnpolar (θ, 1 / 2)) = θ by
    rw [← sectorPolar_fst, sectorPolar_sectorUnpolar hθ_mem hr]]
  exact (min_le_left _ _).trans_lt (by linarith)

/-- For $\alpha \le 0$, `sectorOpen α` is empty (`⊥`). -/
theorem sectorOpen_eq_bot_of_nonpos {α : ℝ} (hα : α ≤ 0) : sectorOpen α = ⊥ := by
  ext x; change x ∈ sectorOpen α ↔ False; rw [mem_sectorOpen_iff, iff_false]
  rintro ⟨_, hxs, hxa⟩; linarith [(sectorAngle_mem_Ioo hxs).1]

/-- Polar image characterization of `sectorOpen α` for every $\alpha \le 2\pi$. -/
theorem sectorOpen_eq_image_sectorUnpolar {α : ℝ} (hα2 : α ≤ 2 * Real.pi) :
    (sectorOpen α : Set (EuclideanSpace ℝ (Fin 2))) =
      sectorUnpolar '' (Set.Ioo 0 α ×ˢ Set.Ioo 0 1) := by
  ext x
  simp only [SetLike.mem_coe, mem_sectorOpen_iff, Set.mem_image, Set.mem_prod, Set.mem_Ioo]
  refine ⟨fun ⟨hx1, hxs, hxa⟩ ↦ ?_, ?_⟩
  · have hne : x ≠ 0 := fun hx0 ↦ by
      rw [hx0, map_zero, neg_zero] at hxs; exact Complex.zero_notMem_slitPlane hxs
    exact ⟨sectorPolar x, ⟨⟨(sectorAngle_mem_Ioo hxs).1, hxa⟩, ⟨norm_pos_iff.mpr hne, hx1⟩⟩,
      sectorUnpolar_sectorPolar x⟩
  · rintro ⟨⟨θ, r⟩, ⟨⟨hθ0, hθα⟩, ⟨hr0, hr1⟩⟩, rfl⟩
    have hθ_mem : θ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hθ0, hθα.trans_le hα2⟩
    refine ⟨by rw [norm_sectorUnpolar hr0.le]; exact hr1,
      neg_planeToComplex_sectorUnpolar_mem_slitPlane hθ_mem hr0, ?_⟩
    rwa [show sectorAngle (sectorUnpolar (θ, r)) = θ by
      rw [← sectorPolar_fst, sectorPolar_sectorUnpolar hθ_mem hr0]]

/-- Half-disk specialization: `sectorOpen π` is the open upper half of `unitDiskOpen`. -/
theorem sectorOpen_pi_eq :
    (sectorOpen Real.pi : Set (EuclideanSpace ℝ (Fin 2))) =
      {x ∈ (unitDiskOpen : Set (EuclideanSpace ℝ (Fin 2))) | 0 < x 1} := by
  ext x; simp only [SetLike.mem_coe, mem_sectorOpen_iff, mem_unitBallOpen_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hx1, _, hxa⟩ ↦ ⟨hx1, ?_⟩, fun ⟨hx1, hy⟩ ↦ ⟨hx1, ?_, ?_⟩⟩
  · rw [sectorAngle_def] at hxa
    have him := Complex.arg_neg_iff.mp (by linarith : Complex.arg (-planeToComplex x) < 0)
    rw [Complex.neg_im, planeToComplex_im] at him; linarith
  · rw [Complex.mem_slitPlane_iff, Complex.neg_im, planeToComplex_im]; exact Or.inr (by linarith)
  · rw [sectorAngle_def]
    have : Complex.arg (-planeToComplex x) < 0 := by
      rw [Complex.arg_neg_iff, Complex.neg_im, planeToComplex_im]; linarith
    linarith

/-- Slit-disk specialization: `sectorOpen (2 * π)` is `unitDiskOpen` minus the closed nonnegative
horizontal ray. -/
theorem sectorOpen_two_pi_eq :
    (sectorOpen (2 * Real.pi) : Set (EuclideanSpace ℝ (Fin 2))) =
      {x ∈ (unitDiskOpen : Set (EuclideanSpace ℝ (Fin 2))) |
        -planeToComplex x ∈ Complex.slitPlane} := by
  ext x
  simp only [SetLike.mem_coe, mem_sectorOpen_iff, mem_unitBallOpen_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hx1, hxs, _⟩ ↦ ⟨hx1, hxs⟩, fun ⟨hx1, hxs⟩ ↦ ⟨hx1, hxs, (sectorAngle_mem_Ioo hxs).2⟩⟩

end SectorDefinition

/-! ### 2. Polar Measure Preservation, Area, and Weyl Term -/

section PolarMeasure

private lemma continuous_sectorUnpolar : Continuous sectorUnpolar := by
  have heq : sectorUnpolar = fun p : ℝ × ℝ ↦
      planeToComplex.symm
        (Complex.equivRealProdCLM.symm (p.2 * Real.cos p.1, p.2 * Real.sin p.1)) := by
    funext p; rw [sectorUnpolar_def]; congr 1
  rw [heq]
  exact planeToComplex.symm.continuous.comp
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_snd.mul (Real.continuous_cos.comp continuous_fst)).prodMk
        (continuous_snd.mul (Real.continuous_sin.comp continuous_fst))))

private lemma measurable_sectorPolar : Measurable sectorPolar :=
  ((Complex.measurable_arg.comp (continuous_neg.comp planeToComplex.continuous).measurable).add
    measurable_const).prodMk continuous_norm.measurable

/-- `sectorUnpolar` is measure-preserving from `(volume.restrict (Ioo 0 α)).prod Real.radialMeasure`
onto `volume.restrict (sectorOpen α)` for every $\alpha \le 2\pi$. -/
theorem measurePreserving_sectorUnpolar {α : ℝ} (hα2 : α ≤ 2 * Real.pi) :
    MeasurePreserving sectorUnpolar
      ((volume.restrict (Set.Ioo 0 α)).prod Real.radialMeasure)
      (volume.restrict (sectorOpen α : Set (EuclideanSpace ℝ (Fin 2)))) := by
  refine ⟨continuous_sectorUnpolar.measurable, Measure.ext fun t ht ↦ ?_⟩
  rw [Measure.map_apply continuous_sectorUnpolar.measurable ht, Measure.restrict_apply ht]
  let e : Plane2 ≃ₗᵢ[ℝ] ℂ := planeToComplex.trans (LinearIsometryEquiv.neg ℝ)
  have hS_meas : MeasurableSet (t ∩ (sectorOpen α : Set Plane2)) :=
    ht.inter (sectorOpen α).isOpen.measurableSet
  have h1 : volume (t ∩ (sectorOpen α : Set Plane2)) =
      ∫⁻ z : ℂ, (t ∩ (sectorOpen α : Set Plane2)).indicator 1 (e.symm z) := by
    rw [← lintegral_indicator_one hS_meas,
      ← e.symm.measurePreserving.lintegral_comp_emb e.symm.toHomeomorph.measurableEmbedding]
  rw [h1, ← Complex.lintegral_comp_polarCoord_symm]
  have he_pol (r φ : ℝ) :
      e.symm (Complex.polarCoord.symm (r, φ)) = sectorUnpolar (φ + Real.pi, r) := by
    apply planeToComplex.injective
    have happly : planeToComplex (e.symm (Complex.polarCoord.symm (r, φ))) =
        -Complex.polarCoord.symm (r, φ) := planeToComplex.apply_symm_apply _
    rw [happly, planeToComplex_sectorUnpolar, Complex.polarCoord_symm_apply]
    apply Complex.ext <;>
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Real.cos_add_pi, Real.sin_add_pi]
  have h2 : ∫⁻ p : ℝ × ℝ in polarCoord.target,
        ENNReal.ofReal p.1 • (t ∩ (sectorOpen α : Set Plane2)).indicator 1
          (e.symm (Complex.polarCoord.symm p)) =
      ∫⁻ p : ℝ × ℝ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) (α - Real.pi),
        ENNReal.ofReal p.1 * t.indicator 1 (sectorUnpolar (p.2 + Real.pi, p.1)) := by
    have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) (α - Real.pi) ⊆ polarCoord.target :=
      fun ⟨_, _⟩ ⟨⟨hr0, _⟩, ⟨hφ1, hφ2⟩⟩ ↦ ⟨hr0, ⟨hφ1, by linarith⟩⟩
    rw [← lintegral_indicator polarCoord.open_target.measurableSet,
      ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine lintegral_congr fun ⟨r, φ⟩ ↦ ?_
    by_cases hp : (r, φ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) (α - Real.pi)
    · have hsec : sectorUnpolar (φ + Real.pi, r) ∈ (sectorOpen α : Set Plane2) :=
        (sectorOpen_eq_image_sectorUnpolar hα2).symm ▸
          ⟨(φ + Real.pi, r), ⟨⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩, hp.1⟩, rfl⟩
      rw [Set.indicator_of_mem (hsub hp), Set.indicator_of_mem hp]
      simp only [smul_eq_mul, he_pol]
      by_cases htm : sectorUnpolar (φ + Real.pi, r) ∈ t <;> simp [htm, hsec]
    · rw [Set.indicator_of_notMem hp]
      by_cases hpt : (r, φ) ∈ polarCoord.target
      · rw [Set.indicator_of_mem hpt]; simp only [smul_eq_mul, he_pol]
        have hr0 : 0 < r := hpt.1
        have hnot : sectorUnpolar (φ + Real.pi, r) ∉ (sectorOpen α : Set Plane2) := fun hmem ↦ by
          have hmem' := mem_sectorOpen_iff.mp hmem
          have hφ_mem : φ + Real.pi ∈ Set.Ioo 0 (2 * Real.pi) :=
            ⟨by linarith [hpt.2.1], by linarith [hpt.2.2]⟩
          have hpol := sectorPolar_sectorUnpolar hφ_mem hr0
          have hr1 : r < 1 := by have := hmem'.1; rwa [norm_sectorUnpolar hr0.le] at this
          have hφa : φ + Real.pi < α := by
            have := hmem'.2.2
            rwa [show sectorAngle (sectorUnpolar (φ + Real.pi, r)) = φ + Real.pi by
              rw [← sectorPolar_fst, hpol]] at this
          exact hp ⟨⟨hr0, hr1⟩, ⟨hpt.2.1, by linarith⟩⟩
        simp [hnot]
      · rw [Set.indicator_of_notMem hpt]
  have hf_meas : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 * t.indicator 1 (sectorUnpolar (p.2 + Real.pi, p.1)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul ((measurable_const.indicator ht).comp
      (continuous_sectorUnpolar.measurable.comp
        ((measurable_snd.add measurable_const).prodMk measurable_fst)))
  rw [h2, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ hf_meas.aemeasurable]
  have hshift : ∫⁻ φ in Set.Ioo (-Real.pi) (α - Real.pi),
        ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal r * t.indicator 1 (sectorUnpolar (φ + Real.pi, r)) =
      ∫⁻ θ in Set.Ioo (0 : ℝ) α,
        ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal r * t.indicator 1 (sectorUnpolar (θ, r)) := by
    symm
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← (measurePreserving_add_right (volume : Measure ℝ) Real.pi).lintegral_comp_emb
        (measurableEmbedding_addRight Real.pi)]
    refine lintegral_congr fun φ ↦ ?_
    have hiff : φ + Real.pi ∈ Set.Ioo 0 α ↔ φ ∈ Set.Ioo (-Real.pi) (α - Real.pi) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    by_cases hφ : φ + Real.pi ∈ Set.Ioo 0 α
    · rw [Set.indicator_of_mem hφ, Set.indicator_of_mem (hiff.mp hφ)]
    · rw [Set.indicator_of_notMem hφ, Set.indicator_of_notMem (mt hiff.mpr hφ)]
  rw [hshift]
  have hrad_eq (θ : ℝ) : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal r * t.indicator 1 (sectorUnpolar (θ, r)) =
      ∫⁻ r, t.indicator 1 (sectorUnpolar (θ, r)) ∂Real.radialMeasure := by
    symm; rw [Real.radialMeasure_def]
    exact lintegral_withDensity_eq_lintegral_mul _ ENNReal.measurable_ofReal
      ((measurable_const.indicator ht).comp
        (continuous_sectorUnpolar.measurable.comp (measurable_const.prodMk measurable_id)))
  simp_rw [hrad_eq]
  have hg_meas : Measurable fun p : ℝ × ℝ ↦ t.indicator (1 : Plane2 → ℝ≥0∞) (sectorUnpolar p) :=
    (measurable_const.indicator ht).comp continuous_sectorUnpolar.measurable
  rw [← lintegral_prod _ hg_meas.aemeasurable,
    ← lintegral_indicator_one (continuous_sectorUnpolar.measurable ht)]
  exact lintegral_congr fun p ↦ by by_cases hp : sectorUnpolar p ∈ t <;> simp [hp]

/-- Almost-everywhere round-trip `sectorUnpolar ∘ sectorPolar =ᵐ id` on `sectorOpen α`. -/
theorem sectorUnpolar_comp_sectorPolar_ae (α : ℝ) :
    sectorUnpolar ∘ sectorPolar =ᵐ[volume.restrict (sectorOpen α : Set (EuclideanSpace ℝ (Fin 2)))]
      id :=
  Eventually.of_forall fun x ↦ sectorUnpolar_sectorPolar x

/-- Almost-everywhere round-trip `sectorPolar ∘ sectorUnpolar =ᵐ id` on
`(volume.restrict (Ioo 0 α)).prod Real.radialMeasure` for every $\alpha \le 2\pi$. -/
theorem sectorPolar_comp_sectorUnpolar_ae {α : ℝ} (hα2 : α ≤ 2 * Real.pi) :
    sectorPolar ∘ sectorUnpolar =ᵐ[(volume.restrict (Set.Ioo 0 α)).prod Real.radialMeasure] id := by
  have hθ : ∀ᵐ θ ∂volume.restrict (Set.Ioo 0 α), θ ∈ Set.Ioo 0 α :=
    ae_restrict_mem measurableSet_Ioo
  have hr : ∀ᵐ r ∂Real.radialMeasure, r ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; change Real.radialMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0
    rw [Real.radialMeasure_def, withDensity_apply _ measurableSet_Ioo.compl,
      Measure.restrict_restrict measurableSet_Ioo.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hθ,
    Measure.quasiMeasurePreserving_snd.ae hr] with ⟨θ, r⟩ hθm hrm
  exact sectorPolar_sectorUnpolar ⟨hθm.1, hθm.2.trans_le hα2⟩ hrm.1

/-- `sectorPolar` is measure-preserving from `volume.restrict (sectorOpen α)` onto
`(volume.restrict (Ioo 0 α)).prod Real.radialMeasure` for every $\alpha \le 2\pi$. -/
theorem measurePreserving_sectorPolar {α : ℝ} (hα2 : α ≤ 2 * Real.pi) :
    MeasurePreserving sectorPolar
      (volume.restrict (sectorOpen α : Set (EuclideanSpace ℝ (Fin 2))))
      ((volume.restrict (Set.Ioo 0 α)).prod Real.radialMeasure) :=
  ⟨measurable_sectorPolar, by
    rw [← (measurePreserving_sectorUnpolar hα2).map_eq,
      Measure.map_map measurable_sectorPolar continuous_sectorUnpolar.measurable,
      Measure.map_congr (sectorPolar_comp_sectorUnpolar_ae hα2), Measure.map_id]⟩

/-- Exact Lebesgue measure of `sectorOpen α` for every $\alpha \le 2\pi$:
`volume (sectorOpen α) = ENNReal.ofReal (α / 2)`. -/
theorem volume_sectorOpen {α : ℝ} (hα2 : α ≤ 2 * Real.pi) :
    volume (sectorOpen α : Set (EuclideanSpace ℝ (Fin 2))) = ENNReal.ofReal (α / 2) := by
  have h1 : volume (sectorOpen α : Set Plane2) =
      (volume.restrict (sectorOpen α : Set Plane2)) Set.univ := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [h1, ← (measurePreserving_sectorUnpolar hα2).measure_preimage
      MeasurableSet.univ.nullMeasurableSet,
    Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo, sub_zero,
    Real.radialMeasure_univ, ← ENNReal.ofReal_mul' (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_one_div]

/-- Exact real area `volume.real (sectorOpen α) = α / 2` for $0 \le \alpha \le 2\pi$. -/
theorem volume_real_sectorOpen {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2 * Real.pi) :
    volume.real (sectorOpen α : Set (EuclideanSpace ℝ (Fin 2))) = α / 2 := by
  rw [Measure.real, volume_sectorOpen hα2, ENNReal.toReal_ofReal (by linarith)]

/-- Weyl leading term evaluation on `sectorOpen α` for $0 \le \alpha \le 2\pi$:
$C_2 |S_\alpha|_2 \lambda^2 = \alpha \lambda^2 / (8\pi)$. -/
theorem weylTerm_sectorOpen {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2 * Real.pi) (lam : ℝ) :
    weylConst 2 * volume.real (sectorOpen α : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ 2 =
      α * lam ^ 2 / (8 * Real.pi) := by
  rw [weylConst_two, volume_real_sectorOpen hα0 hα2]; ring

end PolarMeasure

/-! ### 3. Smooth Polar Calculus on `sectorOpen α` -/

section PolarCalculus

private def mulUnitComplexLIE (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv :=
    { toFun := (u * ·), invFun := (u⁻¹ * ·), map_add' := mul_add u
      map_smul' := fun c z ↦ by simp only [Complex.real_smul, RingHom.id_apply]; ring
      left_inv := fun z ↦ by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hu]; norm_num)),
          one_mul]
      right_inv := fun z ↦ by
        dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hu]; norm_num)),
          one_mul] }
  norm_map' z := by rw [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, norm_mul, hu, one_mul]

/-- Counterclockwise quarter-turn linear isometry on $\mathbb{R}^2$ sending
$(x_0, x_1) \mapsto (-x_1, x_0)$. -/
def rot90 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planeToComplex.trans ((mulUnitComplexLIE Complex.I Complex.norm_I).trans planeToComplex.symm)

/-- Pointwise coordinate unfolding of `rot90`. -/
theorem rot90_def (x : EuclideanSpace ℝ (Fin 2)) : rot90 x = planeToComplex.symm ⟨-x 1, x 0⟩ := by
  apply planeToComplex.injective; rw [LinearIsometryEquiv.apply_symm_apply]
  change planeToComplex (planeToComplex.symm (Complex.I * planeToComplex x)) = ⟨-x 1, x 0⟩
  rw [LinearIsometryEquiv.apply_symm_apply]; apply Complex.ext <;> simp

@[simp, grind =]
theorem rot90_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : rot90 x 0 = -x 1 := by
  rw [rot90_def, planeToComplex_symm_zero]

@[simp, grind =]
theorem rot90_apply_one (x : EuclideanSpace ℝ (Fin 2)) : rot90 x 1 = x 0 := by
  rw [rot90_def, planeToComplex_symm_one]

/-- Norm preservation of `rot90`. -/
theorem norm_rot90 (x : EuclideanSpace ℝ (Fin 2)) : ‖rot90 x‖ = ‖x‖ := rot90.norm_map x

/-- Orthogonality $\langle x, \mathrm{rot90}(x) \rangle = 0$ for all $x \in \mathbb{R}^2$. -/
@[simp, grind =]
theorem inner_self_rot90 (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, rot90 x⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [Pi.star_apply, star_trivial, rot90_apply_zero, rot90_apply_one]; ring

private lemma ne_zero_of_neg_planeToComplex_mem_slitPlane {x : Plane2}
    (hx : -planeToComplex x ∈ Complex.slitPlane) : x ≠ 0 :=
  fun hx0 ↦ by rw [hx0, map_zero, neg_zero] at hx; exact Complex.zero_notMem_slitPlane hx

/-- Smoothness (`ContDiffAt ℝ ∞`) of `sectorAngle` at every point with
`-planeToComplex x ∈ Complex.slitPlane`. -/
theorem contDiffAt_sectorAngle {x : EuclideanSpace ℝ (Fin 2)}
    (hx : -planeToComplex x ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ sectorAngle x := by
  rw [show sectorAngle = fun y ↦ (Complex.log (-planeToComplex y)).im + Real.pi from
    funext sectorAngle_eq_log_im_add_pi]
  exact (Complex.imCLM.contDiff.contDiffAt.comp x
    (((Complex.contDiffAt_log hx (n := ∞)).restrict_scalars ℝ).comp x
      (-planeToComplex.toContinuousLinearMap).contDiff.contDiffAt)).add contDiffAt_const

/-- Gradient formula `∇ sectorAngle x = (‖x‖ ^ 2)⁻¹ • rot90 x` for every point with
`-planeToComplex x ∈ Complex.slitPlane`. -/
theorem hasGradientAt_sectorAngle {x : EuclideanSpace ℝ (Fin 2)}
    (hx : -planeToComplex x ∈ Complex.slitPlane) :
    HasGradientAt sectorAngle ((‖x‖ ^ 2)⁻¹ • rot90 x) x := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show sectorAngle = fun y ↦ Complex.imCLM (Complex.log (-planeToComplex y)) + Real.pi from
      funext fun y ↦ by rw [sectorAngle_eq_log_im_add_pi]; rfl]
  let Lneg : Plane2 →L[ℝ] ℂ := -planeToComplex.toContinuousLinearMap
  have hLneg : (Lneg : Plane2 → ℂ) = fun y ↦ -planeToComplex y := rfl
  have hlog : HasFDerivAt (fun y : Plane2 ↦ Complex.log (-planeToComplex y))
      (((-planeToComplex x)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp Lneg) x := by
    simpa only [Function.comp_def, hLneg] using
      (Complex.hasStrictFDerivAt_log_real hx).hasFDerivAt.comp x Lneg.hasFDerivAt
  refine ((Complex.imCLM.hasFDerivAt.comp x hlog).add_const Real.pi).congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, Complex.imCLM_apply, Lneg,
    neg_apply]
  change ((-planeToComplex x)⁻¹ • -planeToComplex v).im = (‖x‖ ^ 2)⁻¹ * ⟪rot90 x, v⟫_ℝ
  rw [show (-planeToComplex x)⁻¹ • (-planeToComplex v) = (planeToComplex x)⁻¹ * planeToComplex v by
      rw [smul_eq_mul, inv_neg, neg_mul_neg],
    Complex.inv_def, Complex.normSq_eq_norm_sq, norm_planeToComplex, mul_comm (starRingEnd ℂ _),
    mul_assoc, Complex.im_ofReal_mul, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    planeToComplex_re, planeToComplex_im, planeToComplex_re, planeToComplex_im,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [Pi.star_apply, star_trivial, rot90_apply_zero, rot90_apply_one]; ring

/-- Harmonicity `Δ sectorAngle x = 0` at every point with
`-planeToComplex x ∈ Complex.slitPlane`. -/
theorem laplacian_sectorAngle {x : EuclideanSpace ℝ (Fin 2)}
    (hx : -planeToComplex x ∈ Complex.slitPlane) : Δ sectorAngle x = 0 := by
  have hharm : HarmonicAt (fun z : ℂ ↦ (Complex.log z).im) (-planeToComplex x) :=
    ((Complex.contDiffAt_log hx (n := 2)).harmonicAt).comp_CLM Complex.imCLM
  let e : Plane2 ≃ₗᵢ[ℝ] ℂ := planeToComplex.trans (LinearIsometryEquiv.neg ℝ)
  have hcd : ContDiffAt ℝ 2 ((fun z : ℂ ↦ (Complex.log z).im) ∘ e) x :=
    hharm.1.comp x e.toContinuousLinearEquiv.contDiff.contDiffAt
  rw [show sectorAngle = (fun y : Plane2 ↦ ((fun z : ℂ ↦ (Complex.log z).im) ∘ e) y) +
      fun _ : Plane2 ↦ Real.pi from funext sectorAngle_eq_log_im_add_pi,
    hcd.laplacian_add contDiffAt_const,
    TauCeti.laplacian_comp_linearIsometryEquiv_right e (fun z : ℂ ↦ (Complex.log z).im),
    InnerProductSpace.laplacian_const]
  simpa [e] using hharm.2.self_of_nhds

private lemma hasGradientAt_norm_plane2 {x : Plane2} (hx : x ≠ 0) :
    HasGradientAt (fun y : Plane2 ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have heq : (fun y : Plane2 ↦ ‖y‖) = fun y ↦ Real.sqrt (‖y‖ ^ 2) :=
    funext fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm
  rw [heq]
  refine ((Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left, smul_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Real.sqrt_sq (norm_nonneg x)]
  field_simp [(norm_pos_iff.mpr hx).ne']

private lemma hasGradientAt_comp_scalar {f : ℝ → ℝ} {q : Plane2 → ℝ} {x v : Plane2} {f' : ℝ}
    (hf : HasDerivAt f f' (q x)) (hq : HasGradientAt q v x) :
    HasGradientAt (f ∘ q) (f' • v) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hf.comp_hasFDerivAt x hq.hasFDerivAt).congr_fderiv ?_
  ext w; simp only [InnerProductSpace.toDual_apply_apply, smul_apply, real_inner_smul_left,
    smul_eq_mul]

/-- Polar gradient formula for a separable function $x \mapsto f(\|x\|) g(\theta(x))$ off the
closed nonnegative horizontal ray. -/
theorem hasGradientAt_polarSeparable {x : EuclideanSpace ℝ (Fin 2)}
    (hx : -planeToComplex x ∈ Complex.slitPlane) {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' ‖x‖) (hg : HasDerivAt g g' (sectorAngle x)) :
    HasGradientAt (fun y ↦ f ‖y‖ * g (sectorAngle y))
      ((f' * g (sectorAngle x) / ‖x‖) • x + (f ‖x‖ * g' / ‖x‖ ^ 2) • rot90 x) x := by
  have hx0 := ne_zero_of_neg_planeToComplex_mem_slitPlane hx
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasGradientAt_comp_scalar hf (hasGradientAt_norm_plane2 hx0)).hasFDerivAt.mul
    (hasGradientAt_comp_scalar hg (hasGradientAt_sectorAngle hx)).hasFDerivAt).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
    real_inner_smul_left, smul_eq_mul, Function.comp_apply]; ring

/-- Squared-gradient norm formula for a separable polar function $x \mapsto f(\|x\|) g(\theta(x))$
off the closed nonnegative horizontal ray. -/
theorem norm_sq_gradient_polarSeparable {x : EuclideanSpace ℝ (Fin 2)}
    (hx : -planeToComplex x ∈ Complex.slitPlane) {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' ‖x‖) (hg : HasDerivAt g g' (sectorAngle x)) :
    ‖∇ (fun y ↦ f ‖y‖ * g (sectorAngle y)) x‖ ^ 2 =
      (f' * g (sectorAngle x)) ^ 2 + (f ‖x‖ * g' / ‖x‖) ^ 2 := by
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (ne_zero_of_neg_planeToComplex_mem_slitPlane hx)
  rw [(hasGradientAt_polarSeparable hx hf hg).gradient, norm_add_sq_real, real_inner_smul_left,
    real_inner_smul_right, inner_self_rot90, mul_zero, mul_zero, mul_zero, add_zero, norm_smul,
    norm_smul, norm_rot90, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  field_simp [hnorm_ne]

private lemma laplacian_norm_plane2 {x : Plane2} (hx : x ≠ 0) :
    Δ (fun y : Plane2 ↦ ‖y‖) x = 1 / ‖x‖ := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hsq_cd : ContDiffAt ℝ 2 Real.sqrt (‖x‖ ^ 2) := Real.contDiffAt_sqrt hsq_pos.ne'
  rw [show (fun y : Plane2 ↦ ‖y‖) = Real.sqrt ∘ fun y : Plane2 ↦ ‖y‖ ^ 2 from
      funext fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm,
    hsq_cd.laplacian_comp (q := fun y : Plane2 ↦ ‖y‖ ^ 2) (x := x)
      (contDiff_norm_sq ℝ (E := Plane2)).contDiffAt,
    TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
  have hgrad_sq : ‖∇ (fun y : Plane2 ↦ ‖y‖ ^ 2) x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have hg : HasGradientAt (fun y : Plane2 ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x :=
      hasGradientAt_iff_hasFDerivAt.mpr
        ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv (by ext v; simp))
    rw [hg.gradient, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]; ring
  have hsqrt1 : deriv Real.sqrt (‖x‖ ^ 2) = 1 / (2 * ‖x‖) := by
    rw [(Real.hasDerivAt_sqrt hsq_pos.ne').deriv, Real.sqrt_sq hnorm_pos.le]
  have hsqrt2 : deriv (deriv Real.sqrt) (‖x‖ ^ 2) = -1 / (4 * ‖x‖ ^ 3) := by
    have hev : deriv Real.sqrt =ᶠ[𝓝 (‖x‖ ^ 2)] fun t : ℝ ↦ (2 * Real.sqrt t)⁻¹ :=
      (eventually_gt_nhds hsq_pos).mono fun t ht ↦ by
        rw [(Real.hasDerivAt_sqrt ht.ne').deriv, one_div]
    rw [((((Real.hasDerivAt_sqrt hsq_pos.ne').const_mul 2).inv
      (by positivity : 2 * Real.sqrt (‖x‖ ^ 2) ≠ 0)).congr_of_eventuallyEq hev).deriv,
      Real.sqrt_sq hnorm_pos.le]
    field_simp [hnorm_pos.ne']; ring
  rw [hgrad_sq, hsqrt1, hsqrt2]; field_simp [hnorm_pos.ne']; ring

/-- Polar Laplacian formula for a separable function $x \mapsto f(\|x\|) g(\theta(x))$ off the
closed nonnegative horizontal ray. -/
theorem laplacian_polarSeparable {x : EuclideanSpace ℝ (Fin 2)}
    (hx : -planeToComplex x ∈ Complex.slitPlane) {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f ‖x‖) (hg : ContDiffAt ℝ 2 g (sectorAngle x)) :
    Δ (fun y ↦ f ‖y‖ * g (sectorAngle y)) x =
      (deriv (deriv f) ‖x‖ + deriv f ‖x‖ / ‖x‖) * g (sectorAngle x) +
        f ‖x‖ * deriv (deriv g) (sectorAngle x) / ‖x‖ ^ 2 := by
  have hx0 := ne_zero_of_neg_planeToComplex_mem_slitPlane hx
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hnorm_cd : ContDiffAt ℝ 2 (fun y : Plane2 ↦ ‖y‖) x := contDiffAt_norm ℝ hx0
  have hang_cd : ContDiffAt ℝ 2 sectorAngle x := (contDiffAt_sectorAngle hx).of_le (by simp)
  have hΔf : Δ (f ∘ fun y : Plane2 ↦ ‖y‖) x = deriv (deriv f) ‖x‖ + deriv f ‖x‖ / ‖x‖ := by
    rw [hf.laplacian_comp hnorm_cd, (hasGradientAt_norm_plane2 hx0).gradient, norm_smul, norm_inv,
      norm_norm, inv_mul_cancel₀ hnorm_ne, one_pow, mul_one, laplacian_norm_plane2 hx0, mul_one_div]
  have hΔg : Δ (g ∘ sectorAngle) x = deriv (deriv g) (sectorAngle x) / ‖x‖ ^ 2 := by
    rw [hg.laplacian_comp hang_cd, (hasGradientAt_sectorAngle hx).gradient,
      laplacian_sectorAngle hx, mul_zero, add_zero, norm_smul, norm_rot90, norm_inv,
      Real.norm_of_nonneg (sq_nonneg _), mul_pow, inv_pow]
    field_simp [hnorm_ne]
  have hcross : ⟪∇ (f ∘ fun y : Plane2 ↦ ‖y‖) x, ∇ (g ∘ sectorAngle) x⟫_ℝ = 0 := by
    rw [(hasGradientAt_comp_scalar (hf.differentiableAt (by norm_num)).hasDerivAt
          (hasGradientAt_norm_plane2 hx0)).gradient,
      (hasGradientAt_comp_scalar (hg.differentiableAt (by norm_num)).hasDerivAt
          (hasGradientAt_sectorAngle hx)).gradient,
      smul_smul, smul_smul, real_inner_smul_left, real_inner_smul_right, inner_self_rot90,
      mul_zero, mul_zero]
  change Δ (fun y : Plane2 ↦ (f ∘ fun y ↦ ‖y‖) y * (g ∘ sectorAngle) y) x = _
  rw [(hf.comp x hnorm_cd).laplacian_fun_mul (hg.comp x hang_cd), hΔf, hΔg, hcross, mul_zero,
    add_zero]
  simp only [Function.comp_apply]; ring

/-- Divergence identity for an angular flux field
$y \mapsto (A(\|y\|) B(\theta(y))) \mathrm{rot90}(y)$ off the closed nonnegative horizontal ray. -/
theorem sum_lineDeriv_polarAngularField {x : EuclideanSpace ℝ (Fin 2)}
    (hx : -planeToComplex x ∈ Complex.slitPlane) {A B : ℝ → ℝ} {A' B' : ℝ}
    (hA : HasDerivAt A A' ‖x‖) (hB : HasDerivAt B B' (sectorAngle x)) :
    ∑ i : Fin 2,
      lineDeriv ℝ (fun y ↦ (A ‖y‖ * B (sectorAngle y)) * rot90 y i) x
        (EuclideanSpace.basisFun (Fin 2) ℝ i) = A ‖x‖ * B' := by
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (ne_zero_of_neg_planeToComplex_mem_slitPlane hx)
  set gvec : Plane2 := (A' * B (sectorAngle x) / ‖x‖) • x + (A ‖x‖ * B' / ‖x‖ ^ 2) • rot90 x
  have hΦ : HasFDerivAt (fun y : Plane2 ↦ A ‖y‖ * B (sectorAngle y))
      (InnerProductSpace.toDual ℝ Plane2 gvec) x :=
    (hasGradientAt_polarSeparable hx hA hB).hasFDerivAt
  have hterm (i : Fin 2) :
      lineDeriv ℝ (fun y ↦ (A ‖y‖ * B (sectorAngle y)) * rot90 y i) x
        (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      ⟪gvec, EuclideanSpace.basisFun (Fin 2) ℝ i⟫_ℝ * rot90 x i +
        (A ‖x‖ * B (sectorAngle x)) * rot90 (EuclideanSpace.basisFun (Fin 2) ℝ i) i := by
    let Li : Plane2 →L[ℝ] ℝ := (EuclideanSpace.proj i).comp rot90.toContinuousLinearMap
    have hLi : ∀ y : Plane2, Li y = rot90 y i := fun _ ↦ rfl
    have hmul : HasFDerivAt (fun y : Plane2 ↦ (A ‖y‖ * B (sectorAngle y)) * rot90 y i)
        ((A ‖x‖ * B (sectorAngle x)) • Li + Li x • InnerProductSpace.toDual ℝ Plane2 gvec) x :=
      hΦ.mul Li.hasFDerivAt
    rw [(hmul.hasLineDerivAt (EuclideanSpace.basisFun (Fin 2) ℝ i)).lineDeriv]
    simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, hLi]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdiv0 : ∑ i : Fin 2,
      (A ‖x‖ * B (sectorAngle x)) * rot90 (EuclideanSpace.basisFun (Fin 2) ℝ i) i = 0 := by
    rw [Fin.sum_univ_two]; simp [rot90_apply_zero, rot90_apply_one, EuclideanSpace.basisFun_apply]
  have hinner : ∑ i : Fin 2, ⟪gvec, EuclideanSpace.basisFun (Fin 2) ℝ i⟫_ℝ * rot90 x i =
      ⟪gvec, rot90 x⟫_ℝ := by
    rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_inner_mul_inner _ (rot90 x)]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 1; rw [EuclideanSpace.basisFun_inner]
  rw [hdiv0, add_zero, hinner, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_self_rot90, mul_zero, zero_add, real_inner_self_eq_norm_sq, norm_rot90]
  field_simp [hnorm_ne]

end PolarCalculus

/-! ### 4. Angular Sine/Cosine Hilbert Bases and Dependent Polar Hilbert Basis -/

section AngularAndPolarBases

/-- Normalized $m$-th Dirichlet sine eigenmode on $(0, \alpha)$:
$\theta \mapsto \sqrt{2 / \alpha} \sin((m + 1) \pi \theta / \alpha)$. -/
def sectorSinMode (α : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  √(2 / α) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * θ / α)

/-- Definitional unfolding of `sectorSinMode`. -/
theorem sectorSinMode_def (α : ℝ) (m : ℕ) (θ : ℝ) :
    sectorSinMode α m θ = √(2 / α) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * θ / α) := by
  unfold sectorSinMode; rfl

/-- Normalized $m$-th Neumann cosine eigenmode on $(0, \alpha)$:
$1 / \sqrt{\alpha}$ for $m = 0$, and $\sqrt{2 / \alpha} \cos(m \pi \theta / \alpha)$ for
$m \ge 1$. -/
def sectorCosMode (α : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  if m = 0 then 1 / √α else √(2 / α) * Real.cos ((m : ℝ) * Real.pi * θ / α)

/-- Definitional unfolding of `sectorCosMode`. -/
theorem sectorCosMode_def (α : ℝ) (m : ℕ) (θ : ℝ) :
    sectorCosMode α m θ =
      if m = 0 then 1 / √α else √(2 / α) * Real.cos ((m : ℝ) * Real.pi * θ / α) := by
  unfold sectorCosMode; rfl

@[simp, grind =]
theorem sectorCosMode_zero (α : ℝ) (θ : ℝ) : sectorCosMode α 0 θ = 1 / √α := by
  rw [sectorCosMode_def, ite_eq_left rfl]

@[simp, grind =]
theorem sectorCosMode_succ (α : ℝ) (m : ℕ) (θ : ℝ) :
    sectorCosMode α (m + 1) θ = √(2 / α) * Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * θ / α) := by
  rw [sectorCosMode_def, ite_eq_right (Nat.succ_ne_zero m)]

private lemma integral_cos_int_mul_pi_div {α : ℝ} (hα : 0 < α) (k : ℤ) :
    ∫ θ in (0 : ℝ)..α, Real.cos ((k : ℝ) * Real.pi * θ / α) = if k = 0 then α else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hderiv (θ : ℝ) : HasDerivAt
        (fun t : ℝ ↦ (α / ((k : ℝ) * Real.pi)) * Real.sin ((k : ℝ) * Real.pi * t / α))
        (Real.cos ((k : ℝ) * Real.pi * θ / α)) θ := by
      have harg : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * Real.pi * t / α)
          ((k : ℝ) * Real.pi / α) θ := by
        simpa [mul_div_assoc] using ((hasDerivAt_id θ).const_mul ((k : ℝ) * Real.pi)).div_const α
      refine (((Real.hasDerivAt_sin _).comp θ harg).const_mul _).congr_deriv ?_
      field_simp [hk', Real.pi_ne_zero, hα.ne']
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * θ / α))
        volume 0 α :=
      (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * θ / α)).intervalIntegrable
        0 α
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ) hint,
      mul_div_cancel_right₀ _ hα.ne', mul_zero, zero_div, Real.sin_zero, Real.sin_int_mul_pi]
    ring

private lemma inner_L2_real_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])

private lemma memLp_continuous_restrict_Ioo {α : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Set.Ioo 0 α)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Set.Icc 0 α))
  exact MemLp.of_bound hg.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ ↦ hC θ (Set.Ioo_subset_Icc_self hθ))

private lemma memLp_sectorSinMode {α : ℝ} (m : ℕ) :
    MemLp (sectorSinMode α m) 2 (volume.restrict (Set.Ioo 0 α)) :=
  memLp_continuous_restrict_Ioo <| by
    rw [show sectorSinMode α m =
      fun θ ↦ √(2 / α) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * θ / α) from
      funext (sectorSinMode_def α m)]; fun_prop

private lemma memLp_sectorCosMode {α : ℝ} (m : ℕ) :
    MemLp (sectorCosMode α m) 2 (volume.restrict (Set.Ioo 0 α)) :=
  memLp_continuous_restrict_Ioo <| by
    rcases m with _ | m
    · rw [show sectorCosMode α 0 = fun _ ↦ 1 / √α from funext (sectorCosMode_zero α)]
      exact continuous_const
    · rw [show sectorCosMode α (m + 1) =
        fun θ ↦ √(2 / α) * Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * θ / α) from
        funext (sectorCosMode_succ α m)]; fun_prop

private lemma integral_Ioo_eq_intervalIntegral {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) :
    ∫ θ in Set.Ioo (0 : ℝ) α, f θ = ∫ θ in (0 : ℝ)..α, f θ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hα.le]

private lemma intervalIntegrable_cos_int (α : ℝ) (k : ℤ) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * θ / α)) volume 0 α :=
  (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * θ / α)).intervalIntegrable
    0 α

private lemma integral_trig_prod {α : ℝ} (hα : 0 < α) (s : ℝ) (m n : ℕ) :
    ∫ θ in (0 : ℝ)..α,
        (1 / α) * (Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * Real.pi * θ / α) +
          s * Real.cos (((m + n + 2 : ℕ) : ℤ) * Real.pi * θ / α)) =
      if m = n then 1 else 0 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (intervalIntegrable_cos_int α ((m : ℤ) - (n : ℤ)))
      ((intervalIntegrable_cos_int α ((m + n + 2 : ℕ) : ℤ)).const_mul s),
    intervalIntegral.integral_const_mul, integral_cos_int_mul_pi_div hα,
    integral_cos_int_mul_pi_div hα, ite_eq_right (by omega : ((m + n + 2 : ℕ) : ℤ) ≠ 0),
    mul_zero, add_zero]
  by_cases hmn : m = n
  · subst hmn; simp [hα.ne']
  · rw [ite_eq_right (by omega : (m : ℤ) - (n : ℤ) ≠ 0), ite_eq_right hmn, mul_zero]

private lemma inner_toLp_Ioo_eq {α : ℝ} (hα : 0 < α) {g₁ g₂ : ℝ → ℝ}
    (h₁ : MemLp g₁ 2 (volume.restrict (Set.Ioo 0 α)))
    (h₂ : MemLp g₂ 2 (volume.restrict (Set.Ioo 0 α))) :
    ⟪h₁.toLp g₁, h₂.toLp g₂⟫_ℝ = ∫ θ in (0 : ℝ)..α, g₁ θ * g₂ θ := by
  rw [inner_L2_real_eq_integral, ← integral_Ioo_eq_intervalIntegral hα]
  refine integral_congr_ae ?_
  filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with _ ha hb; rw [ha, hb]

private lemma trig_prod_identity {α : ℝ} (hα : 0 < α) (m n : ℕ) (θ : ℝ) :
    sectorSinMode α m θ * sectorSinMode α n θ =
      (1 / α) * (Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * Real.pi * θ / α) +
        (-1) * Real.cos (((m + n + 2 : ℕ) : ℤ) * Real.pi * θ / α)) ∧
    sectorCosMode α (m + 1) θ * sectorCosMode α (n + 1) θ =
      (1 / α) * (Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * Real.pi * θ / α) +
        1 * Real.cos (((m + n + 2 : ℕ) : ℤ) * Real.pi * θ / α)) := by
  have hsq : √(2 / α) * √(2 / α) = 2 / α := Real.mul_self_sqrt (by positivity)
  have hsub : ((m : ℤ) - (n : ℤ) : ℤ) * Real.pi * θ / α =
      ((m + 1 : ℕ) : ℝ) * Real.pi * θ / α - ((n + 1 : ℕ) : ℝ) * Real.pi * θ / α := by
    push_cast; ring
  have hadd : ((m + n + 2 : ℕ) : ℤ) * Real.pi * θ / α =
      ((m + 1 : ℕ) : ℝ) * Real.pi * θ / α + ((n + 1 : ℕ) : ℝ) * Real.pi * θ / α := by
    push_cast; ring
  constructor
  · rw [sectorSinMode_def, sectorSinMode_def, hsub, hadd, Real.cos_sub, Real.cos_add]
    linear_combination (Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * θ / α) *
      Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * θ / α)) * hsq
  · rw [sectorCosMode_succ, sectorCosMode_succ, hsub, hadd, Real.cos_sub, Real.cos_add]
    linear_combination (Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * θ / α) *
      Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * θ / α)) * hsq

private lemma orthonormal_sectorSinMode {α : ℝ} (hα : 0 < α) :
    Orthonormal ℝ (fun m : ℕ ↦ (memLp_sectorSinMode (α := α) m).toLp (sectorSinMode α m)) := by
  rw [orthonormal_iff_ite]; intro m n
  rw [inner_toLp_Ioo_eq hα, ← integral_trig_prod hα (-1) m n]
  exact intervalIntegral.integral_congr fun θ _ ↦ (trig_prod_identity hα m n θ).1

private lemma orthonormal_sectorCosMode {α : ℝ} (hα : 0 < α) :
    Orthonormal ℝ (fun m : ℕ ↦ (memLp_sectorCosMode (α := α) m).toLp (sectorCosMode α m)) := by
  rw [orthonormal_iff_ite]; intro m n; rw [inner_toLp_Ioo_eq hα]
  rcases m with _ | m <;> rcases n with _ | n
  · simp only [sectorCosMode_zero, ↓reduceIte, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    rw [show (1 / √α) * (1 / √α) = 1 / α by rw [one_div_mul_one_div, Real.mul_self_sqrt hα.le]]
    field_simp [hα.ne']
  · simp only [sectorCosMode_zero, sectorCosMode_succ, Nat.zero_ne_add_one, ↓reduceIte]
    rw [show (fun θ ↦ 1 / √α * (√(2 / α) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * θ / α))) =
        fun θ ↦ (1 / √α * √(2 / α)) * Real.cos (((n + 1 : ℕ) : ℤ) * Real.pi * θ / α) by
          ext θ; push_cast; ring,
      intervalIntegral.integral_const_mul, integral_cos_int_mul_pi_div hα,
      ite_eq_right (by omega), mul_zero]
  · simp only [sectorCosMode_zero, sectorCosMode_succ, Nat.add_one_ne_zero, ↓reduceIte]
    rw [show (fun θ ↦ √(2 / α) * Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * θ / α) * (1 / √α)) =
        fun θ ↦ (√(2 / α) * (1 / √α)) * Real.cos (((m + 1 : ℕ) : ℤ) * Real.pi * θ / α) by
          ext θ; push_cast; ring,
      intervalIntegral.integral_const_mul, integral_cos_int_mul_pi_div hα,
      ite_eq_right (by omega), mul_zero]
  · simp only [Nat.add_right_cancel_iff]
    rw [← integral_trig_prod hα 1 m n]
    exact intervalIntegral.integral_congr fun θ _ ↦ (trig_prod_identity hα m n θ).2

private lemma integral_neg_zero_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (g : ℝ → E) :
    ∫ x in (-α)..0, g x = ∫ u in (0 : ℝ)..α, g (-u) := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := α) (f := g)
  rw [neg_zero] at h; exact h.symm

private lemma integral_symm_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : 0 < α) {g : ℝ → E} (hg : IntegrableOn g (Set.Ioc (-α) α) volume) :
    ∫ x in (-α)..α, g x = (∫ u in (0 : ℝ)..α, g (-u)) + ∫ u in (0 : ℝ)..α, g u := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        (hg.mono_set (Set.Ioc_subset_Ioc_right hα.le)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hα.le).mpr
        (hg.mono_set (Set.Ioc_subset_Ioc_left (by linarith)))),
    integral_neg_zero_eq]

private lemma eq_zero_of_odd_or_even_fourierCoeffOn_zero {α : ℝ} (hα : 0 < α) (σ : ℝ)
    (hσ : σ ^ 2 = 1) (f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 α)))
    (hfourier : ∀ n : ℤ,
      ∫ x in (0 : ℝ)..α,
        (Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (2 * α))) +
          (σ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (2 * α))) *
          (f x : ℂ) = 0) : f = 0 := by
  have hneg : -α < α := by linarith
  let F : ℝ → ℝ := fun x ↦ if 0 < x then f x else σ * f (-x)
  let FC : ℝ → ℂ := fun x ↦ (F x : ℂ)
  have hf_Ioc : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Set.Ioc 0 α)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact Lp.memLp f
  have hF_Ioc : MemLp F 2 (volume.restrict (Set.Ioc (-α) α)) := by
    have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) α = Set.Ioo (-α) 0 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hf_neg : MemLp (fun x ↦ σ * f (-x)) 2 (volume.restrict (Set.Ioc (-α) 0)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ((Lp.memLp f).comp_measurePreserving (hpre ▸
        (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
          measurableSet_Ioo)).const_mul σ
    have h1 : MemLp F 2 (volume.restrict (Set.Ioc (-α) 0)) :=
      hf_neg.ae_eq ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ by
        dsimp only [F]; rw [ite_eq_right (not_lt.mpr hx.2)])
    have h2 : MemLp F 2 (volume.restrict (Set.Ioc 0 α)) :=
      hf_Ioc.ae_eq ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ by
        dsimp only [F]; rw [ite_eq_left hx.1])
    exact (h1.add_measure h2).mono_measure (by
      rw [← Set.Ioc_union_Ioc_eq_Ioc (by linarith) hα.le]; exact Measure.restrict_union_le _ _)
  have hFC_L2 : MemLp FC 2 (volume.restrict (Set.Ioc (-α) α)) :=
    Complex.ofRealCLM.comp_memLp' hF_Ioc
  have hcoeff_zero (n : ℤ) : fourierCoeffOn hneg FC n = 0 := by
    rw [fourierCoeffOn_eq_integral]
    have hT : α - (-α) = 2 * α := by ring
    have hint_all : IntegrableOn
        (fun x : ℝ ↦ fourier (-n) (x : AddCircle (α - (-α))) • FC x) (Set.Ioc (-α) α) volume :=
      (hFC_L2.integrable one_le_two).bdd_mul
        (((map_continuous (fourier (-n))).comp
          (QuotientAddGroup.continuous_mk :
            Continuous fun x : ℝ ↦ (x : AddCircle (α - (-α))))).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by rw [fourier_apply, Circle.norm_coe])
    rw [integral_symm_split hα hint_all]
    have hfour (k : ℤ) (x : ℝ) :
        fourier k (x : AddCircle (α - (-α))) • FC x =
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) / (2 * α)) * FC x := by
      rw [fourier_coe_apply, smul_eq_mul, hT]; congr 2; push_cast; ring
    simp_rw [hfour]
    have hleft : ∫ u in (0 : ℝ)..α,
          Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * ((-u : ℝ) : ℂ) / (2 * α)) *
            FC (-u) =
        ∫ u in (0 : ℝ)..α,
          (σ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (u : ℂ) / (2 * α)) *
            (f u : ℂ) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
        rw [Set.uIoc_of_le hα.le] at hu; dsimp only [FC, F]
        rw [ite_eq_right (not_lt.mpr (neg_nonpos.mpr hu.1.le)), neg_neg]; push_cast
        rw [show 2 * Real.pi * Complex.I * -(n : ℂ) * -(u : ℂ) / (2 * (α : ℂ)) =
          2 * Real.pi * Complex.I * (n : ℂ) * (u : ℂ) / (2 * (α : ℂ)) by ring]; ring)
    have hright : ∫ u in (0 : ℝ)..α,
          Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (u : ℂ) / (2 * α)) * FC u =
        ∫ u in (0 : ℝ)..α,
          Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (u : ℂ) / (2 * α))) * (f u : ℂ) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
        rw [Set.uIoc_of_le hα.le] at hu; dsimp only [FC, F]; rw [ite_eq_left hu.1]
        congr 2; push_cast; ring)
    have hfC_int : IntervalIntegrable (fun u : ℝ ↦ (f u : ℂ)) volume 0 α :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hα.le).mpr
        ((Complex.ofRealCLM.comp_memLp' hf_Ioc).integrable one_le_two)
    rw [hleft, hright, ← intervalIntegral.integral_add (hfC_int.continuousOn_mul (by fun_prop))
        (hfC_int.continuousOn_mul (by fun_prop)),
      show (∫ u in (0 : ℝ)..α,
          ((σ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (u : ℂ) / (2 * α)) *
              (f u : ℂ) +
            Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (u : ℂ) / (2 * α))) *
              (f u : ℂ))) = 0 by simpa only [add_mul, add_comm] using hfourier n,
      smul_zero]
  have hI0 : (α - (-α))⁻¹ • ∫ x in (-α)..α, ‖FC x‖ ^ 2 = 0 :=
    (hasSum_sq_fourierCoeffOn hneg hFC_L2).unique (by
      simp only [hcoeff_zero, norm_zero, zero_pow two_ne_zero]; exact hasSum_zero)
  rw [smul_eq_mul, mul_eq_zero] at hI0
  have hint0 : ∫ x in (-α)..α, (F x) ^ 2 = 0 := by
    simpa [FC, Complex.norm_real] using hI0.resolve_left (inv_ne_zero (by linarith))
  rw [integral_symm_split hα hF_Ioc.integrable_sq] at hint0
  have hleft2 : ∫ u in (0 : ℝ)..α, (F (-u)) ^ 2 = ∫ u in (0 : ℝ)..α, (f u) ^ 2 :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
      rw [Set.uIoc_of_le hα.le] at hu; dsimp only [F]
      rw [ite_eq_right (not_lt.mpr (neg_nonpos.mpr hu.1.le)), neg_neg, mul_pow, hσ, one_mul])
  have hright2 : ∫ u in (0 : ℝ)..α, (F u) ^ 2 = ∫ u in (0 : ℝ)..α, (f u) ^ 2 :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
      rw [Set.uIoc_of_le hα.le] at hu; dsimp only [F]; rw [ite_eq_left hu.1])
  rw [hleft2, hright2] at hint0
  have hfnorm : ‖f‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_L2_real_eq_integral]
    exact (integral_congr_ae (.of_forall fun _ ↦ (sq _).symm)).trans
      (by rw [integral_Ioo_eq_intervalIntegral hα]; linarith)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hfnorm)

private lemma exp_comb_trig {α : ℝ} (hα : 0 < α) (n : ℤ) (x : ℝ) :
    Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (2 * α))) +
        ((-1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (2 * α)) =
      (-2 * Complex.I) * (Real.sin ((n : ℝ) * Real.pi * x / α) : ℂ) ∧
    Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (2 * α))) +
        ((1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (2 * α)) =
      (2 : ℂ) * (Real.cos ((n : ℝ) * Real.pi * x / α) : ℂ) := by
  set t : ℝ := (n : ℝ) * Real.pi * x / α
  have ha : 2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (2 * (α : ℂ)) =
      (t : ℂ) * Complex.I := by dsimp only [t]; push_cast; field_simp [hα.ne']
  constructor <;>
    (rw [ha, Complex.exp_mul_I, show -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring)

private lemma ortho_scale_Ioo {α : ℝ} (hα : 0 < α) {c : ℝ} (hc0 : c ≠ 0) {u g : ℝ → ℝ}
    (heq : ∀ θ, u θ = c * g θ) {m_lp : MemLp u 2 (volume.restrict (Set.Ioo 0 α))}
    {f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 α))} (h0 : ⟪m_lp.toLp u, f⟫_ℝ = 0) :
    ∫ θ in (0 : ℝ)..α, g θ * f θ = 0 := by
  rw [inner_L2_real_eq_integral] at h0
  have hc : ∫ θ in Set.Ioo (0 : ℝ) α, m_lp.toLp u θ * f θ = c * ∫ θ in (0 : ℝ)..α, g θ * f θ := by
    rw [← integral_Ioo_eq_intervalIntegral hα, ← integral_const_mul]
    exact integral_congr_ae (m_lp.coeFn_toLp.mono fun θ hθ ↦ by dsimp only; rw [hθ, heq, mul_assoc])
  rw [hc, mul_eq_zero] at h0; exact h0.resolve_left hc0

/-- Complete orthonormal Dirichlet sine `HilbertBasis` on `Lp ℝ 2 (volume.restrict (Set.Ioo 0 α))`
for every aperture $\alpha > 0$. -/
def sectorSinHilbertBasis {α : ℝ} (hα : 0 < α) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo 0 α))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_sectorSinMode hα) <| by
    rw [Submodule.eq_bot_iff]; intro f hf
    have hortho (m : ℕ) :
        ∫ θ in (0 : ℝ)..α, Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * θ / α) * f θ = 0 :=
      ortho_scale_Ioo hα (Real.sqrt_pos.mpr (by positivity)).ne' (sectorSinMode_def α m)
        ((Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨m, rfl⟩))
    refine eq_zero_of_odd_or_even_fourierCoeffOn_zero hα (-1) (by norm_num) f fun n ↦ ?_
    have hcongr (x : ℝ) :
        (Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (2 * α))) +
          ((-1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (2 * α))) *
          (f x : ℂ) =
        (-2 * Complex.I) * ((Real.sin ((n : ℝ) * Real.pi * x / α) * f x : ℝ) : ℂ) := by
      rw [(exp_comb_trig hα n x).1, Complex.ofReal_mul, mul_assoc]
    simp_rw [hcongr]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    suffices h0 : ∫ x in (0 : ℝ)..α, Real.sin ((n : ℝ) * Real.pi * x / α) * f x = 0 by
      rw [h0, Complex.ofReal_zero, mul_zero]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · lift -n to ℕ using (neg_pos.mpr hn).le with k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hn_eq : (n : ℝ) = -((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n = -((m + 1 : ℕ) : ℤ))
      simp_rw [hn_eq, neg_mul, neg_div, Real.sin_neg, neg_mul, intervalIntegral.integral_neg]
      rw [hortho m, neg_zero]
    · simp
    · lift n to ℕ using hn.le
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); simpa using hortho m

/-- Almost-everywhere representative of the $m$-th mode of `sectorSinHilbertBasis hα`. -/
theorem coeFn_sectorSinHilbertBasis {α : ℝ} (hα : 0 < α) (m : ℕ) :
    (sectorSinHilbertBasis hα m : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 α)] sectorSinMode α m := by
  unfold sectorSinHilbertBasis; rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (memLp_sectorSinMode (α := α) m).coeFn_toLp

/-- Complete orthonormal Neumann cosine `HilbertBasis` on `Lp ℝ 2 (volume.restrict (Set.Ioo 0 α))`
for every aperture $\alpha > 0$. -/
def sectorCosHilbertBasis {α : ℝ} (hα : 0 < α) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo 0 α))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_sectorCosMode hα) <| by
    rw [Submodule.eq_bot_iff]; intro f hf
    have hortho (m : ℕ) :
        ∫ θ in (0 : ℝ)..α, Real.cos ((m : ℝ) * Real.pi * θ / α) * f θ = 0 := by
      have h0 : ⟪(memLp_sectorCosMode m).toLp (sectorCosMode α m), f⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨m, rfl⟩)
      rcases m with _ | m
      · exact ortho_scale_Ioo hα (div_ne_zero one_ne_zero (Real.sqrt_pos.mpr hα).ne')
          (fun θ ↦ by rw [sectorCosMode_zero]; simp) h0
      · exact ortho_scale_Ioo hα (Real.sqrt_pos.mpr (by positivity)).ne' (sectorCosMode_succ α m) h0
    refine eq_zero_of_odd_or_even_fourierCoeffOn_zero hα 1 (by norm_num) f fun n ↦ ?_
    have hcongr (x : ℝ) :
        (Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (2 * α))) +
          ((1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (2 * α))) *
          (f x : ℂ) =
        (2 : ℂ) * ((Real.cos ((n : ℝ) * Real.pi * x / α) * f x : ℝ) : ℂ) := by
      rw [(exp_comb_trig hα n x).2, Complex.ofReal_mul, mul_assoc]
    simp_rw [hcongr]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    suffices h0 : ∫ x in (0 : ℝ)..α, Real.cos ((n : ℝ) * Real.pi * x / α) * f x = 0 by
      rw [h0, Complex.ofReal_zero, mul_zero]
    rcases le_or_gt 0 n with hn | hn
    · lift n to ℕ using hn; simpa using hortho n
    · lift -n to ℕ using (neg_pos.mpr hn).le with k hk
      have hn_eq : (n : ℝ) = -(k : ℝ) := by exact_mod_cast (by omega : n = -(k : ℤ))
      simp_rw [hn_eq, neg_mul, neg_div, Real.cos_neg]; exact hortho k

/-- Almost-everywhere representative of the $m$-th mode of `sectorCosHilbertBasis hα`. -/
theorem coeFn_sectorCosHilbertBasis {α : ℝ} (hα : 0 < α) (m : ℕ) :
    (sectorCosHilbertBasis hα m : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 α)] sectorCosMode α m := by
  unfold sectorCosHilbertBasis; rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (memLp_sectorCosMode (α := α) m).coeFn_toLp

private lemma inner_prodMul_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₁] [SFinite μ₂]
    (f₁ g₁ : Lp ℝ 2 μ₁) (f₂ g₂ : Lp ℝ 2 μ₂) :
    ⟪Lp.prodMul f₁ f₂, Lp.prodMul g₁ g₂⟫_ℝ = ⟪f₁, g₁⟫_ℝ * ⟪f₂, g₂⟫_ℝ := by
  rw [inner_L2_real_eq_integral, inner_L2_real_eq_integral, inner_L2_real_eq_integral]
  have hcongr : ∫ xy, Lp.prodMul f₁ f₂ xy * Lp.prodMul g₁ g₂ xy ∂(μ₁.prod μ₂) =
      ∫ xy, (f₁ xy.1 * g₁ xy.1) * (f₂ xy.2 * g₂ xy.2) ∂(μ₁.prod μ₂) :=
    integral_congr_ae (by
      filter_upwards [Lp.coeFn_prodMul f₁ f₂, Lp.coeFn_prodMul g₁ g₂] with xy h1 h2
      rw [h1, h2]; ring)
  rw [hcongr, integral_prod_mul (f := fun x ↦ f₁ x * g₁ x) (g := fun y ↦ f₂ y * g₂ y)]

private lemma norm_sq_toLp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : MemLp g 2 μ) : ‖hg.toLp g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_L2_real_eq_integral]
  exact integral_congr_ae (hg.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx, sq])

private lemma ae_slice_eq_zero_of_ortho_prodMul {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ₁ : Measure α} {μ₂ : Measure β} [SigmaFinite μ₁] [SigmaFinite μ₂]
    (b₁ : HilbertBasis ℕ ℝ (Lp ℝ 2 μ₁)) (b₂ : ℕ → HilbertBasis ℕ ℝ (Lp ℝ 2 μ₂))
    {f : Lp ℝ 2 (μ₁.prod μ₂)}
    (hperp : ∀ (i j : ℕ), ⟪Lp.prodMul (b₁ i) (b₂ i j), f⟫_ℝ = 0) (i : ℕ) :
    ∀ᵐ r ∂μ₂, ∫ u, b₁ i u * f (u, r) ∂μ₁ = 0 := by
  have hint_f : Integrable (fun ur ↦ (f ur) ^ 2) (μ₁.prod μ₂) := (Lp.memLp f).integrable_sq
  let h : β → ℝ := fun r ↦ ∫ u, b₁ i u * f (u, r) ∂μ₁
  have hh_meas : AEStronglyMeasurable h μ₂ :=
    ((Lp.aestronglyMeasurable (b₁ i)).comp_fst.mul
      (Lp.aestronglyMeasurable f)).prod_swap.integral_prod_right'
  have hh_sq : ∀ᵐ r ∂μ₂, (h r) ^ 2 ≤ ∫ u, (f (u, r)) ^ 2 ∂μ₁ := by
    filter_upwards [hint_f.prod_left_ae, (Lp.aestronglyMeasurable f).prodMk_right] with r hr hmr
    have hf_r : MemLp (fun u ↦ f (u, r)) 2 μ₁ := (memLp_two_iff_integrable_sq hmr).mpr hr
    have hcs := abs_real_inner_le_norm (b₁ i) (hf_r.toLp _)
    have hc : ∫ u, b₁ i u * (hf_r.toLp _) u ∂μ₁ = h r :=
      integral_congr_ae (hf_r.coeFn_toLp.mono fun _ hu ↦ by dsimp only; rw [hu])
    rw [b₁.orthonormal.1 i, one_mul, inner_L2_real_eq_integral, hc] at hcs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rwa [sq_abs, norm_sq_toLp_eq_integral hf_r] at hsq
  have hh_memLp : MemLp h 2 μ₂ := (memLp_two_iff_integrable_sq hh_meas).mpr
    (hint_f.integral_prod_right.mono' (hh_meas.pow 2) (hh_sq.mono fun r hr ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hr))
  have hh_ortho (j : ℕ) : ⟪b₂ i j, hh_memLp.toLp h⟫_ℝ = 0 := by
    have h0 := hperp i j; rw [inner_L2_real_eq_integral] at h0 ⊢
    have hint_p : Integrable (fun ur : α × β ↦ (b₁ i ur.1 * b₂ i j ur.2) * f ur) (μ₁.prod μ₂) :=
      ((Lp.memLp (b₁ i)).mul_prod (Lp.memLp (b₂ i j))).integrable_mul (Lp.memLp f)
    have hc : ∫ ur, Lp.prodMul (b₁ i) (b₂ i j) ur * f ur ∂(μ₁.prod μ₂) =
        ∫ ur, (b₁ i ur.1 * b₂ i j ur.2) * f ur ∂(μ₁.prod μ₂) :=
      integral_congr_ae ((Lp.coeFn_prodMul (b₁ i) (b₂ i j)).mono fun _ hur ↦ by
        dsimp only at hur ⊢; rw [hur])
    rw [hc, integral_prod_symm _ hint_p] at h0
    calc ∫ r, b₂ i j r * (hh_memLp.toLp h) r ∂μ₂
        = ∫ r, b₂ i j r * h r ∂μ₂ :=
          integral_congr_ae (hh_memLp.coeFn_toLp.mono fun _ hr ↦ by dsimp only; rw [hr])
      _ = ∫ r, ∫ u, (b₁ i u * b₂ i j r) * f (u, r) ∂μ₁ ∂μ₂ :=
          integral_congr_ae (.of_forall fun r ↦ by
            dsimp only [h]; rw [← integral_const_mul]; congr 1; ext u; ring)
      _ = 0 := h0
  have hh_lp0 : hh_memLp.toLp h = 0 := (b₂ i).repr.injective (by
    ext j; rw [map_zero, lp.coeFn_zero, Pi.zero_apply, (b₂ i).repr_apply_apply, hh_ortho j])
  filter_upwards [hh_memLp.coeFn_toLp, Lp.coeFn_zero ℝ 2 μ₂] with r hr1 hr2
  dsimp only [h] at hr1; rw [← hr1, hh_lp0, hr2, Pi.zero_apply]

private lemma exists_dependent_prod_hilbertBasis {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ₁ : Measure α} {μ₂ : Measure β} [SigmaFinite μ₁] [SigmaFinite μ₂]
    (b₁ : HilbertBasis ℕ ℝ (Lp ℝ 2 μ₁)) (b₂ : ℕ → HilbertBasis ℕ ℝ (Lp ℝ 2 μ₂)) :
    ∃ b : HilbertBasis (ℕ × ℕ) ℝ (Lp ℝ 2 (μ₁.prod μ₂)),
      ∀ p : ℕ × ℕ, b p = Lp.prodMul (b₁ p.1) (b₂ p.1 p.2) := by
  classical
  let v : ℕ × ℕ → Lp ℝ 2 (μ₁.prod μ₂) := fun p ↦ Lp.prodMul (b₁ p.1) (b₂ p.1 p.2)
  have hortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro p q; rw [inner_prodMul_real]
    by_cases hpq : p = q
    · subst hpq; simp [b₁.orthonormal.1, (b₂ p.1).orthonormal.1]
    · simp only [hpq, ↓reduceIte]
      by_cases h1 : p.1 = q.1
      · rcases p with ⟨i, j⟩; rcases q with ⟨i', k⟩; dsimp only at h1 ⊢; subst h1
        rw [(b₂ i).orthonormal.2 (fun hjk ↦ hpq (Prod.ext rfl hjk)), mul_zero]
      · rw [b₁.orthonormal.2 h1, zero_mul]
  have hcomplete : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro f hf
    have hperp (i j : ℕ) : ⟪Lp.prodMul (b₁ i) (b₂ i j), f⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    have hint_f : Integrable (fun ur ↦ (f ur) ^ 2) (μ₁.prod μ₂) := (Lp.memLp f).integrable_sq
    have hnorm0 : ∫ ur, (f ur) ^ 2 ∂(μ₁.prod μ₂) = 0 := by
      rw [integral_prod_symm _ hint_f]; refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_all_iff.mpr (ae_slice_eq_zero_of_ortho_prodMul b₁ b₂ hperp),
        hint_f.prod_left_ae, (Lp.aestronglyMeasurable f).prodMk_right] with r hr0 hrint hmr
      have hf_r : MemLp (fun u ↦ f (u, r)) 2 μ₁ := (memLp_two_iff_integrable_sq hmr).mpr hrint
      have hfr_zero : hf_r.toLp _ = 0 := b₁.repr.injective (by
        ext i; rw [map_zero, lp.coeFn_zero, Pi.zero_apply, b₁.repr_apply_apply,
          inner_L2_real_eq_integral]
        exact (integral_congr_ae (hf_r.coeFn_toLp.mono fun _ hu ↦ by rw [hu])).trans (hr0 i))
      change ∫ u, (f (u, r)) ^ 2 ∂μ₁ = 0
      rw [← norm_sq_toLp_eq_integral hf_r, hfr_zero, norm_zero, zero_pow two_ne_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [← real_inner_self_eq_norm_sq, inner_L2_real_eq_integral]
      exact (integral_congr_ae (.of_forall fun _ ↦ by simp [sq])).trans hnorm0))
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hortho hcomplete, fun p ↦ by
    simp only [HilbertBasis.coe_mkOfOrthogonalEqBot, v]⟩

private lemma compMeasurePreserving_comp_id {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → α}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν μ) (hfg : g ∘ f =ᵐ[μ] id)
    (u : Lp ℝ 2 μ) :
    Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving g hg u) = u := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving g hg u) hf,
    hf.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u hg), hfg] with x h1 h2 hid
  exact h1.trans (h2.trans (congrArg u hid))

/-- Almost-everywhere representative of a separable polar product pulled back to
`Lp ℝ 2 (volume.restrict (sectorOpen α))` via `sectorPolar`. -/
theorem coeFn_compSectorPolar_prodMul {α : ℝ} (hα2 : α ≤ 2 * Real.pi)
    {f₁ : Lp ℝ 2 (volume.restrict (Set.Ioo 0 α))} {g₁ : ℝ → ℝ}
    (hf₁ : (f₁ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 α)] g₁)
    {f₂ : Lp ℝ 2 Real.radialMeasure} {g₂ : ℝ → ℝ}
    (hf₂ : (f₂ : ℝ → ℝ) =ᵐ[Real.radialMeasure] g₂) :
    (Lp.compMeasurePreserving sectorPolar (measurePreserving_sectorPolar hα2)
      (Lp.prodMul f₁ f₂) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      volume.restrict (sectorOpen α : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ g₁ (sectorAngle x) * g₂ ‖x‖ := by
  let μP := (volume.restrict (Set.Ioo 0 α)).prod Real.radialMeasure
  have hprod : (Lp.prodMul f₁ f₂ : ℝ × ℝ → ℝ) =ᵐ[μP] fun p ↦ g₁ p.1 * g₂ p.2 := by
    filter_upwards [Lp.coeFn_prodMul f₁ f₂, Measure.quasiMeasurePreserving_fst.ae hf₁,
      Measure.quasiMeasurePreserving_snd.ae hf₂] with p h0 h1 h2; rw [h0, h1, h2]
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.prodMul f₁ f₂)
      (measurePreserving_sectorPolar hα2),
    (measurePreserving_sectorPolar hα2).quasiMeasurePreserving.ae hprod] with x hx1 hx2
  exact hx1.trans hx2

/-- Dependent polar `HilbertBasis` on `Lp ℝ 2 (volume.restrict (sectorOpen α))` built from an
angular basis on `Ioo 0 α` and a family of radial bases on `Real.radialMeasure` ($\alpha \le 2\pi$).
-/
theorem exists_sector_polar_hilbertBasis {α : ℝ} (hα2 : α ≤ 2 * Real.pi)
    (b₁ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Set.Ioo 0 α))))
    (b₂ : ℕ → HilbertBasis ℕ ℝ (Lp ℝ 2 Real.radialMeasure)) :
    ∃ b : HilbertBasis (ℕ × ℕ) ℝ
        (Lp ℝ 2 (volume.restrict (sectorOpen α : Set (EuclideanSpace ℝ (Fin 2))))),
      ∀ p : ℕ × ℕ,
        b p = Lp.compMeasurePreserving sectorPolar (measurePreserving_sectorPolar hα2)
          (Lp.prodMul (b₁ p.1) (b₂ p.1 p.2)) := by
  let e : Lp ℝ 2 ((volume.restrict (Set.Ioo 0 α)).prod Real.radialMeasure) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (sectorOpen α : Set Plane2)) :=
    LinearIsometryEquiv.ofLinearIsometry
      (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ sectorPolar
        (measurePreserving_sectorPolar hα2))
      (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ sectorUnpolar
        (measurePreserving_sectorUnpolar hα2))
      (LinearMap.ext fun f ↦ compMeasurePreserving_comp_id (measurePreserving_sectorPolar hα2)
        (measurePreserving_sectorUnpolar hα2) (sectorUnpolar_comp_sectorPolar_ae α) f)
      (LinearMap.ext fun g ↦ compMeasurePreserving_comp_id (measurePreserving_sectorUnpolar hα2)
        (measurePreserving_sectorPolar hα2) (sectorPolar_comp_sectorUnpolar_ae hα2) g)
  obtain ⟨b, hb⟩ := exists_dependent_prod_hilbertBasis b₁ b₂
  exact ⟨b.mapₗᵢ e, fun p ↦ by rw [HilbertBasis.mapₗᵢ_apply, hb]; rfl⟩

end AngularAndPolarBases

/-! ### 5. Planar Rotations and Congruent Sector Tilings -/

section RotationsAndTilings

/-- Counterclockwise planar rotation by angle $\varphi \in \mathbb{R}$, bundled as a
`LinearIsometryEquiv` of `EuclideanSpace ℝ (Fin 2)`. -/
def rot2D (φ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planeToComplex.trans
    ((mulUnitComplexLIE (Complex.exp (Complex.I * (φ : ℂ)))
      (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])).trans planeToComplex.symm)

/-- Complex-multiplication unfolding of `rot2D`. -/
theorem rot2D_def (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D φ x = planeToComplex.symm (Complex.exp (Complex.I * (φ : ℂ)) * planeToComplex x) := by
  unfold rot2D mulUnitComplexLIE; rfl

@[simp, grind =]
theorem planeToComplex_rot2D (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex (rot2D φ x) = Complex.exp (Complex.I * (φ : ℂ)) * planeToComplex x := by
  rw [rot2D_def, LinearIsometryEquiv.apply_symm_apply]

@[simp, grind =]
theorem rot2D_zero :
    rot2D 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  refine LinearIsometryEquiv.ext fun x ↦ planeToComplex.injective ?_; simp

@[simp, grind =]
theorem rot2D_add (φ ψ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2D (φ + ψ) x = rot2D φ (rot2D ψ x) := by
  apply planeToComplex.injective
  simp only [planeToComplex_rot2D, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]

@[simp, grind =]
theorem rot2D_symm (φ : ℝ) : (rot2D φ).symm = rot2D (-φ) := by
  refine LinearIsometryEquiv.ext fun x ↦ (rot2D φ).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, ← rot2D_add, add_neg_cancel, rot2D_zero]; rfl

/-- Rotation equivariance in polar coordinates:
`rot2D φ (sectorUnpolar (θ, r)) = sectorUnpolar (θ + φ, r)`. -/
@[simp, grind =]
theorem rot2D_sectorUnpolar (φ θ r : ℝ) :
    rot2D φ (sectorUnpolar (θ, r)) = sectorUnpolar (θ + φ, r) := by
  apply planeToComplex.injective
  rw [planeToComplex_rot2D, planeToComplex_sectorUnpolar_eq_exp,
    planeToComplex_sectorUnpolar_eq_exp,
    show ((θ + φ : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I + Complex.I * (φ : ℂ) by
      push_cast; ring, Complex.exp_add]
  ring

/-- **Congruent sector-to-sector tiling**: for every $\ell \ge 1$ and $\alpha \in \mathbb{R}$ with
$\ell \alpha \le 2\pi$, $\ell$ rotated copies of `sectorOpen α` tile `sectorOpen (ℓ * α)`. -/
theorem isCongruentOpenTiling_sectorOpen_mul {α : ℝ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hle : (ℓ : ℝ) * α ≤ 2 * Real.pi) :
    PDE.IsCongruentOpenTiling (sectorOpen α) (sectorOpen ((ℓ : ℝ) * α)) ℓ := by
  by_cases hα : 0 < α
  · have hα2 : α ≤ 2 * Real.pi := by
      have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      nlinarith
    let g : Fin ℓ → (Plane2 ≃ᵃⁱ[ℝ] Plane2) :=
      fun i ↦ (rot2D ((i : ℝ) * α)).toAffineIsometryEquiv
    have himg (i : Fin ℓ) :
        (mapOpen (g i) (sectorOpen α) : Set Plane2) =
          sectorUnpolar '' (Set.Ioo ((i : ℝ) * α) (((i : ℝ) + 1) * α) ×ˢ Set.Ioo 0 1) := by
      rw [coe_mapOpen, sectorOpen_eq_image_sectorUnpolar hα2]
      ext y
      simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioo, g,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨⟨θ, r⟩, ⟨⟨hθ0, hθα⟩, hr⟩, rfl⟩, rfl⟩
        exact ⟨(θ + (i : ℝ) * α, r), ⟨⟨by linarith, by linarith⟩, hr⟩,
          (rot2D_sectorUnpolar ((i : ℝ) * α) θ r).symm⟩
      · rintro ⟨⟨θ, r⟩, ⟨⟨h1, h2⟩, hr⟩, rfl⟩
        exact ⟨sectorUnpolar (θ - (i : ℝ) * α, r),
          ⟨(θ - (i : ℝ) * α, r), ⟨⟨by linarith, by linarith⟩, hr⟩, rfl⟩,
          by rw [rot2D_sectorUnpolar, sub_add_cancel]⟩
    have hinj : Set.InjOn sectorUnpolar (Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 1) :=
      fun ⟨_, _⟩ hp₁ ⟨_, _⟩ hp₂ h ↦ by
        rw [← sectorPolar_sectorUnpolar hp₁.1 hp₁.2.1, ← sectorPolar_sectorUnpolar hp₂.1 hp₂.2.1, h]
    refine (isCongruentOpenTiling_iff _ _ _).mpr ⟨hℓ, g, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · intro y hy; rw [← SetLike.mem_coe, himg i] at hy
      rw [← SetLike.mem_coe, sectorOpen_eq_image_sectorUnpolar hle]
      rcases hy with ⟨⟨θ, r⟩, ⟨⟨h1, h2⟩, hr⟩, rfl⟩
      have hi1 : (i : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast i.isLt
      exact ⟨(θ, r), ⟨⟨by nlinarith [Nat.cast_nonneg (α := ℝ) i.1], by nlinarith⟩, hr⟩, rfl⟩
    · dsimp only; rw [himg i, himg j, Set.disjoint_left]
      rintro y ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
      have hi1 : (i : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast i.isLt
      have hj1 : (j : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast j.isLt
      have hp₁_mem : p₁ ∈ Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 1 :=
        ⟨⟨by nlinarith [hp₁.1.1, Nat.cast_nonneg (α := ℝ) i.1], by nlinarith [hp₁.1.2]⟩, hp₁.2⟩
      have hp₂_mem : p₂ ∈ Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 1 :=
        ⟨⟨by nlinarith [hp₂.1.1, Nat.cast_nonneg (α := ℝ) j.1], by nlinarith [hp₂.1.2]⟩, hp₂.2⟩
      rw [hinj hp₁_mem hp₂_mem heq.symm] at hp₁
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        nlinarith [hp₁.1.2, hp₂.1.1]
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
        nlinarith [hp₂.1.2, hp₁.1.1]
    · let S : Set ℝ := (Finset.univ.image fun k : Fin ℓ ↦ (k : ℝ) * α : Set ℝ)
      have hS_meas : MeasurableSet S := (Finset.finite_toSet _).measurableSet
      have hsub : (sectorOpen ((ℓ : ℝ) * α) : Set Plane2) \
            ⋃ i : Fin ℓ, (mapOpen (g i) (sectorOpen α) : Set Plane2) ⊆
          (sectorOpen ((ℓ : ℝ) * α) : Set Plane2) ∩ (sectorPolar ⁻¹' (S ×ˢ Set.univ)) := by
        rintro x ⟨hx_sec, hx_not⟩; have hx' := mem_sectorOpen_iff.mp hx_sec
        refine ⟨hx_sec, ?_, trivial⟩
        have hθ_mem : sectorAngle x ∈ Set.Ioo 0 ((ℓ : ℝ) * α) :=
          ⟨(sectorAngle_mem_Ioo hx'.2.1).1, hx'.2.2⟩
        let k : ℕ := ⌊sectorAngle x / α⌋₊
        have hk_lt : k < ℓ :=
          (Nat.floor_lt (div_nonneg hθ_mem.1.le hα.le)).mpr ((div_lt_iff₀ hα).mpr hθ_mem.2)
        have hk_le : (k : ℝ) * α ≤ sectorAngle x :=
          (le_div_iff₀ hα).mp (Nat.floor_le (div_nonneg hθ_mem.1.le hα.le))
        have hlt_succ : sectorAngle x < ((k : ℝ) + 1) * α :=
          (div_lt_iff₀ hα).mp (Nat.lt_floor_add_one (sectorAngle x / α))
        rcases hk_le.eq_or_lt with hEq | hLt
        · rw [sectorPolar_fst]
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨k, hk_lt⟩, Finset.mem_univ _, hEq⟩)
        · exfalso; apply hx_not; refine Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_⟩
          rw [himg ⟨k, hk_lt⟩]
          have hne : x ≠ 0 := ne_zero_of_neg_planeToComplex_mem_slitPlane hx'.2.1
          exact ⟨sectorPolar x,
            ⟨⟨by rw [sectorPolar_fst]; exact hLt, by rw [sectorPolar_fst]; exact hlt_succ⟩,
              ⟨by rw [sectorPolar_snd]; exact norm_pos_iff.mpr hne,
                by rw [sectorPolar_snd]; exact hx'.1⟩⟩,
            sectorUnpolar_sectorPolar x⟩
      have hmeas_pre : (volume.restrict (sectorOpen ((ℓ : ℝ) * α) : Set Plane2))
          (sectorPolar ⁻¹' (S ×ˢ Set.univ)) = 0 := by
        rw [(measurePreserving_sectorPolar hle).measure_preimage
          (hS_meas.prod MeasurableSet.univ).nullMeasurableSet, Measure.prod_prod,
          Measure.restrict_apply hS_meas,
          measure_mono_null Set.inter_subset_left ((Finset.finite_toSet _).measure_zero volume),
          zero_mul]
      rw [Measure.restrict_apply (measurable_sectorPolar (hS_meas.prod MeasurableSet.univ)),
        Set.inter_comm] at hmeas_pre
      exact measure_mono_null hsub hmeas_pre
  · push Not at hα
    rw [sectorOpen_eq_bot_of_nonpos hα,
      sectorOpen_eq_bot_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg ℓ) hα)]
    exact (isCongruentOpenTiling_iff _ _ _).mpr ⟨hℓ, fun _ ↦ AffineIsometryEquiv.refl ℝ Plane2,
      fun _ ↦ by rw [← SetLike.coe_subset_coe, coe_mapOpen]; simp,
      fun _ _ _ ↦ by dsimp only; rw [coe_mapOpen]; simp, by simp⟩

/-- **Congruent sector-to-disk tiling**: for every $\ell \ge 1$, $\ell$ rotated copies of
`sectorOpen (2 * π / ℓ)` tile `unitDiskOpen`. -/
theorem isCongruentOpenTiling_sectorOpen_unitDiskOpen {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    PDE.IsCongruentOpenTiling (sectorOpen (2 * Real.pi / (ℓ : ℝ))) unitDiskOpen ℓ := by
  have hmul : (ℓ : ℝ) * (2 * Real.pi / (ℓ : ℝ)) = 2 * Real.pi :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  obtain ⟨_, g, hsub, hdisj, hnull⟩ :=
    (isCongruentOpenTiling_iff _ _ _).mp (isCongruentOpenTiling_sectorOpen_mul hℓ (le_of_eq hmul))
  rw [hmul] at hsub hnull
  refine (isCongruentOpenTiling_iff _ _ _).mpr ⟨hℓ, g,
    fun i ↦ (hsub i).trans (sectorOpen_le_unitDiskOpen (2 * Real.pi)), hdisj, ?_⟩
  let K : Submodule ℝ Plane2 := LinearMap.ker (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  have hK_ne : K ≠ ⊤ := fun htop ↦ by
    have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ K := by rw [htop]; trivial
    have hz : (EuclideanSpace.proj (1 : Fin 2)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 :=
      LinearMap.mem_ker.mp hmem
    simp at hz
  have hslit_null :
      volume ((unitDiskOpen : Set Plane2) \ (sectorOpen (2 * Real.pi) : Set Plane2)) = 0 :=
    measure_mono_null (fun x ⟨hxD, hxnot⟩ ↦ by
      rw [sectorOpen_two_pi_eq] at hxnot
      have hnot_slit : -planeToComplex x ∉ Complex.slitPlane := fun h ↦ hxnot ⟨hxD, h⟩
      rw [Complex.mem_slitPlane_iff, Complex.neg_im, planeToComplex_im, not_or,
        not_ne_iff] at hnot_slit
      change (EuclideanSpace.proj (1 : Fin 2)) x = 0; change x 1 = 0; linarith [hnot_slit.2])
      (Measure.addHaar_submodule volume K hK_ne)
  exact measure_mono_null (fun x ⟨hxD, hxnot⟩ ↦ by
      by_cases hxS : x ∈ (sectorOpen (2 * Real.pi) : Set Plane2)
      · exact Or.inr ⟨hxS, hxnot⟩
      · exact Or.inl ⟨hxD, hxS⟩)
    (measure_union_null hslit_null hnull)

/-- Positive `[Nontrivial]` witness: the open half-disk `sectorOpen π` is nonempty. -/
theorem sectorOpen_pi_nonempty : (sectorOpen Real.pi : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  nonempty_sectorOpen_iff.mpr Real.pi_pos

/-- Negative `[Nontrivial]` witness: the open half-disk `sectorOpen π` does not tile
`unitDiskOpen` with multiplicity $3$. -/
theorem not_isCongruentOpenTiling_sectorOpen_pi_three :
    ¬ PDE.IsCongruentOpenTiling (sectorOpen Real.pi) unitDiskOpen 3 := by
  intro htil3
  have hfin : volume (unitDiskOpen : Set Plane2) ≠ ⊤ := by
    rw [coe_unitBallOpen]; exact Metric.isBounded_ball.measure_lt_top.ne
  have hvol2 := (isCongruentOpenTiling_sectorOpen_unitDiskOpen (by norm_num : 1 ≤ 2)).volume_real_eq
    hfin
  rw [show 2 * Real.pi / ((2 : ℕ) : ℝ) = Real.pi by norm_num] at hvol2
  have hvol3 := htil3.volume_real_eq hfin
  rw [volume_real_sectorOpen Real.pi_pos.le (by linarith [Real.pi_pos])] at hvol2 hvol3
  norm_num at hvol2 hvol3; linarith [Real.pi_pos]
end RotationsAndTilings
end Papers.arxiv_2203_07696
end
