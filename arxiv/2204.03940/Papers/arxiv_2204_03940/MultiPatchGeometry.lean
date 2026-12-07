module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Tadej Kanduc, Maria Lucia
   Sampoli, Alessandra Sestini, "IgA-BEM for 3D Helmholtz problems on multi-patch domains using
   B-spline tailored numerical integration", arXiv:2204.03940 (v2),
   https://arxiv.org/abs/2204.03940. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03940.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Multi-Patch CAD Geometry, NURBS Patches, and Greville Abscissas

This module formalizes the multi-patch CAD boundary geometry representation, bivariate tensor
product B-spline and rational NURBS surface patches, and Greville and improved Greville
collocation abscissas for 3D Helmholtz IgA-BEM under standard Lean axioms:

1. **Reference square, multi-patch surfaces, and bivariate NURBS patches**: compactness,
   closedness, measurability, open interior, unit Lebesgue area, and boundary Lebesgue/Hausdorff
   nullity of `unitSquare`, multi-patch boundary surfaces `MultiPatchSurface` with pairwise
   disjoint open patches and `μHE[2]`-a.e. disjoint closed patches, bivariate clamped B-spline
   basis `bivBSplineBasis`, NURBS surface parametrization `nurbsPatchMap` with rational quotient
   formula, positive weight sum, partition of unity, convex-hull containment, and explicit curved
   3D rational quadratic NURBS single-patch and two-patch instantiations (`rationalArchPatch`,
   `curvedArchSurface`).
2. **Greville and improved Greville collocation abscissas**: standard Greville abscissas
   `grevilleAbscissa` (including degree-$0$ knot-span midpoints), inward-shifted `improvedGreville`
   abscissas in $(0, 1)$, strict monotonicity, and global injectivity of interior physical
   collocation points across multi-patch surfaces.

## Main declarations

* `Papers.arxiv_2204_03940.MultiPatchSurface`, `Papers.arxiv_2204_03940.bivBSplineBasis`,
  `Papers.arxiv_2204_03940.nurbsPatchMap`, `Papers.arxiv_2204_03940.rationalArchPatch`,
  `Papers.arxiv_2204_03940.curvedArchSurface`
* `Papers.arxiv_2204_03940.grevilleAbscissa`, `Papers.arxiv_2204_03940.improvedGreville`,
  `Papers.arxiv_2204_03940.patchCollocationParam`, `Papers.arxiv_2204_03940.patchCollocationPt`,
  `Papers.arxiv_2204_03940.injective_multiPatchCollocationPt`

## Source correspondence

`Main_rev_all.tex` (`arXiv:2204.03940v2`), Section 3
(, lines 291–339, and Section 5.1 line 708):
* Multi-patch CAD boundary geometry and NURBS (, lines 299–309):
  `MultiPatchSurface`, `bivBSplineBasis`, `nurbsPatchMap`, `nurbsPatchMap_eq_quotient`,
  `nurbsPatchMap_mem_convexHull`, `rationalArchPatch`, `curvedArchSurface`.
* Greville and improved Greville collocation points (, lines 322–339, line 708):
  `grevilleAbscissa`, `improvedGreville`, `patchCollocationParam`, `patchCollocationPt`,
  `injective_multiPatchCollocationPt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03940

open Filter Function InnerProductSpace MeasureTheory ParametricSurface Set WithLp
open scoped ContDiff ENNReal RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

noncomputable section

/-! ### 1. Reference Square, Multi-Patch Surfaces, and Bivariate NURBS Patches -/

private theorem unitSquare_eq_preimage_pi :
    unitSquare = (@ofLp 2 (Fin 2 → ℝ)) ⁻¹' (Set.pi univ fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) := by
  ext p; simp only [mem_unitSquare_iff, mem_preimage, mem_univ_pi, Fin.forall_fin_two]

/-- Compactness of the reference parametric square $D = [0, 1]^2$. -/
theorem isCompact_unitSquare : IsCompact unitSquare := by
  rw [unitSquare_eq_preimage_pi]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- Closedness of the reference parametric square $D = [0, 1]^2$. -/
theorem isClosed_unitSquare : IsClosed unitSquare := isCompact_unitSquare.isClosed

/-- Measurability of the reference parametric square $D = [0, 1]^2$. -/
theorem measurableSet_unitSquare : MeasurableSet unitSquare := isClosed_unitSquare.measurableSet

/-- Characterization of the open interior $(0, 1)^2$ of `unitSquare`. -/
theorem interior_unitSquare :
    interior unitSquare = {p : ℝ² | p 0 ∈ Ioo (0 : ℝ) 1 ∧ p 1 ∈ Ioo (0 : ℝ) 1} := by
  have heq : unitSquare = (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph ⁻¹'
      (Set.pi univ fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) := unitSquare_eq_preimage_pi
  rw [heq, ← Homeomorph.preimage_interior, interior_pi_set finite_univ]
  ext p; simp [Fin.forall_fin_two, interior_Icc]

@[simp]
theorem mem_interior_unitSquare_iff (p : ℝ²) :
    p ∈ interior unitSquare ↔ p 0 ∈ Ioo (0 : ℝ) 1 ∧ p 1 ∈ Ioo (0 : ℝ) 1 := by
  rw [interior_unitSquare]; rfl

/-- Two-dimensional Lebesgue volume of `unitSquare` equals `1`. -/
theorem volume_unitSquare : volume unitSquare = 1 := by
  rw [unitSquare_eq_preimage_pi, (PiLp.volume_preserving_ofLp (ι := Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Icc]

/-- The boundary $\partial([0, 1]^2)$ has two-dimensional Lebesgue measure zero. -/
theorem volume_frontier_unitSquare : volume (frontier unitSquare) = 0 := by
  have hint : interior unitSquare =
      (@ofLp 2 (Fin 2 → ℝ)) ⁻¹' (Set.pi univ fun _ : Fin 2 ↦ Ioo (0 : ℝ) 1) := by
    ext p; simp only [mem_interior_unitSquare_iff, mem_preimage, mem_univ_pi, Fin.forall_fin_two]
  have hvol_int : volume (interior unitSquare) = 1 := by
    rw [hint, (PiLp.volume_preserving_ofLp (ι := Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
    simp
  rw [frontier, isClosed_unitSquare.closure_eq,
    measure_sdiff interior_subset isOpen_interior.nullMeasurableSet (by simp [hvol_int]),
    volume_unitSquare, hvol_int, tsub_self]

/-- Pointwise differentiability on `unitSquare` of any `IsRegularPatch` map. -/
theorem differentiableAt_of_isRegularPatch {F : ℝ² → ℝ³} (hF : IsRegularPatch F) :
    ∀ ξ ∈ unitSquare, DifferentiableAt ℝ F ξ := fun ξ hξ ↦
  (((isRegularPatch_iff F).mp hF).1 ξ hξ).differentiableAt (by decide)

/-- Nonvanishing of `surfaceAreaElement` on `unitSquare` for any `IsRegularPatch` map. -/
theorem surfaceAreaElement_ne_zero_of_isRegularPatch {F : ℝ² → ℝ³} (hF : IsRegularPatch F) :
    ∀ ξ ∈ unitSquare, surfaceAreaElement F ξ ≠ 0 := fun ξ hξ ↦
  (surfaceAreaElement_ne_zero_iff F ξ).mpr (((isRegularPatch_iff F).mp hF).2.1 ξ hξ)

/-- Inclusion of `frontier unitSquare` inside `unitSquare`. -/
theorem frontier_unitSquare_subset : frontier unitSquare ⊆ unitSquare := by
  rw [frontier, isClosed_unitSquare.closure_eq]; exact sdiff_subset

/-- For any regular patch $\mathbf{F}$, the boundary image $\mathbf{F}(\partial([0, 1]^2))$ has
$2$-dimensional Hausdorff measure zero. -/
theorem measure_image_frontier_unitSquare_eq_zero {F : ℝ² → ℝ³} (hF : IsRegularPatch F) :
    μHE[2] (F '' frontier unitSquare) = 0 := by
  have hsub := frontier_unitSquare_subset
  rw [euclideanHausdorffMeasure_image_eq_lintegral_surfaceAreaElement
    isClosed_frontier.measurableSet
    (fun ξ hξ ↦ differentiableAt_of_isRegularPatch hF ξ (hsub hξ))
    (fun ξ hξ ↦ surfaceAreaElement_ne_zero_of_isRegularPatch hF ξ (hsub hξ))
    (InjOn.mono hsub ((isRegularPatch_iff F).mp hF).2.2)]
  simp [Measure.restrict_eq_zero.mpr volume_frontier_unitSquare]

/-- The open patch image $\mathbf{F}((0, 1)^2)$ agrees `μHE[2]`-almost everywhere with the closed
patch image $\mathbf{F}([0, 1]^2)$. -/
theorem ae_eq_image_interior_unitSquare {F : ℝ² → ℝ³} (hF : IsRegularPatch F) :
    (F '' interior unitSquare : Set ℝ³) =ᵐ[μHE[2]] F '' unitSquare := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null ?_ measure_empty,
    measure_mono_null ?_ (measure_image_frontier_unitSquare_eq_zero hF)⟩
  · rintro _ ⟨hx, hnot⟩; exact absurd (image_mono interior_subset hx) hnot
  · rintro _ ⟨⟨t, ht, rfl⟩, hnot⟩
    exact ⟨t, ⟨isClosed_unitSquare.closure_eq.symm ▸ ht, fun hi ↦ hnot ⟨t, hi, rfl⟩⟩, rfl⟩

/-- A multi-patch boundary surface in $\mathbb{R}^3$ formed by $M$ regular $C^2$ injective patches
$\mathbf{F}^{(\ell)} : [0, 1]^2 \to \mathbb{R}^3$ whose open interiors
$\Gamma^{(\ell)} = \mathbf{F}^{(\ell)}((0, 1)^2)$ are disjoint from all other closed patches
$\overline{\Gamma}^{(k)} = \mathbf{F}^{(k)}([0, 1]^2)$ for $\ell \ne k$. -/
@[ext]
structure MultiPatchSurface (M : ℕ) where
  /-- Patch parametrizations $\mathbf{F}^{(\ell)} : \mathbb{R}^2 \to \mathbb{R}^3$. -/
  patch : Fin M → ℝ² → ℝ³
  /-- Every patch map is $C^2$, regular, and injective on $D = [0, 1]^2$. -/
  regular : ∀ ℓ, IsRegularPatch (patch ℓ)
  /-- Open patch interiors do not meet other closed patches. -/
  disjoint_interior_closed :
    ∀ ⦃ℓ k : Fin M⦄, ℓ ≠ k → Disjoint (patch ℓ '' interior unitSquare) (patch k '' unitSquare)

/-- Open patch $\Gamma^{(\ell)} = \mathbf{F}^{(\ell)}((0, 1)^2)$. -/
def MultiPatchSurface.openPatch {M : ℕ} (S : MultiPatchSurface M) (ℓ : Fin M) : Set ℝ³ :=
  S.patch ℓ '' interior unitSquare

theorem MultiPatchSurface.openPatch_def {M : ℕ} (S : MultiPatchSurface M) (ℓ : Fin M) :
    S.openPatch ℓ = S.patch ℓ '' interior unitSquare := by rfl

/-- Closed patch $\overline{\Gamma}^{(\ell)} = \mathbf{F}^{(\ell)}([0, 1]^2)$. -/
def MultiPatchSurface.closedPatch {M : ℕ} (S : MultiPatchSurface M) (ℓ : Fin M) : Set ℝ³ :=
  S.patch ℓ '' unitSquare

theorem MultiPatchSurface.closedPatch_def {M : ℕ} (S : MultiPatchSurface M) (ℓ : Fin M) :
    S.closedPatch ℓ = S.patch ℓ '' unitSquare := by rfl

/-- Full multi-patch boundary surface $\Gamma = \bigcup_{\ell=1}^M \overline{\Gamma}^{(\ell)}$. -/
def MultiPatchSurface.carrier {M : ℕ} (S : MultiPatchSurface M) : Set ℝ³ := ⋃ ℓ, S.closedPatch ℓ

theorem MultiPatchSurface.carrier_def {M : ℕ} (S : MultiPatchSurface M) :
    S.carrier = ⋃ ℓ, S.closedPatch ℓ := by rfl

theorem MultiPatchSurface.carrier_eq_iUnion_patch {M : ℕ} (S : MultiPatchSurface M) :
    S.carrier = ⋃ ℓ, S.patch ℓ '' unitSquare := by simp only [carrier_def, closedPatch_def]

/-- Open patches $\Gamma^{(\ell)}$ are pairwise disjoint. -/
theorem MultiPatchSurface.pairwise_disjoint_openPatch {M : ℕ} (S : MultiPatchSurface M) :
    Pairwise (Disjoint on S.openPatch) :=
  fun _ _ hne ↦ (S.disjoint_interior_closed hne).mono_right (image_mono interior_subset)

/-- Any intersection between distinct closed patches lies in both boundary frontier images. -/
theorem MultiPatchSurface.inter_closedPatch_subset_frontier {M : ℕ} (S : MultiPatchSurface M)
    {ℓ k : Fin M} (hne : ℓ ≠ k) :
    S.closedPatch ℓ ∩ S.closedPatch k ⊆
      S.patch ℓ '' frontier unitSquare ∩ S.patch k '' frontier unitSquare := by
  rintro x ⟨⟨t₁, ht₁, rfl⟩, hx₂⟩
  have ht₁_fr : t₁ ∈ frontier unitSquare :=
    ⟨isClosed_unitSquare.closure_eq.symm ▸ ht₁, fun hint ↦
      Set.disjoint_left.mp (S.disjoint_interior_closed hne) (mem_image_of_mem _ hint) hx₂⟩
  obtain ⟨t₂, ht₂, hxeq⟩ := hx₂
  have ht₂_fr : t₂ ∈ frontier unitSquare :=
    ⟨isClosed_unitSquare.closure_eq.symm ▸ ht₂, fun hint ↦
      Set.disjoint_left.mp (S.disjoint_interior_closed hne.symm) (mem_image_of_mem _ hint)
        (hxeq ▸ mem_image_of_mem _ ht₁)⟩
  exact ⟨mem_image_of_mem _ ht₁_fr, hxeq ▸ mem_image_of_mem _ ht₂_fr⟩

/-- Closed patches of a `MultiPatchSurface` are pairwise `μHE[2]`-almost-everywhere disjoint. -/
theorem MultiPatchSurface.aeDisjoint_closedPatch {M : ℕ} (S : MultiPatchSurface M) :
    Pairwise (AEDisjoint (μHE[2] : Measure ℝ³) on S.closedPatch) := fun ℓ _ hne ↦
  measure_mono_null ((S.inter_closedPatch_subset_frontier hne).trans inter_subset_left)
    (measure_image_frontier_unitSquare_eq_zero (S.regular ℓ))

/-- Bivariate clamped tensor-product B-spline basis function $\hat{B}_{\mathbf{i}, \mathbf{d}}$ on
$\mathbb{R}^2$ from univariate clamped knot sequences $k_1, k_2$ of bi-degree $(d_1, d_2)$. -/
def bivBSplineBasis (k₁ k₂ : ℕ → ℝ) (d₁ d₂ n₁ n₂ : ℕ)
    (i : Fin (n₁ + 1) × Fin (n₂ + 1)) (t : ℝ²) : ℝ :=
  BSpline.tensorBasis (fun i₁ x₁ ↦ BSpline.clampedBasis k₁ d₁ n₁ i₁.val x₁)
    (fun i₂ x₂ ↦ BSpline.clampedBasis k₂ d₂ n₂ i₂.val x₂) i (t 0, t 1)

theorem bivBSplineBasis_def (k₁ k₂ : ℕ → ℝ) (d₁ d₂ n₁ n₂ : ℕ) :
    bivBSplineBasis k₁ k₂ d₁ d₂ n₁ n₂ = fun i t ↦
      BSpline.tensorBasis (fun i₁ x₁ ↦ BSpline.clampedBasis k₁ d₁ n₁ i₁.val x₁)
        (fun i₂ x₂ ↦ BSpline.clampedBasis k₂ d₂ n₂ i₂.val x₂) i (t 0, t 1) := by rfl

@[simp]
theorem bivBSplineBasis_apply (k₁ k₂ : ℕ → ℝ) (d₁ d₂ n₁ n₂ : ℕ)
    (i : Fin (n₁ + 1) × Fin (n₂ + 1)) (t : ℝ²) :
    bivBSplineBasis k₁ k₂ d₁ d₂ n₁ n₂ i t =
      BSpline.clampedBasis k₁ d₁ n₁ i.1.val (t 0) *
        BSpline.clampedBasis k₂ d₂ n₂ i.2.val (t 1) := by rfl

/-- Global nonnegativity of `bivBSplineBasis` on monotone knot vectors. -/
theorem bivBSplineBasis_nonneg {k₁ k₂ : ℕ → ℝ} (hk₁ : Monotone k₁) (hk₂ : Monotone k₂)
    (d₁ d₂ n₁ n₂ : ℕ) (i : Fin (n₁ + 1) × Fin (n₂ + 1)) (t : ℝ²) :
    0 ≤ bivBSplineBasis k₁ k₂ d₁ d₂ n₁ n₂ i t :=
  BSpline.tensorBasis_nonneg (fun i₁ ↦ BSpline.clampedBasis_nonneg hk₁ d₁ n₁ i₁.val (t 0))
    (fun i₂ ↦ BSpline.clampedBasis_nonneg hk₂ d₂ n₂ i₂.val (t 1)) i

/-- Global upper bound `bivBSplineBasis ≤ 1` on monotone knot vectors. -/
theorem bivBSplineBasis_le_one {k₁ k₂ : ℕ → ℝ} (hk₁ : Monotone k₁) (hk₂ : Monotone k₂)
    (d₁ d₂ n₁ n₂ : ℕ) (i : Fin (n₁ + 1) × Fin (n₂ + 1)) (t : ℝ²) :
    bivBSplineBasis k₁ k₂ d₁ d₂ n₁ n₂ i t ≤ 1 :=
  BSpline.tensorBasis_le_one (fun i₁ ↦ BSpline.clampedBasis_le_one hk₁ d₁ n₁ i₁.val (t 0))
    (fun i₂ ↦ BSpline.clampedBasis_nonneg hk₂ d₂ n₂ i₂.val (t 1))
    (fun i₂ ↦ BSpline.clampedBasis_le_one hk₂ d₂ n₂ i₂.val (t 1)) i

/-- Partition of unity for `bivBSplineBasis` on `unitSquare` when $k_1, k_2$ are monotone knot
vectors clamped at $0$ and $1$. -/
theorem sum_bivBSplineBasis_eq_one {k₁ k₂ : ℕ → ℝ} {d₁ d₂ n₁ n₂ : ℕ}
    (hk₁ : Monotone k₁) (hk₂ : Monotone k₂) (hd₁ : d₁ ≤ n₁) (hd₂ : d₂ ≤ n₂)
    (hk₁0 : k₁ d₁ = 0) (hk₁1 : k₁ (n₁ + 1) = 1) (hk₂0 : k₂ d₂ = 0) (hk₂1 : k₂ (n₂ + 1) = 1)
    {t : ℝ²} (ht : t ∈ unitSquare) :
    ∑ i : Fin (n₁ + 1) × Fin (n₂ + 1), bivBSplineBasis k₁ k₂ d₁ d₂ n₁ n₂ i t = 1 := by
  rw [mem_unitSquare_iff] at ht
  exact BSpline.sum_tensorBasis_eq_one
    (BSpline.sum_clampedBasis_fin_eq_one hk₁ hd₁ (by linarith) (by simpa [hk₁0, hk₁1] using ht.1))
    (BSpline.sum_clampedBasis_fin_eq_one hk₂ hd₂ (by linarith) (by simpa [hk₂0, hk₂1] using ht.2))

/-- Bivariate NURBS surface parametrization $\mathbf{F}(\mathbf{t})$ in $\mathbb{R}^3$ with control
net $\mathbf{Q}$ and weights $w$. -/
def nurbsPatchMap (k₁ k₂ : ℕ → ℝ) (d₁ d₂ n₁ n₂ : ℕ)
    (w : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) (Q : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ³) (t : ℝ²) : ℝ³ :=
  NURBS.point w (fun i ↦ bivBSplineBasis k₁ k₂ d₁ d₂ n₁ n₂ i t) Q

theorem nurbsPatchMap_def (k₁ k₂ : ℕ → ℝ) (d₁ d₂ n₁ n₂ : ℕ)
    (w : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) (Q : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ³) :
    nurbsPatchMap k₁ k₂ d₁ d₂ n₁ n₂ w Q =
      fun t ↦ NURBS.point w (fun i ↦ bivBSplineBasis k₁ k₂ d₁ d₂ n₁ n₂ i t) Q := by rfl

@[simp]
theorem nurbsPatchMap_apply (k₁ k₂ : ℕ → ℝ) (d₁ d₂ n₁ n₂ : ℕ)
    (w : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) (Q : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ³) (t : ℝ²) :
    nurbsPatchMap k₁ k₂ d₁ d₂ n₁ n₂ w Q t =
      NURBS.point w (fun i ↦ bivBSplineBasis k₁ k₂ d₁ d₂ n₁ n₂ i t) Q := by rfl

/-- Explicit rational quotient representation of `nurbsPatchMap` as weighted control-point sum
divided by the scalar weight denominator. -/
theorem nurbsPatchMap_eq_quotient (k₁ k₂ : ℕ → ℝ) (d₁ d₂ n₁ n₂ : ℕ)
    (w : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ) (Q : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ³) (t : ℝ²) :
    nurbsPatchMap k₁ k₂ d₁ d₂ n₁ n₂ w Q t =
      (∑ i, w i * bivBSplineBasis k₁ k₂ d₁ d₂ n₁ n₂ i t)⁻¹ •
        ∑ i, (w i * bivBSplineBasis k₁ k₂ d₁ d₂ n₁ n₂ i t) • Q i := by
  rw [nurbsPatchMap_apply, NURBS.point_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [NURBS.basis_apply, NURBS.weightSum_def, div_eq_inv_mul, smul_smul]

/-- Strict positivity of the NURBS denominator on `unitSquare` for positive weights and monotone
clamped knot vectors on $[0, 1]$. -/
theorem nurbsPatchMap_weightSum_pos {k₁ k₂ : ℕ → ℝ} {d₁ d₂ n₁ n₂ : ℕ}
    {w : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ} (hw : ∀ i, 0 < w i)
    (hk₁ : Monotone k₁) (hk₂ : Monotone k₂) (hd₁ : d₁ ≤ n₁) (hd₂ : d₂ ≤ n₂)
    (hk₁0 : k₁ d₁ = 0) (hk₁1 : k₁ (n₁ + 1) = 1) (hk₂0 : k₂ d₂ = 0) (hk₂1 : k₂ (n₂ + 1) = 1)
    {t : ℝ²} (ht : t ∈ unitSquare) :
    0 < NURBS.weightSum w (fun i ↦ bivBSplineBasis k₁ k₂ d₁ d₂ n₁ n₂ i t) :=
  NURBS.weightSum_pos_of_sum_eq_one hw (bivBSplineBasis_nonneg hk₁ hk₂ d₁ d₂ n₁ n₂ · t)
    (sum_bivBSplineBasis_eq_one hk₁ hk₂ hd₁ hd₂ hk₁0 hk₁1 hk₂0 hk₂1 ht)

/-- Partition of unity for the rational NURBS basis functions on `unitSquare`. -/
theorem nurbsPatchMap_sum_basis_eq_one {k₁ k₂ : ℕ → ℝ} {d₁ d₂ n₁ n₂ : ℕ}
    {w : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ} (hw : ∀ i, 0 < w i)
    (hk₁ : Monotone k₁) (hk₂ : Monotone k₂) (hd₁ : d₁ ≤ n₁) (hd₂ : d₂ ≤ n₂)
    (hk₁0 : k₁ d₁ = 0) (hk₁1 : k₁ (n₁ + 1) = 1) (hk₂0 : k₂ d₂ = 0) (hk₂1 : k₂ (n₂ + 1) = 1)
    {t : ℝ²} (ht : t ∈ unitSquare) :
    ∑ i, NURBS.basis w (fun j ↦ bivBSplineBasis k₁ k₂ d₁ d₂ n₁ n₂ j t) i = 1 :=
  NURBS.sum_basis_eq_one hw (bivBSplineBasis_nonneg hk₁ hk₂ d₁ d₂ n₁ n₂ · t)
    (sum_bivBSplineBasis_eq_one hk₁ hk₂ hd₁ hd₂ hk₁0 hk₁1 hk₂0 hk₂1 ht)

/-- Convex-hull containment of `nurbsPatchMap` on `unitSquare` within the control net `Q`. -/
theorem nurbsPatchMap_mem_convexHull {k₁ k₂ : ℕ → ℝ} {d₁ d₂ n₁ n₂ : ℕ}
    {w : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ} (hw : ∀ i, 0 < w i)
    (hk₁ : Monotone k₁) (hk₂ : Monotone k₂) (hd₁ : d₁ ≤ n₁) (hd₂ : d₂ ≤ n₂)
    (hk₁0 : k₁ d₁ = 0) (hk₁1 : k₁ (n₁ + 1) = 1) (hk₂0 : k₂ d₂ = 0) (hk₂1 : k₂ (n₂ + 1) = 1)
    (Q : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ³) {t : ℝ²} (ht : t ∈ unitSquare) :
    nurbsPatchMap k₁ k₂ d₁ d₂ n₁ n₂ w Q t ∈ convexHull ℝ (Set.range Q) :=
  NURBS.point_mem_convexHull (fun i ↦ (hw i).le)
    (bivBSplineBasis_nonneg hk₁ hk₂ d₁ d₂ n₁ n₂ · t)
    (ne_of_gt (nurbsPatchMap_weightSum_pos hw hk₁ hk₂ hd₁ hd₂ hk₁0 hk₁1 hk₂0 hk₂1 ht)) Q

/-- Smooth curved 3D rational quadratic-linear arch parametrization
$\mathbf{F}(u, v) = ((1 - u)/(u^2 - u + 1),\, v,\, u/(u^2 - u + 1))$. -/
def rationalArchPatch (t : ℝ²) : ℝ³ :=
  toLp 2 ![(1 - t 0) / (t 0 ^ 2 - t 0 + 1), t 1, t 0 / (t 0 ^ 2 - t 0 + 1)]

theorem rationalArchPatch_def (t : ℝ²) :
    rationalArchPatch t =
      toLp 2 ![(1 - t 0) / (t 0 ^ 2 - t 0 + 1), t 1, t 0 / (t 0 ^ 2 - t 0 + 1)] := by rfl

/-- Non-constant positive NURBS weights $(1, 1/2, 1)$ for `rationalArchPatch`. -/
def rationalArchWeights (i : Fin 3 × Fin 2) : ℝ := ![1, 1 / 2, 1] i.1

/-- Control net in $\mathbb{R}^3$ for `rationalArchPatch`. -/
def rationalArchControlPts (i : Fin 3 × Fin 2) : ℝ³ :=
  toLp 2 ![![1, 1, 0] i.1, (i.2.val : ℝ), ![0, 1, 1] i.1]

private theorem arch_denom_pos (u : ℝ) : 0 < u ^ 2 - u + 1 := by nlinarith [sq_nonneg (u - 1 / 2)]

/-- Bernstein polynomial evaluation of quadratic clamped B-splines on $[0, 1]$. -/
theorem clampedBasis_quad_uniform_eval {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    let k := BSpline.clampedUniformKnot 2 2 0 1
    BSpline.clampedBasis k 2 2 0 x = (1 - x) ^ 2 ∧
      BSpline.clampedBasis k 2 2 1 x = 2 * x * (1 - x) ∧
      BSpline.clampedBasis k 2 2 2 x = x ^ 2 := by
  intro k
  have hk0 : k 0 = 0 := BSpline.clampedUniformKnot_of_le 2 2 0 1 (by decide)
  have hk1 : k 1 = 0 := BSpline.clampedUniformKnot_of_le 2 2 0 1 (by decide)
  have hk2 : k 2 = 0 := BSpline.clampedUniformKnot_of_le 2 2 0 1 (by decide)
  have hk3 : k 3 = 1 := BSpline.clampedUniformKnot_of_ge (by decide) 0 1 (by decide)
  have hk4 : k 4 = 1 := BSpline.clampedUniformKnot_of_ge (by decide) 0 1 (by decide)
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hcb (i : ℕ) : BSpline.clampedBasis k 2 2 i 1 = if i = 2 then 1 else 0 :=
      hk3 ▸ BSpline.clampedBasis_right (by linarith : k 2 < k 3) i
    simp [hcb]
  · have hlt3 : x < k 3 := by linarith
    have hb00 : BSpline.basis k 0 0 x = 0 := by simp [hk0, hk1]
    have hb01 : BSpline.basis k 0 1 x = 0 := by simp [hk1, hk2]
    have hb02 : BSpline.basis k 0 2 x = 1 := by simp [hk2, hk3, hx.1, hlt]
    have hb03 : BSpline.basis k 0 3 x = 0 := by simp [hk3, hk4]
    have hb10 : BSpline.basis k 1 0 x = 0 := by rw [BSpline.basis_succ_apply, hb00, hb01]; simp
    have hb11 : BSpline.basis k 1 1 x = 1 - x := by
      rw [BSpline.basis_succ_apply, hb01, hb02, hk1, hk2, hk3]; norm_num
    have hb12 : BSpline.basis k 1 2 x = x := by
      rw [BSpline.basis_succ_apply, hb02, hb03, hk2, hk3, hk4]; norm_num
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [BSpline.clampedBasis_eq_basis_of_lt _ _ _ _ hlt3, BSpline.basis_succ_apply]
    · rw [hb10, hb11, hk0, hk1, hk3]; norm_num; ring
    · rw [hb11, hb12, hk1, hk2, hk3, hk4]; norm_num; ring
    · rw [hb12, BSpline.basis_eq_zero_of_lt
        (BSpline.monotone_clampedUniformKnot 2 2 zero_le_one) hlt3, hk2, hk4]; norm_num; ring

/-- Hat-basis evaluation of linear clamped B-splines on $[0, 1]$. -/
theorem clampedBasis_lin_uniform_eval {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    let k := BSpline.clampedUniformKnot 1 1 0 1
    BSpline.clampedBasis k 1 1 0 y = 1 - y ∧ BSpline.clampedBasis k 1 1 1 y = y := by
  intro k
  have hk0 : k 0 = 0 := BSpline.clampedUniformKnot_of_le 1 1 0 1 (by decide)
  have hk1 : k 1 = 0 := BSpline.clampedUniformKnot_of_le 1 1 0 1 (by decide)
  have hk2 : k 2 = 1 := BSpline.clampedUniformKnot_of_ge (by decide) 0 1 (by decide)
  have hk3 : k 3 = 1 := BSpline.clampedUniformKnot_of_ge (by decide) 0 1 (by decide)
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · have hcb (i : ℕ) : BSpline.clampedBasis k 1 1 i 1 = if i = 1 then 1 else 0 :=
      hk2 ▸ BSpline.clampedBasis_right (by linarith : k 1 < k 2) i
    simp [hcb]
  · have hlt2 : y < k 2 := by linarith
    have hb00 : BSpline.basis k 0 0 y = 0 := by simp [hk0, hk1]
    have hb01 : BSpline.basis k 0 1 y = 1 := by simp [hk1, hk2, hy.1, hlt]
    have hb02 : BSpline.basis k 0 2 y = 0 := by simp [hk2, hk3]
    refine ⟨?_, ?_⟩ <;>
      rw [BSpline.clampedBasis_eq_basis_of_lt _ _ _ _ hlt2, BSpline.basis_succ_apply]
    · rw [hb00, hb01, hk0, hk1, hk2]; norm_num
    · rw [hb01, hb02, hk1, hk2, hk3]; norm_num

/-- On $D = [0, 1]^2$, `rationalArchPatch` coincides identically with `nurbsPatchMap` of bi-degree
$(2, 1)$ over `BSpline.clampedUniformKnot`. -/
theorem rationalArchPatch_eq_nurbsPatchMap {t : ℝ²} (ht : t ∈ unitSquare) :
    rationalArchPatch t =
      nurbsPatchMap (BSpline.clampedUniformKnot 2 2 0 1) (BSpline.clampedUniformKnot 1 1 0 1)
        2 1 2 1 rationalArchWeights rationalArchControlPts t := by
  rw [mem_unitSquare_iff] at ht
  obtain ⟨hq0, hq1, hq2⟩ := clampedBasis_quad_uniform_eval ht.1
  obtain ⟨hl0, hl1⟩ := clampedBasis_lin_uniform_eval ht.2
  have hd : t 0 ^ 2 - t 0 + 1 ≠ 0 := ne_of_gt (arch_denom_pos (t 0))
  have hden : ∑ i, rationalArchWeights i * bivBSplineBasis (BSpline.clampedUniformKnot 2 2 0 1)
      (BSpline.clampedUniformKnot 1 1 0 1) 2 1 2 1 i t = t 0 ^ 2 - t 0 + 1 := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, rationalArchWeights,
      hq0, hq1, hq2, hl0, hl1]; ring
  have hnum : ∑ i, (rationalArchWeights i * bivBSplineBasis (BSpline.clampedUniformKnot 2 2 0 1)
      (BSpline.clampedUniformKnot 1 1 0 1) 2 1 2 1 i t) • rationalArchControlPts i =
      toLp 2 ![1 - t 0, (t 0 ^ 2 - t 0 + 1) * t 1, t 0] := by
    ext m; fin_cases m <;> (simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      rationalArchWeights, rationalArchControlPts, hq0, hq1, hq2, hl0, hl1]; ring)
  rw [nurbsPatchMap_eq_quotient, hden, hnum, rationalArchPatch_def]
  ext m; fin_cases m <;> simp [div_eq_inv_mul, inv_mul_cancel_left₀ hd]

private theorem hasFDerivAt_coord (i : Fin 2) (p : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ q i) (EuclideanSpace.proj (𝕜 := ℝ) i : ℝ² →L[ℝ] ℝ) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : ℝ² →L[ℝ] ℝ).hasFDerivAt

private theorem contDiff_rationalArchPatch : ContDiff ℝ 2 rationalArchPatch := by
  have hc0 : ContDiff ℝ 2 (fun t : ℝ² ↦ t 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0 : ℝ² →L[ℝ] ℝ).contDiff
  have hc1 : ContDiff ℝ 2 (fun t : ℝ² ↦ t 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1 : ℝ² →L[ℝ] ℝ).contDiff
  have hden : ContDiff ℝ 2 (fun t : ℝ² ↦ t 0 ^ 2 - t 0 + 1) :=
    ((hc0.pow 2).sub hc0).add contDiff_const
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun m ↦ ?_)
  fin_cases m
  · exact (contDiff_const.sub hc0).div hden fun t ↦ ne_of_gt (arch_denom_pos (t 0))
  · exact hc1
  · exact hc0.div hden fun t ↦ ne_of_gt (arch_denom_pos (t 0))

private theorem paramTangent_rationalArchPatch (p : ℝ²) :
    paramTangent rationalArchPatch p 0 =
      toLp 2 ![(p 0 ^ 2 - 2 * p 0) / (p 0 ^ 2 - p 0 + 1) ^ 2, 0,
        (1 - p 0 ^ 2) / (p 0 ^ 2 - p 0 + 1) ^ 2] ∧
    paramTangent rationalArchPatch p 1 = toLp 2 ![0, 1, 0] := by
  let pr0 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let pr1 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  let u := p 0
  have hd : u ^ 2 - u + 1 ≠ 0 := ne_of_gt (arch_denom_pos u)
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - x + 1) (2 * u - 1) u :=
    (((hasDerivAt_pow 2 u).sub (hasDerivAt_id u)).add_const (1 : ℝ)).congr_deriv (by simp)
  have hn0 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by norm_num)
  have hdiv0 : HasDerivAt (fun x : ℝ ↦ (1 - x) / (x ^ 2 - x + 1))
      ((u ^ 2 - 2 * u) / (u ^ 2 - u + 1) ^ 2) u := (hn0.div hd1 hd).congr_deriv (by ring)
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
  have hdiv2 : HasDerivAt (fun x : ℝ ↦ x / (x ^ 2 - x + 1))
      ((1 - u ^ 2) / (u ^ 2 - u + 1) ^ 2) u := (hid.div hd1 hd).congr_deriv (by ring)
  have hpi : HasFDerivAt
      (fun q : ℝ² ↦ ![(1 - q 0) / (q 0 ^ 2 - q 0 + 1), q 1, q 0 / (q 0 ^ 2 - q 0 + 1)])
      (ContinuousLinearMap.pi ![((u ^ 2 - 2 * u) / (u ^ 2 - u + 1) ^ 2) • pr0, pr1,
        ((1 - u ^ 2) / (u ^ 2 - u + 1) ^ 2) • pr0]) p :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact hdiv0.comp_hasFDerivAt p (hasFDerivAt_coord 0 p)
      · exact hasFDerivAt_coord 1 p
      · exact hdiv2.comp_hasFDerivAt p (hasFDerivAt_coord 0 p)
  have hall : HasFDerivAt rationalArchPatch
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![((u ^ 2 - 2 * u) / (u ^ 2 - u + 1) ^ 2) • pr0, pr1,
          ((1 - u ^ 2) / (u ^ 2 - u + 1) ^ 2) • pr0])) p :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.hasFDerivAt.comp p
      hpi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by ext i; fin_cases i <;> rfl)
  refine ⟨?_, ?_⟩ <;> (
    rw [paramTangent_def, hall.fderiv]
    ext k; fin_cases k <;> simp [pr0, pr1, u, EuclideanSpace.single])

/-- `rationalArchPatch` is a regular $C^2$ injective surface patch on `unitSquare`. -/
theorem isRegularPatch_rationalArchPatch : IsRegularPatch rationalArchPatch := by
  rw [isRegularPatch_iff]
  refine ⟨fun _ _ ↦ contDiff_rationalArchPatch.contDiffAt, fun p _ hnc ↦ ?_, fun p _ q _ hpq ↦ ?_⟩
  · obtain ⟨ht0, ht1⟩ := paramTangent_rationalArchPatch p
    rw [normalCross_def, ht0, ht1] at hnc
    have h0 : (1 - p 0 ^ 2) / (p 0 ^ 2 - p 0 + 1) ^ 2 = 0 := by
      simpa [cross_apply] using congrArg (fun v : ℝ³ ↦ v 0) hnc
    have h2 : (p 0 ^ 2 - 2 * p 0) / (p 0 ^ 2 - p 0 + 1) ^ 2 = 0 := by
      simpa [cross_apply] using congrArg (fun v : ℝ³ ↦ v 2) hnc
    have hd2 : (p 0 ^ 2 - p 0 + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (arch_denom_pos (p 0)))
    nlinarith [(div_eq_zero_iff.mp h0).resolve_right hd2, (div_eq_zero_iff.mp h2).resolve_right hd2]
  · have hv : p 1 = q 1 := congrArg (fun v : ℝ³ ↦ v 1) hpq
    have hx : (1 - p 0) / (p 0 ^ 2 - p 0 + 1) = (1 - q 0) / (q 0 ^ 2 - q 0 + 1) :=
      congrArg (fun v : ℝ³ ↦ v 0) hpq
    have hz : p 0 / (p 0 ^ 2 - p 0 + 1) = q 0 / (q 0 ^ 2 - q 0 + 1) :=
      congrArg (fun v : ℝ³ ↦ v 2) hpq
    have hsum : (p 0 ^ 2 - p 0 + 1)⁻¹ = (q 0 ^ 2 - q 0 + 1)⁻¹ := calc
      (p 0 ^ 2 - p 0 + 1)⁻¹ = (1 - p 0) / (p 0 ^ 2 - p 0 + 1) + p 0 / (p 0 ^ 2 - p 0 + 1) := by
        rw [← add_div, sub_add_cancel, one_div]
      _ = (1 - q 0) / (q 0 ^ 2 - q 0 + 1) + q 0 / (q 0 ^ 2 - q 0 + 1) := by rw [hx, hz]
      _ = (q 0 ^ 2 - q 0 + 1)⁻¹ := by rw [← add_div, sub_add_cancel, one_div]
    have hu : p 0 = q 0 := by
      rw [inv_inj.mp hsum] at hz
      exact (div_left_inj₀ (ne_of_gt (arch_denom_pos (q 0)))).mp hz
    ext i; fin_cases i <;> assumption

/-- `rationalArchPatch` has nonzero second fundamental form coefficient $L(0) = 2 \ne 0$, confirming
strict extrinsic curvature in $\mathbb{R}^3$. -/
theorem coeffL_rationalArchPatch_zero : coeffL rationalArchPatch 0 = 2 := by
  let pr0 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have ht0_fun : (fun q : ℝ² ↦ paramTangent rationalArchPatch q 0) =
      fun q : ℝ² ↦ toLp 2 ![(q 0 ^ 2 - 2 * q 0) / (q 0 ^ 2 - q 0 + 1) ^ 2, 0,
        (1 - q 0 ^ 2) / (q 0 ^ 2 - q 0 + 1) ^ 2] :=
    funext fun q ↦ (paramTangent_rationalArchPatch q).1
  obtain ⟨ht0, ht1⟩ := paramTangent_rationalArchPatch 0
  have hnc : normalCross rationalArchPatch 0 = toLp 2 ![-1, 0, 0] := by
    rw [normalCross_def, ht0, ht1]; ext k; fin_cases k <;> simp [cross_apply]
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - x + 1) (-1) 0 :=
    (((hasDerivAt_pow 2 (0 : ℝ)).sub (hasDerivAt_id 0)).add_const (1 : ℝ)).congr_deriv (by simp)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - x + 1) ^ 2) (-2) 0 :=
    (hd1.pow 2).congr_deriv (by norm_num)
  have hn0 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 2 * x) (-2) 0 :=
    ((hasDerivAt_pow 2 (0 : ℝ)).sub ((hasDerivAt_id 0).const_mul 2)).congr_deriv (by simp)
  have hdiv0 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 2 * x) / (x ^ 2 - x + 1) ^ 2) (-2) 0 :=
    (hn0.div hd2 (by norm_num)).congr_deriv (by norm_num)
  have hn2 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) 0 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_pow 2 0)).congr_deriv (by simp)
  have hdiv2 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) / (x ^ 2 - x + 1) ^ 2) 2 0 :=
    (hn2.div hd2 (by norm_num)).congr_deriv (by norm_num)
  have hsd : paramSecondDeriv rationalArchPatch 0 0 0 = toLp 2 ![-2, 0, 2] := by
    rw [paramSecondDeriv_def, ht0_fun]
    have hpi : HasFDerivAt
        (fun q : ℝ² ↦ ![(q 0 ^ 2 - 2 * q 0) / (q 0 ^ 2 - q 0 + 1) ^ 2, 0,
          (1 - q 0 ^ 2) / (q 0 ^ 2 - q 0 + 1) ^ 2])
        (ContinuousLinearMap.pi ![(-2 : ℝ) • pr0, 0, (2 : ℝ) • pr0]) (0 : ℝ²) :=
      hasFDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact hdiv0.comp_hasFDerivAt 0 (hasFDerivAt_coord 0 0)
        · exact hasFDerivAt_const (0 : ℝ) (0 : ℝ²)
        · exact hdiv2.comp_hasFDerivAt 0 (hasFDerivAt_coord 0 0)
    have hall : HasFDerivAt
        (fun q : ℝ² ↦ toLp 2 ![(q 0 ^ 2 - 2 * q 0) / (q 0 ^ 2 - q 0 + 1) ^ 2, 0,
          (1 - q 0 ^ 2) / (q 0 ^ 2 - q 0 + 1) ^ 2])
        ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi ![(-2 : ℝ) • pr0, 0, (2 : ℝ) • pr0])) (0 : ℝ²) :=
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.hasFDerivAt.comp
        (0 : ℝ²) hpi).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun q ↦ by ext i; fin_cases i <;> rfl)
    rw [hall.fderiv]; ext k; fin_cases k <;> simp [pr0, EuclideanSpace.single]
  rw [coeffL_def, hnc, hsd, EuclideanSpace.inner_eq_star_dotProduct]; simp

private def mirrorArchLin : ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toFun v := toLp 2 ![-v 2, v 1, v 0]
  invFun v := toLp 2 ![v 2, v 1, -v 0]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three]; congr 1; simp; ring

private def secondArchPatch (t : ℝ²) : ℝ³ := mirrorArchLin (rationalArchPatch t)

private theorem isRegularPatch_secondArchPatch : IsRegularPatch secondArchPatch := by
  have hreg := (isRegularPatch_iff rationalArchPatch).mp isRegularPatch_rationalArchPatch
  rw [isRegularPatch_iff]
  refine ⟨fun p hp ↦ mirrorArchLin.toContinuousLinearEquiv.contDiff.contDiffAt.comp p (hreg.1 p hp),
    fun p hp ↦ ?_, mirrorArchLin.injective.comp_injOn hreg.2.2⟩
  rw [← surfaceAreaElement_ne_zero_iff]
  change surfaceAreaElement (mirrorArchLin ∘ rationalArchPatch) p ≠ 0
  rw [surfaceAreaElement_comp_linearIsometryEquiv mirrorArchLin
      ((hreg.1 p hp).differentiableAt (by decide)), surfaceAreaElement_ne_zero_iff]
  exact hreg.2.1 p hp

/-- Genuine curved 3D two-patch `MultiPatchSurface 2` joining two rational quadratic NURBS arches
along their common crest edge $\{0\} \times [0, 1] \times \{1\}$. -/
def curvedArchSurface : MultiPatchSurface 2 where
  patch := ![rationalArchPatch, secondArchPatch]
  regular ℓ := by
    fin_cases ℓ; exacts [isRegularPatch_rationalArchPatch, isRegularPatch_secondArchPatch]
  disjoint_interior_closed ℓ k hne := by
    rw [Set.disjoint_left]; fin_cases ℓ <;> fin_cases k
    · exact absurd rfl hne
    · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hEq⟩
      dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hEq
      rw [mem_interior_unitSquare_iff] at hp; rw [mem_unitSquare_iff] at hq
      have hx_pos : 0 < (rationalArchPatch p) 0 := div_pos (by linarith [hp.1.2]) (arch_denom_pos _)
      have hx_nonpos : (secondArchPatch q) 0 ≤ 0 := by
        simpa [secondArchPatch, mirrorArchLin, rationalArchPatch] using
          neg_nonpos.mpr (div_nonneg hq.1.1 (arch_denom_pos (q 0)).le)
      linarith [congrArg (fun v : ℝ³ ↦ v 0) hEq]
    · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hEq⟩
      dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hEq
      rw [mem_interior_unitSquare_iff] at hp; rw [mem_unitSquare_iff] at hq
      have hx_neg : (secondArchPatch p) 0 < 0 := by
        simpa [secondArchPatch, mirrorArchLin, rationalArchPatch] using
          neg_lt_zero.mpr (div_pos hp.1.1 (arch_denom_pos (p 0)))
      have hx_nonneg : 0 ≤ (rationalArchPatch q) 0 :=
        div_nonneg (by linarith [hq.1.2]) (arch_denom_pos (q 0)).le
      linarith [congrArg (fun v : ℝ³ ↦ v 0) hEq]
    · exact absurd rfl hne

@[simp]
theorem curvedArchSurface_patch_zero : curvedArchSurface.patch 0 = rationalArchPatch := by rfl

/-- The two patches of `curvedArchSurface` meet along the shared boundary curve
$\mathbf{F}^{(0)}(1, v) = (0, v, 1) = \mathbf{F}^{(1)}(0, v)$. -/
theorem curvedArchSurface_shared_edge (v : ℝ) :
    curvedArchSurface.patch 0 (toLp 2 ![1, v]) = toLp 2 ![0, v, 1] ∧
      curvedArchSurface.patch 1 (toLp 2 ![0, v]) = toLp 2 ![0, v, 1] := by
  refine ⟨?_, ?_⟩ <;> (
    ext i; fin_cases i <;>
      simp [curvedArchSurface, secondArchPatch, mirrorArchLin, rationalArchPatch])

/-- Any point shared by the two closed patches of `curvedArchSurface` has parameters $u = 1$ on
patch $0$, $u = 0$ on patch $1$, and matching $v$-coordinate. -/
theorem curvedArchSurface_eq_on_inter {p q : ℝ²} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare)
    (hEq : curvedArchSurface.patch 0 p = curvedArchSurface.patch 1 q) :
    p 0 = 1 ∧ q 0 = 0 ∧ p 1 = q 1 := by
  rw [mem_unitSquare_iff] at hp hq
  have hx0 : (1 - p 0) / (p 0 ^ 2 - p 0 + 1) = -q 0 / (q 0 ^ 2 - q 0 + 1) := by
    simpa [curvedArchSurface, secondArchPatch, mirrorArchLin, rationalArchPatch, neg_div] using
      congrArg (fun v : ℝ³ ↦ v 0) hEq
  have hy : p 1 = q 1 := by
    simpa [curvedArchSurface, secondArchPatch, mirrorArchLin, rationalArchPatch] using
      congrArg (fun v : ℝ³ ↦ v 1) hEq
  have hnonneg : 0 ≤ (1 - p 0) / (p 0 ^ 2 - p 0 + 1) :=
    div_nonneg (by linarith [hp.1.2]) (arch_denom_pos (p 0)).le
  have hnonpos : -q 0 / (q 0 ^ 2 - q 0 + 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [hq.1.1]) (arch_denom_pos (q 0)).le
  refine ⟨?_, ?_, hy⟩
  · linarith [(div_eq_zero_iff.mp (le_antisymm (hx0 ▸ hnonpos) hnonneg)).resolve_right
      (ne_of_gt (arch_denom_pos (p 0)))]
  · linarith [(div_eq_zero_iff.mp (le_antisymm hnonpos (hx0 ▸ hnonneg))).resolve_right
      (ne_of_gt (arch_denom_pos (q 0)))]

/-! ### 2. Greville and Improved Greville Collocation Abscissas -/

/-- Standard Greville abscissa $\bar{\xi}_j$ for knot sequence $k$ and spline degree $d$: equals
the knot average $\frac{1}{d} \sum_{r=1}^d k_{j+r}$ for $d \ge 1$ and the knot-span midpoint
$(k_j + k_{j+1}) / 2$ for $d = 0$. -/
def grevilleAbscissa (k : ℕ → ℝ) (d j : ℕ) : ℝ :=
  if d = 0 then (k j + k (j + 1)) / 2 else (∑ r ∈ Finset.Icc 1 d, k (j + r)) / (d : ℝ)

theorem grevilleAbscissa_def (k : ℕ → ℝ) (d j : ℕ) :
    grevilleAbscissa k d j =
      if d = 0 then (k j + k (j + 1)) / 2 else (∑ r ∈ Finset.Icc 1 d, k (j + r)) / (d : ℝ) := by rfl

@[simp]
theorem grevilleAbscissa_zero (k : ℕ → ℝ) (j : ℕ) :
    grevilleAbscissa k 0 j = (k j + k (j + 1)) / 2 := by rfl

theorem grevilleAbscissa_of_pos (k : ℕ → ℝ) {d : ℕ} (hd : 0 < d) (j : ℕ) :
    grevilleAbscissa k d j = (∑ r ∈ Finset.Icc 1 d, k (j + r)) / (d : ℝ) := by
  simp [grevilleAbscissa, hd.ne']

/-- Every Greville abscissa lies in $[0, 1]$ whenever the knot sequence takes values in $[0, 1]$. -/
theorem grevilleAbscissa_mem_Icc {k : ℕ → ℝ} (hk : ∀ m, k m ∈ Icc (0 : ℝ) 1) (d j : ℕ) :
    grevilleAbscissa k d j ∈ Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [grevilleAbscissa_zero]
    exact ⟨by linarith [(hk j).1, (hk (j + 1)).1], by linarith [(hk j).2, (hk (j + 1)).2]⟩
  · rw [grevilleAbscissa_of_pos k hd j]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    refine ⟨div_nonneg (Finset.sum_nonneg fun r _ ↦ (hk (j + r)).1) hd_pos.le,
      (div_le_one hd_pos).mpr ?_⟩
    exact (Finset.sum_le_sum fun r _ ↦ (hk (j + r)).2).trans_eq (by simp)

/-- Strict monotonicity of `grevilleAbscissa` for $d \ge 1$ whenever successive knot spans satisfy
$k_{j+1} < k_{j+d+1}$ for $j < n$. -/
theorem strictMono_grevilleAbscissa {k : ℕ → ℝ} {d n : ℕ} (hd : 0 < d)
    (hspan : ∀ j < n, k (j + 1) < k (j + d + 1)) :
    StrictMono (fun j : Fin (n + 1) ↦ grevilleAbscissa k d j.val) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  simp only [Fin.val_castSucc, Fin.val_succ]
  rw [grevilleAbscissa_of_pos k hd, grevilleAbscissa_of_pos k hd]
  refine div_lt_div_of_pos_right ?_ (Nat.cast_pos.mpr hd)
  let j := i.val
  have hshift : ∑ r ∈ Finset.Icc 1 d, k (j + 1 + r) =
      (∑ r ∈ Finset.Icc 1 (d - 1), k (j + 1 + r)) + k (j + d + 1) := by
    conv_lhs => rw [show d = d - 1 + 1 by omega]
    rw [Finset.sum_Icc_succ_top (by omega)]; congr 2; omega
  have horig : ∑ r ∈ Finset.Icc 1 d, k (j + r) =
      k (j + 1) + ∑ r ∈ Finset.Icc 1 (d - 1), k (j + 1 + r) := by
    have hbij : ∑ r ∈ Finset.Icc 2 d, k (j + r) = ∑ r ∈ Finset.Icc 1 (d - 1), k (j + 1 + r) :=
      Finset.sum_bij (fun r _ ↦ r - 1) (fun _ hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
        (fun _ ha _ hb _ ↦ by rw [Finset.mem_Icc] at ha hb; omega)
        (fun b hb ↦ ⟨b + 1, by rw [Finset.mem_Icc] at hb ⊢; omega, by omega⟩)
        (fun _ hr ↦ by rw [Finset.mem_Icc] at hr; congr 1; omega)
    rw [show Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), hbij]
  linarith [hspan j i.isLt]

/-- Improved Greville abscissas shifting the first and last nodes of $\xi : \mathrm{Fin}(n+1) \to
\mathbb{R}$ inward toward $\xi_1$ and $\xi_{n-1}$ by factor $\theta \in (0, 1)$ when $1 \le n$. -/
def improvedGreville {n : ℕ} (ξ : Fin (n + 1) → ℝ) (θ : ℝ) (j : Fin (n + 1)) : ℝ :=
  if h : 1 ≤ n then
    if j.val = 0 then ξ 0 + θ * (ξ ⟨1, Nat.lt_succ_of_le h⟩ - ξ 0)
    else if j.val = n then ξ (Fin.last n) - θ * (ξ (Fin.last n) - ξ ⟨n - 1, by omega⟩) else ξ j
  else ξ j

theorem improvedGreville_def {n : ℕ} (ξ : Fin (n + 1) → ℝ) (θ : ℝ) (j : Fin (n + 1)) :
    improvedGreville ξ θ j = if h : 1 ≤ n then
      if j.val = 0 then ξ 0 + θ * (ξ ⟨1, Nat.lt_succ_of_le h⟩ - ξ 0)
      else if j.val = n then ξ (Fin.last n) - θ * (ξ (Fin.last n) - ξ ⟨n - 1, by omega⟩) else ξ j
    else ξ j := by rfl

@[simp]
theorem improvedGreville_zero {n : ℕ} (ξ : Fin (n + 1) → ℝ) (θ : ℝ) (hn : 1 ≤ n) :
    improvedGreville ξ θ 0 = ξ 0 + θ * (ξ ⟨1, Nat.lt_succ_of_le hn⟩ - ξ 0) := by
  simp [improvedGreville, hn]

@[simp]
theorem improvedGreville_last {n : ℕ} (ξ : Fin (n + 1) → ℝ) (θ : ℝ) (hn : 1 ≤ n) :
    improvedGreville ξ θ (Fin.last n) =
      ξ (Fin.last n) - θ * (ξ (Fin.last n) - ξ ⟨n - 1, by omega⟩) := by
  have hne : n ≠ 0 := by omega
  simp [improvedGreville, hn, hne]

theorem improvedGreville_of_interior {n : ℕ} (ξ : Fin (n + 1) → ℝ) (θ : ℝ) {j : Fin (n + 1)}
    (hj0 : 0 < j.val) (hjn : j.val < n) : improvedGreville ξ θ j = ξ j := by
  simp [improvedGreville, (by omega : 1 ≤ n), hj0.ne', hjn.ne]

/-- Every improved Greville abscissa lies strictly inside $(0, 1)$ whenever $\xi$ is strictly
increasing on $[0, 1]$, $1 \le n$, and $\theta \in (0, 1)$. -/
theorem improvedGreville_mem_Ioo {n : ℕ} {ξ : Fin (n + 1) → ℝ} {θ : ℝ}
    (hξ : StrictMono ξ) (h0 : 0 ≤ ξ 0) (hlast : ξ (Fin.last n) ≤ 1) (hn : 1 ≤ n)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (j : Fin (n + 1)) :
    improvedGreville ξ θ j ∈ Ioo (0 : ℝ) 1 := by
  simp only [improvedGreville_def, hn, ↓reduceDIte]; split_ifs with hj0 hjn
  · have hlt01 : ξ 0 < ξ ⟨1, Nat.lt_succ_of_le hn⟩ := hξ (by rw [Fin.lt_def, Fin.val_zero]; simp)
    have hle1 : ξ ⟨1, Nat.lt_succ_of_le hn⟩ ≤ ξ (Fin.last n) := hξ.monotone (Fin.le_last _)
    exact ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩
  · have hlt_last : ξ ⟨n - 1, by omega⟩ < ξ (Fin.last n) :=
      hξ (by rw [Fin.lt_def, Fin.val_last]; simp; omega)
    have hge0 : ξ 0 ≤ ξ ⟨n - 1, by omega⟩ := hξ.monotone (Fin.zero_le _)
    exact ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩
  · have hj_gt : (0 : Fin (n + 1)) < j := by rw [Fin.lt_def, Fin.val_zero]; omega
    have hj_lt : j < Fin.last n := by rw [Fin.lt_def, Fin.val_last]; omega
    exact ⟨lt_of_le_of_lt h0 (hξ hj_gt), lt_of_lt_of_le (hξ hj_lt) hlast⟩

/-- For $2 \le n$ (at least three abscissas) and $\theta \in (0, 1)$, `improvedGreville` preserves
strict monotonicity. -/
theorem strictMono_improvedGreville {n : ℕ} {ξ : Fin (n + 1) → ℝ} {θ : ℝ}
    (hξ : StrictMono ξ) (hn : 2 ≤ n) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    StrictMono (improvedGreville ξ θ) := by
  have hn1 : 1 ≤ n := by omega
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  by_cases hi0 : i.val = 0
  · have hc0 : i.castSucc = 0 := by ext; simpa using hi0
    have hs1 : i.succ = ⟨1, by omega⟩ := by ext; simp [hi0]
    have hlt : ξ 0 < ξ ⟨1, by omega⟩ := hξ (by rw [Fin.lt_def, Fin.val_zero]; simp)
    rw [hc0, hs1, improvedGreville_zero ξ θ hn1,
      improvedGreville_of_interior ξ θ (by simp) (by simp; omega)]
    nlinarith [hθ.1, hθ.2]
  · by_cases hin : i.val + 1 = n
    · have hs_last : i.succ = Fin.last n := by ext; simp [hin]
      have h_prev : (⟨n - 1, by omega⟩ : Fin (n + 1)) = i.castSucc := by ext; simp; omega
      have hlt : ξ i.castSucc < ξ (Fin.last n) :=
        hξ (by rw [Fin.lt_def, Fin.val_last]; simp [i.isLt])
      rw [hs_last, improvedGreville_last ξ θ hn1, h_prev,
        improvedGreville_of_interior ξ θ (by simp; omega) (by simp [i.isLt])]
      nlinarith [hθ.1, hθ.2]
    · rw [improvedGreville_of_interior ξ θ (by simp; omega) (by simp [i.isLt]),
        improvedGreville_of_interior ξ θ (by simp) (by simp; omega)]
      exact hξ i.castSucc_lt_succ

/-- For all $1 \le n$ (including $n = 1$) and $\theta \in (0, 1/2)$, `improvedGreville` is strictly
increasing. -/
theorem strictMono_improvedGreville_of_lt_half {n : ℕ} {ξ : Fin (n + 1) → ℝ} {θ : ℝ}
    (hξ : StrictMono ξ) (hn : 1 ≤ n) (hθ : θ ∈ Ioo (0 : ℝ) (1 / 2)) :
    StrictMono (improvedGreville ξ θ) := by
  rcases eq_or_lt_of_le hn with rfl | h2
  · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hlt : ξ 0 < ξ 1 := hξ (by decide)
    change improvedGreville ξ θ 0 < improvedGreville ξ θ (Fin.last 1)
    rw [improvedGreville_zero ξ θ le_rfl, improvedGreville_last ξ θ le_rfl]
    dsimp; nlinarith [hθ.1, hθ.2]
  · exact strictMono_improvedGreville hξ h2 ⟨hθ.1, by linarith [hθ.2]⟩

/-- Cartesian-product improved Greville parametric collocation point $\mathbf{s}_{\mathbf{j}} \in
(0, 1)^2$. -/
def patchCollocationParam {n₁ n₂ : ℕ} (ξ₁ : Fin (n₁ + 1) → ℝ) (ξ₂ : Fin (n₂ + 1) → ℝ)
    (θ₁ θ₂ : ℝ) (j : Fin (n₁ + 1) × Fin (n₂ + 1)) : ℝ² :=
  toLp 2 ![improvedGreville ξ₁ θ₁ j.1, improvedGreville ξ₂ θ₂ j.2]

theorem patchCollocationParam_def {n₁ n₂ : ℕ} (ξ₁ : Fin (n₁ + 1) → ℝ) (ξ₂ : Fin (n₂ + 1) → ℝ)
    (θ₁ θ₂ : ℝ) (j : Fin (n₁ + 1) × Fin (n₂ + 1)) :
    patchCollocationParam ξ₁ ξ₂ θ₁ θ₂ j =
      toLp 2 ![improvedGreville ξ₁ θ₁ j.1, improvedGreville ξ₂ θ₂ j.2] := by rfl

/-- Every `patchCollocationParam` point belongs to `interior unitSquare` $= (0, 1)^2$. -/
theorem patchCollocationParam_mem_interior_unitSquare {n₁ n₂ : ℕ}
    {ξ₁ : Fin (n₁ + 1) → ℝ} {ξ₂ : Fin (n₂ + 1) → ℝ} {θ₁ θ₂ : ℝ}
    (hξ₁ : StrictMono ξ₁) (h0₁ : 0 ≤ ξ₁ 0) (hl₁ : ξ₁ (Fin.last n₁) ≤ 1) (hn₁ : 1 ≤ n₁)
    (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) 1) (hξ₂ : StrictMono ξ₂) (h0₂ : 0 ≤ ξ₂ 0)
    (hl₂ : ξ₂ (Fin.last n₂) ≤ 1) (hn₂ : 1 ≤ n₂) (hθ₂ : θ₂ ∈ Ioo (0 : ℝ) 1)
    (j : Fin (n₁ + 1) × Fin (n₂ + 1)) :
    patchCollocationParam ξ₁ ξ₂ θ₁ θ₂ j ∈ interior unitSquare :=
  (mem_interior_unitSquare_iff _).mpr ⟨improvedGreville_mem_Ioo hξ₁ h0₁ hl₁ hn₁ hθ₁ j.1,
    improvedGreville_mem_Ioo hξ₂ h0₂ hl₂ hn₂ hθ₂ j.2⟩

/-- Pairwise distinctness of Cartesian-product parametric collocation points. -/
theorem injective_patchCollocationParam {n₁ n₂ : ℕ}
    {ξ₁ : Fin (n₁ + 1) → ℝ} {ξ₂ : Fin (n₂ + 1) → ℝ} {θ₁ θ₂ : ℝ}
    (hm₁ : StrictMono (improvedGreville ξ₁ θ₁)) (hm₂ : StrictMono (improvedGreville ξ₂ θ₂)) :
    Injective (patchCollocationParam ξ₁ ξ₂ θ₁ θ₂) := fun _ _ hij ↦
  Prod.ext (hm₁.injective (congrArg (fun p : ℝ² ↦ p 0) hij))
    (hm₂.injective (congrArg (fun p : ℝ² ↦ p 1) hij))

/-- Physical patch collocation point $\mathbf{x}_{\mathbf{j}} = \mathbf{F}(\mathbf{s}_{\mathbf{j}})
\in \mathbb{R}^3$. -/
def patchCollocationPt {n₁ n₂ : ℕ} (F : ℝ² → ℝ³) (ξ₁ : Fin (n₁ + 1) → ℝ)
    (ξ₂ : Fin (n₂ + 1) → ℝ) (θ₁ θ₂ : ℝ) (j : Fin (n₁ + 1) × Fin (n₂ + 1)) : ℝ³ :=
  F (patchCollocationParam ξ₁ ξ₂ θ₁ θ₂ j)

theorem patchCollocationPt_def {n₁ n₂ : ℕ} (F : ℝ² → ℝ³) (ξ₁ : Fin (n₁ + 1) → ℝ)
    (ξ₂ : Fin (n₂ + 1) → ℝ) (θ₁ θ₂ : ℝ) (j : Fin (n₁ + 1) × Fin (n₂ + 1)) :
    patchCollocationPt F ξ₁ ξ₂ θ₁ θ₂ j = F (patchCollocationParam ξ₁ ξ₂ θ₁ θ₂ j) := by rfl

/-- Physical collocation points lie in the open patch image $\mathbf{F}((0, 1)^2)$ and are pairwise
distinct on any regular patch. -/
theorem injective_patchCollocationPt {n₁ n₂ : ℕ} {F : ℝ² → ℝ³} (hF : IsRegularPatch F)
    {ξ₁ : Fin (n₁ + 1) → ℝ} {ξ₂ : Fin (n₂ + 1) → ℝ} {θ₁ θ₂ : ℝ}
    (hmem : ∀ j, patchCollocationParam ξ₁ ξ₂ θ₁ θ₂ j ∈ interior unitSquare)
    (hm₁ : StrictMono (improvedGreville ξ₁ θ₁)) (hm₂ : StrictMono (improvedGreville ξ₂ θ₂)) :
    (∀ j, patchCollocationPt F ξ₁ ξ₂ θ₁ θ₂ j ∈ F '' interior unitSquare) ∧
      Injective (patchCollocationPt F ξ₁ ξ₂ θ₁ θ₂) :=
  ⟨fun j ↦ mem_image_of_mem F (hmem j), fun i j hij ↦ injective_patchCollocationParam hm₁ hm₂
    (((isRegularPatch_iff F).mp hF).2.2 (interior_subset (hmem i)) (interior_subset (hmem j)) hij)⟩

/-- Across an entire `MultiPatchSurface`, interior patch collocation points are globally pairwise
distinct over the sigma index type $\sum_{\ell=1}^M \mathcal{J}^{(\ell)}$. -/
theorem injective_multiPatchCollocationPt {M : ℕ} (S : MultiPatchSurface M)
    {n₁ n₂ : Fin M → ℕ} (ξ₁ : ∀ ℓ, Fin (n₁ ℓ + 1) → ℝ) (ξ₂ : ∀ ℓ, Fin (n₂ ℓ + 1) → ℝ)
    (θ₁ θ₂ : Fin M → ℝ)
    (hmem : ∀ ℓ j, patchCollocationParam (ξ₁ ℓ) (ξ₂ ℓ) (θ₁ ℓ) (θ₂ ℓ) j ∈ interior unitSquare)
    (hm₁ : ∀ ℓ, StrictMono (improvedGreville (ξ₁ ℓ) (θ₁ ℓ)))
    (hm₂ : ∀ ℓ, StrictMono (improvedGreville (ξ₂ ℓ) (θ₂ ℓ))) :
    Injective (fun p : (ℓ : Fin M) × (Fin (n₁ ℓ + 1) × Fin (n₂ ℓ + 1)) ↦
      patchCollocationPt (S.patch p.1) (ξ₁ p.1) (ξ₂ p.1) (θ₁ p.1) (θ₂ p.1) p.2) := by
  rintro ⟨ℓ, i⟩ ⟨k, j⟩ heq
  by_cases hlk : ℓ = k
  · subst hlk; congr 1
    exact (injective_patchCollocationPt (S.regular ℓ) (hmem ℓ) (hm₁ ℓ) (hm₂ ℓ)).2 heq
  · dsimp only [patchCollocationPt] at heq
    exact absurd (heq ▸ mem_image_of_mem (S.patch k) (hmem k j))
      (Set.disjoint_left.mp (S.pairwise_disjoint_openPatch hlk) (mem_image_of_mem _ (hmem ℓ i)))

end
end Papers.arxiv_2204_03940
