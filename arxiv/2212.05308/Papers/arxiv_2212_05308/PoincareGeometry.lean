/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Colonius, Alexandre Santana, Juliana
   Setti, "Controllability of periodic linear systems, the Poincare sphere, and quasi-affine
   systems", arXiv:2212.05308, https://arxiv.org/abs/2212.05308, DOI:
   https://doi.org/10.1007/s00498-023-00369-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2212_05308.SpectralBundles
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Sphere.Equator

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Poincaré Sphere Geometry, Smooth Conjugacy Maps, and Equator Limits

Develops the geometry of the Poincaré sphere `PoincareSphere d = S^d ⊂ ℝ^{d+1}`, its equator
`poincareEquator d = S^{d,0}`, open upper hemisphere `poincareUpperHemisphere d = S^{d,+}`, and
north pole `poincareNorthPole d = (0, 1)`; constructs the smooth `C^∞` gnomonic diffeomorphisms
`poincarePointDiffeomorph` (`e_P^0`) and `poincareDiffeomorph` (`e_P`) together with the equator
homeomorphisms `equatorPointHomeomorph` and `equatorHomeomorph` (`e_S`); and proves the
norm-divergence equivalence and bounded-perturbation equator-trace theorems under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2212_05308.poincareLift`, `Papers.arxiv_2212_05308.poincareProj`,
  `Papers.arxiv_2212_05308.poincareLiftCLM`, `Papers.arxiv_2212_05308.poincareProjCLM`,
  `Papers.arxiv_2212_05308.inner_poincareLift`, `Papers.arxiv_2212_05308.norm_poincareLift_sq`
- `Papers.arxiv_2212_05308.PoincareSphere`, `Papers.arxiv_2212_05308.poincareEquator`,
  `Papers.arxiv_2212_05308.poincareEquator_eq_sphereEquator`,
  `Papers.arxiv_2212_05308.poincareUpperHemisphere`,
  `Papers.arxiv_2212_05308.closure_upperHemisphere_subset`,
  `Papers.arxiv_2212_05308.poincareNorthPole`
- `Papers.arxiv_2212_05308.poincarePointDiffeomorph`,
  `Papers.arxiv_2212_05308.poincarePointHomeomorph`,
  `Papers.arxiv_2212_05308.poincareHomeomorph`, `Papers.arxiv_2212_05308.poincareDiffeomorph`,
  `Papers.arxiv_2212_05308.poincareEmbed`
- `Papers.arxiv_2212_05308.equatorPointHomeomorph`,
  `Papers.arxiv_2212_05308.equatorHomeomorph`,
  `Papers.arxiv_2212_05308.contMDiff_coe_equatorHomeomorph`
- `Papers.arxiv_2212_05308.tendsto_poincareEmbed_mem_equator_iff`,
  `Papers.arxiv_2212_05308.closure_poincareEmbed_inter_equator_eq_of_fiberwiseAdd_bounded`,
  `Papers.arxiv_2212_05308.closure_poincareEmbed_fiberBundleSet_inter_equator_nonempty_iff`,
  `Papers.arxiv_2212_05308.isBounded_iff_closure_poincareEmbed_subset_upperHemisphere`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Section 5 (`lines 1366–1370`, `1555–1575`, `1652–1654`): `poincareLift`, `poincareProj`,
    `PoincareSphere`, `poincareEquator`, `poincareUpperHemisphere`, `poincareNorthPole`.
  - Section 5, Proposition 5.2 (, `lines 1596–1642`) & Section 7
    (`lines 2229–2230`): `poincarePointHomeomorph`, `poincarePointDiffeomorph`,
    `poincareHomeomorph`, `poincareDiffeomorph`, `poincareEmbed`, `equatorPointHomeomorph`,
    `equatorHomeomorph`, `contMDiff_coe_equatorHomeomorph`.
  - Section 5 (`lines 1644–1650`, `1683–1730`, proof of ):
    `tendsto_poincareEmbed_mem_equator_iff`,
    `closure_poincareEmbed_inter_equator_eq_of_fiberwiseAdd_bounded`,
    `closure_poincareEmbed_fiberBundleSet_inter_equator_nonempty_iff`,
    `isBounded_iff_closure_poincareEmbed_subset_upperHemisphere`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Filter Function Metric Set Topology TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

/-! ### 1. Ambient coordinate splitting, Poincaré sphere, equator, and upper hemisphere -/

section AmbientSplit

/-- Appends a last scalar coordinate `z` to `x : EuclideanSpace ℝ (Fin d)` in
`EuclideanSpace ℝ (Fin (d + 1))`. -/
def poincareLift (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp z)

theorem poincareLift_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    poincareLift d x z = WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp z) := by rfl

@[simp] theorem poincareLift_castSucc (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) (i : Fin d) :
    poincareLift d x z i.castSucc = x i := by simp [poincareLift_def]

@[simp] theorem poincareLift_last (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    poincareLift d x z (Fin.last d) = z := by simp [poincareLift_def]

@[simp] theorem poincareLift_zero_zero (d : ℕ) : poincareLift d 0 0 = 0 := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp

theorem poincareLift_add (d : ℕ) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (z₁ z₂ : ℝ) :
    poincareLift d (x₁ + x₂) (z₁ + z₂) = poincareLift d x₁ z₁ + poincareLift d x₂ z₂ := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp

theorem poincareLift_sub (d : ℕ) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (z₁ z₂ : ℝ) :
    poincareLift d (x₁ - x₂) (z₁ - z₂) = poincareLift d x₁ z₁ - poincareLift d x₂ z₂ := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp

theorem poincareLift_smul (d : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    poincareLift d (c • x) (c * z) = c • poincareLift d x z := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp

/-- Projects `w : EuclideanSpace ℝ (Fin (d + 1))` onto its first `d` coordinates in
`EuclideanSpace ℝ (Fin d)`. -/
def poincareProj (d : ℕ) (w : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ w.ofLp i.castSucc)

theorem poincareProj_def (d : ℕ) (w : EuclideanSpace ℝ (Fin (d + 1))) :
    poincareProj d w = WithLp.toLp 2 (fun i : Fin d ↦ w.ofLp i.castSucc) := by rfl

@[simp] theorem poincareProj_apply (d : ℕ) (w : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    poincareProj d w i = w i.castSucc := by rfl

@[simp] theorem poincareProj_poincareLift (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    poincareProj d (poincareLift d x z) = x := by ext i; simp

@[simp] theorem poincareLift_poincareProj_last (d : ℕ) (w : EuclideanSpace ℝ (Fin (d + 1))) :
    poincareLift d (poincareProj d w) (w (Fin.last d)) = w := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp

@[simp] theorem poincareProj_zero (d : ℕ) : poincareProj d 0 = 0 := by ext i; simp

theorem poincareProj_add (d : ℕ) (w₁ w₂ : EuclideanSpace ℝ (Fin (d + 1))) :
    poincareProj d (w₁ + w₂) = poincareProj d w₁ + poincareProj d w₂ := by ext i; simp

theorem poincareProj_smul (d : ℕ) (c : ℝ) (w : EuclideanSpace ℝ (Fin (d + 1))) :
    poincareProj d (c • w) = c • poincareProj d w := by ext i; simp

/-- Continuous linear map packaging `poincareLift d` on `EuclideanSpace ℝ (Fin d) × ℝ`. -/
noncomputable def poincareLiftCLM (d : ℕ) :
    (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ poincareLift d p.1 p.2
      map_add' := fun p q ↦ poincareLift_add d p.1 q.1 p.2 q.2
      map_smul' := fun c p ↦ poincareLift_smul d c p.1 p.2 }

@[simp] theorem poincareLiftCLM_apply (d : ℕ) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    poincareLiftCLM d p = poincareLift d p.1 p.2 := by rfl

/-- Continuous linear map packaging `poincareProj d` on `EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def poincareProjCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := poincareProj d, map_add' := poincareProj_add d, map_smul' := poincareProj_smul d }

@[simp] theorem poincareProjCLM_apply (d : ℕ) (w : EuclideanSpace ℝ (Fin (d + 1))) :
    poincareProjCLM d w = poincareProj d w := by rfl

@[simp] theorem inner_poincareLift (d : ℕ) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (z₁ z₂ : ℝ) :
    ⟪poincareLift d x₁ z₁, poincareLift d x₂ z₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + z₁ * z₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]; simp [mul_comm]

theorem norm_poincareLift_sq (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    ‖poincareLift d x z‖ ^ 2 = ‖x‖ ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_poincareLift, real_inner_self_eq_norm_sq]; ring

theorem norm_poincareLift_one (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖poincareLift d x 1‖ = Real.sqrt (1 + ‖x‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_poincareLift_sq, one_pow, add_comm]

theorem norm_poincareLift_one_pos (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < ‖poincareLift d x 1‖ := by
  rw [norm_poincareLift_one]; exact Real.sqrt_pos.mpr (by positivity)

theorem norm_poincareProj_sq_add_last_sq (d : ℕ) (w : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖poincareProj d w‖ ^ 2 + w (Fin.last d) ^ 2 = ‖w‖ ^ 2 := by
  have h := norm_poincareLift_sq d (poincareProj d w) (w (Fin.last d))
  rwa [poincareLift_poincareProj_last, eq_comm] at h

end AmbientSplit

section SphereRegions

/-- The Poincaré unit sphere `S^d` in `EuclideanSpace ℝ (Fin (d + 1))`. -/
abbrev PoincareSphere (d : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- The equator `S^{d,0} = {s ∈ S^d | s_{d+1} = 0}` of the Poincaré sphere. -/
def poincareEquator (d : ℕ) : Set (PoincareSphere d) :=
  {s | (s : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) = 0}

theorem poincareEquator_def (d : ℕ) :
    poincareEquator d = {s : PoincareSphere d |
      (s : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) = 0} := by rfl

@[simp] theorem mem_poincareEquator_iff {d : ℕ} {s : PoincareSphere d} :
    s ∈ poincareEquator d ↔ (s : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) = 0 := by rfl

theorem isClosed_poincareEquator (d : ℕ) : IsClosed (poincareEquator d) :=
  isClosed_eq ((EuclideanSpace.proj (Fin.last d)).continuous.comp continuous_subtype_val)
    continuous_const

theorem isCompact_poincareEquator (d : ℕ) : IsCompact (poincareEquator d) :=
  (isCompact_univ : IsCompact (Set.univ : Set (PoincareSphere d))).of_isClosed_subset
    (isClosed_poincareEquator d) (subset_univ _)

/-- Identification of `poincareEquator d` with `TauCeti.sphereEquator` orthogonal to the north-pole
unit basis vector. -/
theorem poincareEquator_eq_sphereEquator (d : ℕ) :
    poincareEquator d = TauCeti.sphereEquator (EuclideanSpace.single (Fin.last d) (1 : ℝ)) := by
  ext s; simp [TauCeti.mem_sphereEquator, PiLp.inner_apply]

/-- The open upper hemisphere `S^{d,+} = {s ∈ S^d | s_{d+1} > 0}` as an open subset of
`PoincareSphere d`. -/
def poincareUpperHemisphere (d : ℕ) : TopologicalSpace.Opens (PoincareSphere d) :=
  ⟨{s | 0 < (s : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)},
    isOpen_lt continuous_const
      ((EuclideanSpace.proj (Fin.last d)).continuous.comp continuous_subtype_val)⟩

@[simp] theorem coe_poincareUpperHemisphere (d : ℕ) :
    (poincareUpperHemisphere d : Set (PoincareSphere d)) =
      {s : PoincareSphere d | 0 < (s : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)} := by rfl

@[simp] theorem mem_poincareUpperHemisphere_iff {d : ℕ} {s : PoincareSphere d} :
    s ∈ poincareUpperHemisphere d ↔
      0 < (s : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) := by rfl

theorem isOpen_poincareUpperHemisphere (d : ℕ) :
    IsOpen (poincareUpperHemisphere d : Set (PoincareSphere d)) :=
  (poincareUpperHemisphere d).isOpen

theorem disjoint_poincareUpperHemisphere_poincareEquator (d : ℕ) :
    Disjoint (poincareUpperHemisphere d : Set (PoincareSphere d)) (poincareEquator d) :=
  Set.disjoint_left.mpr fun _ hs h0 ↦
    (mem_poincareUpperHemisphere_iff.mp hs).ne' (mem_poincareEquator_iff.mp h0)

/-- Points in the closure of the open upper hemisphere have nonnegative last coordinate. -/
theorem closure_upperHemisphere_subset (d : ℕ) {s : PoincareSphere d}
    (hs : s ∈ closure (Subtype.val '' (Set.univ : Set (poincareUpperHemisphere d)))) :
    0 ≤ (s : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) := by
  refine closure_minimal ?_ (isClosed_le continuous_const
    ((EuclideanSpace.proj (Fin.last d)).continuous.comp continuous_subtype_val)) hs
  rintro _ ⟨q, -, rfl⟩; exact (mem_poincareUpperHemisphere_iff.mp q.2).le

/-- The north pole `(0, 1)` in the open upper hemisphere `poincareUpperHemisphere d`. -/
noncomputable def poincareNorthPole (d : ℕ) : poincareUpperHemisphere d :=
  ⟨⟨poincareLift d 0 1, by simp [norm_poincareLift_one]⟩, by simp⟩

@[simp] theorem coe_coe_poincareNorthPole (d : ℕ) :
    ((poincareNorthPole d : PoincareSphere d) : EuclideanSpace ℝ (Fin (d + 1))) =
      poincareLift d 0 1 := by rfl

theorem poincareNorthPole_last (d : ℕ) :
    ((poincareNorthPole d : PoincareSphere d) : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) =
      1 := by simp

theorem poincareProj_poincareNorthPole (d : ℕ) :
    poincareProj d ((poincareNorthPole d : PoincareSphere d) : EuclideanSpace ℝ (Fin (d + 1))) =
      0 := by simp

end SphereRegions

/-! ### 2. Smooth gnomonic Poincaré diffeomorphisms and equator homeomorphisms -/

section PoincareMaps

private lemma isOpenEmbedding_image_interior {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenEmbedding f) (s : Set X) :
    f '' interior s = interior (f '' s) := by
  refine Subset.antisymm (hf.isOpenMap.image_interior_subset s) fun y hy ↦ ?_
  obtain ⟨x, -, rfl⟩ := interior_subset hy
  refine ⟨x, mem_interior.mpr ⟨f ⁻¹' interior (f '' s), ?_,
    isOpen_interior.preimage hf.continuous, hy⟩, rfl⟩
  exact (preimage_mono interior_subset).trans_eq (Set.preimage_image_eq s hf.injective)

private lemma poincarePointAux_mem_sphere (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • poincareLift d x 1 ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
  have hpos : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    norm_poincareLift_one, inv_mul_cancel₀ hpos.ne']

private lemma poincarePointAux_last_pos (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < (((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • poincareLift d x 1 :
      EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)) := by
  have hpos : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  simp [hpos]

private lemma contDiff_poincarePointAux (d : ℕ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦
      (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • poincareLift d x 1) := by
  have hsq : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hsqrt : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (1 + ‖x‖ ^ 2)) :=
    contDiff_iff_contDiffAt.mpr fun x ↦
      (Real.contDiffAt_sqrt (by positivity)).comp x hsq.contDiffAt
  exact (hsqrt.inv fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne').smul
    ((poincareLiftCLM d).contDiff.comp (contDiff_id.prodMk contDiff_const))

private noncomputable def poincarePointEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ poincareUpperHemisphere d where
  toFun x := ⟨⟨(Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • poincareLift d x 1, poincarePointAux_mem_sphere d x⟩,
    poincarePointAux_last_pos d x⟩
  invFun s := ((s.1 : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d))⁻¹ • poincareProj d s.1
  left_inv x := by
    have hpos : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    simp [poincareProj_smul, smul_smul, hpos.ne']
  right_inv s := by
    apply Subtype.ext; apply Subtype.ext
    set w : EuclideanSpace ℝ (Fin (d + 1)) := s.1.1
    set z : ℝ := w (Fin.last d)
    have hz : 0 < z := mem_poincareUpperHemisphere_iff.mp s.2
    have hw : ‖w‖ = 1 := norm_eq_of_mem_sphere s.1
    have hsum : ‖poincareProj d w‖ ^ 2 + z ^ 2 = 1 := by
      simpa [hw, z] using norm_poincareProj_sq_add_last_sq d w
    have hnorm : 1 + ‖z⁻¹ • poincareProj d w‖ ^ 2 = (z⁻¹) ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le), mul_pow]
      field_simp [hz.ne']; linarith
    have hsqrt : (Real.sqrt (1 + ‖z⁻¹ • poincareProj d w‖ ^ 2))⁻¹ = z := by
      rw [hnorm, Real.sqrt_sq (inv_nonneg.mpr hz.le), inv_inv]
    change (Real.sqrt (1 + ‖z⁻¹ • poincareProj d w‖ ^ 2))⁻¹ •
        poincareLift d (z⁻¹ • poincareProj d w) 1 = w
    rw [hsqrt, ← poincareLift_smul, smul_smul, mul_inv_cancel₀ hz.ne', one_smul, mul_one,
      poincareLift_poincareProj_last]

/-- Smooth `C^∞` manifold diffeomorphism `e_P^0 : ℝ^d ≃ₘ S^{d,+}` onto the open upper hemisphere
of the Poincaré sphere. -/
noncomputable def poincarePointDiffeomorph (d : ℕ) :
    Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d)
      (EuclideanSpace ℝ (Fin d)) (poincareUpperHemisphere d) ∞ where
  toEquiv := poincarePointEquiv d
  contMDiff_toFun := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    rw [← ContMDiff.subtypeVal_comp_iff (poincareUpperHemisphere d)]
    exact ContMDiff.codRestrict_sphere (n := d) (contDiff_poincarePointAux d).contMDiff
      (poincarePointAux_mem_sphere d)
  contMDiff_invFun := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hcoe : ContMDiff (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞
        (fun s : poincareUpperHemisphere d ↦ (s.1 : EuclideanSpace ℝ (Fin (d + 1)))) :=
      (contMDiff_coe_sphere (n := d)).comp contMDiff_subtype_val
    intro s
    have hproj : ContDiffAt ℝ ∞
        (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ w (Fin.last d)) s.1.1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).contDiff.contDiffAt
    have hamb : ContDiffAt ℝ ∞
        (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ (w (Fin.last d))⁻¹ • poincareProj d w) s.1.1 :=
      (hproj.inv (mem_poincareUpperHemisphere_iff.mp s.2).ne').smul
        (poincareProjCLM d).contDiff.contDiffAt
    exact (ContMDiffAt.comp s hamb.contMDiffAt hcoe.contMDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by simp [poincarePointEquiv, Function.comp_apply])

/-- The gnomonic projection homeomorphism `e_P^0 : ℝ^d ≃ₜ S^{d,+}` onto the open upper hemisphere
of the Poincaré sphere. -/
noncomputable def poincarePointHomeomorph (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ₜ poincareUpperHemisphere d :=
  (poincarePointDiffeomorph d).toHomeomorph

@[simp] theorem poincarePointDiffeomorph_toHomeomorph (d : ℕ) :
    (poincarePointDiffeomorph d).toHomeomorph = poincarePointHomeomorph d := by rfl

@[simp] theorem coe_poincarePointDiffeomorph (d : ℕ) :
    ⇑(poincarePointDiffeomorph d) = poincarePointHomeomorph d := by rfl

@[simp] theorem coe_poincarePointDiffeomorph_symm (d : ℕ) :
    ⇑(poincarePointDiffeomorph d).symm = (poincarePointHomeomorph d).symm := by rfl

@[simp] theorem coe_coe_poincarePointHomeomorph_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ((poincarePointHomeomorph d x : PoincareSphere d) : EuclideanSpace ℝ (Fin (d + 1))) =
      (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • poincareLift d x 1 := by
  change ((poincarePointEquiv d x : PoincareSphere d) : EuclideanSpace ℝ (Fin (d + 1))) = _
  rfl

theorem coe_coe_poincarePointHomeomorph_eq_norm_inv (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ((poincarePointHomeomorph d x : PoincareSphere d) : EuclideanSpace ℝ (Fin (d + 1))) =
      ‖poincareLift d x 1‖⁻¹ • poincareLift d x 1 := by
  rw [coe_coe_poincarePointHomeomorph_apply, norm_poincareLift_one]

theorem coe_coe_poincarePointHomeomorph_eq_sqrt_inv (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ((poincarePointHomeomorph d x : PoincareSphere d) : EuclideanSpace ℝ (Fin (d + 1))) =
      Real.sqrt ((1 + ‖x‖ ^ 2)⁻¹) • poincareLift d x 1 := by
  rw [coe_coe_poincarePointHomeomorph_apply, Real.sqrt_inv]

@[simp] theorem poincarePointHomeomorph_symm_apply (d : ℕ) (s : poincareUpperHemisphere d) :
    (poincarePointHomeomorph d).symm s =
      ((s.1 : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d))⁻¹ • poincareProj d s.1 := by
  change (poincarePointEquiv d).symm s = _
  rfl

@[simp] theorem poincarePointHomeomorph_zero (d : ℕ) :
    poincarePointHomeomorph d 0 = poincareNorthPole d := by
  apply Subtype.ext; apply Subtype.ext; simp

theorem poincarePointHomeomorph_symm_northPole (d : ℕ) :
    (poincarePointHomeomorph d).symm (poincareNorthPole d) = 0 := by simp

theorem isOpenEmbedding_coe_comp_poincarePointHomeomorph (d : ℕ) :
    IsOpenEmbedding
      ((Subtype.val : poincareUpperHemisphere d → PoincareSphere d) ∘ poincarePointHomeomorph d) :=
  (poincareUpperHemisphere d).isOpenEmbedding'.comp (poincarePointHomeomorph d).isOpenEmbedding

theorem image_coe_interior_poincareUpperHemisphere (d : ℕ) (S : Set (poincareUpperHemisphere d)) :
    (Subtype.val : poincareUpperHemisphere d → PoincareSphere d) '' interior S =
      interior ((Subtype.val : poincareUpperHemisphere d → PoincareSphere d) '' S) :=
  isOpenEmbedding_image_interior (poincareUpperHemisphere d).isOpenEmbedding' S

/-- The autonomized Poincaré homeomorphism
`e_P : AddCircle T × ℝ^d ≃ₜ AddCircle T × S^{d,+}`. -/
noncomputable def poincareHomeomorph (T : ℝ) (d : ℕ) :
    (AddCircle T × EuclideanSpace ℝ (Fin d)) ≃ₜ (AddCircle T × poincareUpperHemisphere d) :=
  (Homeomorph.refl (AddCircle T)).prodCongr (poincarePointHomeomorph d)

@[simp] theorem poincareHomeomorph_apply (T : ℝ) (d : ℕ)
    (p : AddCircle T × EuclideanSpace ℝ (Fin d)) :
    poincareHomeomorph T d p = (p.1, poincarePointHomeomorph d p.2) := by rfl

@[simp] theorem poincareHomeomorph_symm_apply (T : ℝ) (d : ℕ)
    (q : AddCircle T × poincareUpperHemisphere d) :
    (poincareHomeomorph T d).symm q = (q.1, (poincarePointHomeomorph d).symm q.2) := by rfl

theorem poincareHomeomorph_zero (T : ℝ) (d : ℕ) :
    poincareHomeomorph T d (0, 0) = (0, poincareNorthPole d) := by simp

/-- The autonomized smooth `C^∞` Poincaré diffeomorphism
`e_P : AddCircle T × ℝ^d ≃ₘ AddCircle T × S^{d,+}`. -/
noncomputable def poincareDiffeomorph (T : ℝ) [Fact (0 < T)] (d : ℕ) :
    Diffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (𝓘(ℝ, ℝ).prod (𝓡 d))
      (AddCircle T × EuclideanSpace ℝ (Fin d)) (AddCircle T × poincareUpperHemisphere d) ∞ :=
  (Diffeomorph.refl 𝓘(ℝ, ℝ) (AddCircle T) ∞).prodCongr (poincarePointDiffeomorph d)

@[simp] theorem poincareDiffeomorph_toHomeomorph (T : ℝ) [Fact (0 < T)] (d : ℕ) :
    (poincareDiffeomorph T d).toHomeomorph = poincareHomeomorph T d := by rfl

@[simp] theorem coe_poincareDiffeomorph (T : ℝ) [Fact (0 < T)] (d : ℕ) :
    ⇑(poincareDiffeomorph T d) = poincareHomeomorph T d := by rfl

@[simp] theorem coe_poincareDiffeomorph_symm (T : ℝ) [Fact (0 < T)] (d : ℕ) :
    ⇑(poincareDiffeomorph T d).symm = (poincareHomeomorph T d).symm := by rfl

/-- Ambient Poincaré embedding `e_P : AddCircle T × ℝ^d → AddCircle T × PoincareSphere d` into the
full sphere bundle. -/
noncomputable def poincareEmbed (T : ℝ) (d : ℕ) (p : AddCircle T × EuclideanSpace ℝ (Fin d)) :
    AddCircle T × PoincareSphere d :=
  (p.1, (poincarePointHomeomorph d p.2).1)

theorem poincareEmbed_def (T : ℝ) (d : ℕ) (p : AddCircle T × EuclideanSpace ℝ (Fin d)) :
    poincareEmbed T d p = (p.1, (poincarePointHomeomorph d p.2).1) := by rfl

@[simp] theorem poincareEmbed_fst (T : ℝ) (d : ℕ) (p : AddCircle T × EuclideanSpace ℝ (Fin d)) :
    (poincareEmbed T d p).1 = p.1 := by rfl

@[simp] theorem poincareEmbed_snd (T : ℝ) (d : ℕ) (p : AddCircle T × EuclideanSpace ℝ (Fin d)) :
    (poincareEmbed T d p).2 = (poincarePointHomeomorph d p.2).1 := by rfl

@[simp] theorem poincareEmbed_zero (T : ℝ) (d : ℕ) :
    poincareEmbed T d (0, 0) = (0, (poincareNorthPole d).1) := by ext <;> simp

theorem poincareEmbed_eq_comp (T : ℝ) (d : ℕ) :
    poincareEmbed T d =
      Prod.map id (Subtype.val : poincareUpperHemisphere d → PoincareSphere d) ∘
        poincareHomeomorph T d := by rfl

theorem isOpenEmbedding_poincareEmbed (T : ℝ) (d : ℕ) :
    IsOpenEmbedding (poincareEmbed T d) :=
  IsOpenEmbedding.id.prodMap (isOpenEmbedding_coe_comp_poincarePointHomeomorph d)

theorem continuous_poincareEmbed (T : ℝ) (d : ℕ) :
    Continuous (poincareEmbed T d) :=
  (isOpenEmbedding_poincareEmbed T d).continuous

theorem injective_poincareEmbed (T : ℝ) (d : ℕ) :
    Function.Injective (poincareEmbed T d) :=
  (isOpenEmbedding_poincareEmbed T d).injective

theorem poincareEmbed_image_interior (T : ℝ) (d : ℕ)
    (S : Set (AddCircle T × EuclideanSpace ℝ (Fin d))) :
    poincareEmbed T d '' interior S = interior (poincareEmbed T d '' S) :=
  isOpenEmbedding_image_interior (isOpenEmbedding_poincareEmbed T d) S

theorem contMDiff_poincareEmbed (T : ℝ) [Fact (0 < T)] (d : ℕ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) (𝓘(ℝ, ℝ).prod (𝓡 d))
      ∞ (poincareEmbed T d) :=
  (contMDiff_id.prodMap contMDiff_subtype_val).comp (poincareDiffeomorph T d).contMDiff

private lemma equatorPointAux_mem_sphere (d : ℕ)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    poincareLift d s.1 0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
  have hs : ‖s.1‖ = 1 := norm_eq_of_mem_sphere s
  have hsq : ‖poincareLift d s.1 0‖ ^ 2 = 1 := by rw [norm_poincareLift_sq, hs]; ring
  rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg (poincareLift d s.1 0)]

/-- Homeomorphism `S^{d-1} ≃ₜ S^{d,0}` between the unit sphere in `ℝ^d` and `poincareEquator d`. -/
noncomputable def equatorPointHomeomorph (d : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ poincareEquator d where
  toFun s := ⟨⟨poincareLift d s.1 0, equatorPointAux_mem_sphere d s⟩, by simp⟩
  invFun q := ⟨poincareProj d q.1.1, by
    have hq : ‖q.1.1‖ = 1 := norm_eq_of_mem_sphere q.1
    have hz : q.1.1 (Fin.last d) = 0 := mem_poincareEquator_iff.mp q.2
    have hsq : ‖poincareProj d q.1.1‖ ^ 2 = 1 := by
      have h := norm_poincareProj_sq_add_last_sq d q.1.1
      rw [hz, hq] at h; linarith
    rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg (poincareProj d q.1.1)]⟩
  left_inv s := by apply Subtype.ext; simp
  right_inv q := by
    apply Subtype.ext; apply Subtype.ext
    simpa [mem_poincareEquator_iff.mp q.2] using poincareLift_poincareProj_last d q.1.1
  continuous_toFun :=
    (((poincareLiftCLM d).continuous.comp
      (continuous_subtype_val.prodMk continuous_const)).codRestrict _).codRestrict _
  continuous_invFun :=
    ((poincareProjCLM d).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).codRestrict _

@[simp] theorem coe_coe_equatorPointHomeomorph_apply (d : ℕ)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ((equatorPointHomeomorph d s : PoincareSphere d) : EuclideanSpace ℝ (Fin (d + 1))) =
      poincareLift d s.1 0 := by rfl

@[simp] theorem coe_equatorPointHomeomorph_symm_apply (d : ℕ) (q : poincareEquator d) :
    ((equatorPointHomeomorph d).symm q : EuclideanSpace ℝ (Fin d)) =
      poincareProj d q.1.1 := by rfl

/-- The autonomized equator homeomorphism
`e_S : AddCircle T × S^{d-1} ≃ₜ AddCircle T × S^{d,0}`. -/
noncomputable def equatorHomeomorph (T : ℝ) (d : ℕ) :
    (AddCircle T × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ≃ₜ
      (AddCircle T × poincareEquator d) :=
  (Homeomorph.refl (AddCircle T)).prodCongr (equatorPointHomeomorph d)

@[simp] theorem equatorHomeomorph_apply (T : ℝ) (d : ℕ)
    (p : AddCircle T × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    equatorHomeomorph T d p = (p.1, equatorPointHomeomorph d p.2) := by rfl

@[simp] theorem equatorHomeomorph_symm_apply (T : ℝ) (d : ℕ) (q : AddCircle T × poincareEquator d) :
    (equatorHomeomorph T d).symm q = (q.1, (equatorPointHomeomorph d).symm q.2) := by rfl

theorem contMDiff_coe_equatorPointHomeomorph (d : ℕ) :
    ContMDiff (𝓡 d) (𝓡 (d + 1)) ∞
      ((Subtype.val : poincareEquator (d + 1) → PoincareSphere (d + 1)) ∘
        equatorPointHomeomorph (d + 1)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = (d + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hlift : ContMDiff (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 2))) ∞
      (fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        poincareLift (d + 1) s.1 0) :=
    (poincareLiftCLM (d + 1)).contDiff.contMDiff.comp
      ((contMDiff_coe_sphere (n := d)).prodMk_space contMDiff_const)
  exact ContMDiff.codRestrict_sphere (n := d + 1) hlift (equatorPointAux_mem_sphere (d + 1))

/-- Smooth `C^∞` map `e_S` from `AddCircle T × S^d` into `AddCircle T × PoincareSphere (d + 1)`. -/
theorem contMDiff_coe_equatorHomeomorph (T : ℝ) [Fact (0 < T)] (d : ℕ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) (𝓘(ℝ, ℝ).prod (𝓡 (d + 1))) ∞
      (Prod.map id (Subtype.val : poincareEquator (d + 1) → PoincareSphere (d + 1)) ∘
        equatorHomeomorph T (d + 1)) :=
  contMDiff_id.prodMap (contMDiff_coe_equatorPointHomeomorph d)

end PoincareMaps

/-! ### 3. Behavior near infinity and equator-intersection sandwiches -/

section EquatorLimits

/-- A convergent sequence `poincareEmbed T d (p k) → q` has limit on the equator if and only if
the state norms `‖(p k).2‖` diverge to `+∞`. -/
theorem tendsto_poincareEmbed_mem_equator_iff {T : ℝ} {d : ℕ}
    {p : ℕ → AddCircle T × EuclideanSpace ℝ (Fin d)} {q : AddCircle T × PoincareSphere d}
    (hpq : Tendsto (fun k ↦ poincareEmbed T d (p k)) atTop (𝓝 q)) :
    q.2 ∈ poincareEquator d ↔ Tendsto (fun k ↦ ‖(p k).2‖) atTop atTop := by
  have hlast : Tendsto (fun k ↦ (Real.sqrt (1 + ‖(p k).2‖ ^ 2))⁻¹) atTop
      (𝓝 ((q.2 : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d))) := by
    have hcont : Continuous (fun r : AddCircle T × PoincareSphere d ↦
        (r.2 : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)) :=
      (EuclideanSpace.proj (Fin.last d)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)
    exact ((hcont.tendsto q).comp hpq).congr fun k ↦ by simp [poincareEmbed_def]
  refine ⟨fun hq ↦ ?_, fun hdiv ↦ ?_⟩
  · rw [mem_poincareEquator_iff] at hq; rw [hq] at hlast
    have hnhds : Tendsto (fun k ↦ (Real.sqrt (1 + ‖(p k).2‖ ^ 2))⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hlast, Filter.Eventually.of_forall fun _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))⟩
    have hsqrt_top : Tendsto (fun k ↦ Real.sqrt (1 + ‖(p k).2‖ ^ 2)) atTop atTop :=
      (tendsto_inv_nhdsGT_zero.comp hnhds).congr fun _ ↦ inv_inv _
    rw [Filter.tendsto_atTop] at hsqrt_top ⊢
    intro C
    filter_upwards [hsqrt_top (Real.sqrt (1 + max C 0 ^ 2))] with k hk
    by_contra hlt; push Not at hlt
    have hC0 : 0 ≤ max C 0 := le_max_right C 0
    have hlt' : ‖(p k).2‖ < max C 0 := lt_of_lt_of_le hlt (le_max_left C 0)
    exact not_le_of_gt (Real.sqrt_lt_sqrt (by positivity) (by gcongr)) hk
  · have hsqrt_top : Tendsto (fun k ↦ Real.sqrt (1 + ‖(p k).2‖ ^ 2)) atTop atTop :=
      Filter.tendsto_atTop_mono (fun k ↦ by
        calc ‖(p k).2‖ = Real.sqrt (‖(p k).2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (1 + ‖(p k).2‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)) hdiv
    exact mem_poincareEquator_iff.mpr
      (tendsto_nhds_unique hlast (tendsto_inv_atTop_zero.comp hsqrt_top))

private lemma norm_poincarePoint_sub_le (d : ℕ) (b x : EuclideanSpace ℝ (Fin d)) :
    ‖((poincarePointHomeomorph d (b + x) : PoincareSphere d) : EuclideanSpace ℝ (Fin (d + 1))) -
      ((poincarePointHomeomorph d x : PoincareSphere d) : EuclideanSpace ℝ (Fin (d + 1)))‖ ≤
      2 * ‖b‖ * ‖poincareLift d (b + x) 1‖⁻¹ := by
  rw [coe_coe_poincarePointHomeomorph_eq_norm_inv, coe_coe_poincarePointHomeomorph_eq_norm_inv]
  set u := poincareLift d (b + x) 1
  set v := poincareLift d x 1
  have hu : 0 < ‖u‖ := norm_poincareLift_one_pos d (b + x)
  have hv : 0 < ‖v‖ := norm_poincareLift_one_pos d x
  have huv : u - v = poincareLift d b 0 := by
    simpa [u, v] using (poincareLift_sub d (b + x) x 1 1).symm
  have hnorm_uv : ‖u - v‖ = ‖b‖ := by
    have hsq : ‖u - v‖ ^ 2 = ‖b‖ ^ 2 := by rw [huv, norm_poincareLift_sq]; ring
    nlinarith [norm_nonneg (u - v), norm_nonneg b]
  have hsplit : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
    rw [smul_sub, sub_smul]; abel
  have h1 : ‖‖u‖⁻¹ • (u - v)‖ = ‖b‖ * ‖u‖⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le), hnorm_uv, mul_comm]
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ ≤ ‖b‖ * ‖u‖⁻¹ := by
    have hdiff : ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by field_simp [hu.ne', hv.ne']
    rw [norm_smul, hdiff, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hu hv),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hv.ne', abs_sub_comm]
    calc |‖u‖ - ‖v‖| / ‖u‖ ≤ ‖u - v‖ / ‖u‖ := by gcongr; exact abs_norm_sub_norm_le u v
      _ = ‖b‖ * ‖u‖⁻¹ := by rw [hnorm_uv, div_eq_mul_inv]
  rw [hsplit]
  linarith [norm_add_le (‖u‖⁻¹ • (u - v)) ((‖u‖⁻¹ - ‖v‖⁻¹) • v)]

/-- Bounded-perturbation equator-trace theorem: if `S` is sandwiched fiberwise between a
subbundle `W` and a uniformly bounded perturbation `B + W`, then `closure (poincareEmbed '' S)`
and `closure (poincareEmbed '' W)` have the same intersection with the equator bundle. -/
theorem closure_poincareEmbed_inter_equator_eq_of_fiberwiseAdd_bounded {T : ℝ} {d : ℕ}
    (W : AddCircle T → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (B : AddCircle T → Set (EuclideanSpace ℝ (Fin d)))
    (S : Set (AddCircle T × EuclideanSpace ℝ (Fin d)))
    (hB : ∃ M : ℝ, ∀ τ x, x ∈ B τ → ‖x‖ ≤ M)
    (hWS : fiberBundleSet (fun τ ↦ (W τ : Set (EuclideanSpace ℝ (Fin d)))) ⊆ S)
    (hSBW : S ⊆ fiberwiseAdd (fiberBundleSet B)
      (fiberBundleSet (fun τ ↦ (W τ : Set (EuclideanSpace ℝ (Fin d)))))) :
    closure (poincareEmbed T d '' S) ∩ (Set.univ ×ˢ poincareEquator d) =
      closure (poincareEmbed T d ''
        fiberBundleSet (fun τ ↦ (W τ : Set (EuclideanSpace ℝ (Fin d))))) ∩
        (Set.univ ×ˢ poincareEquator d) := by
  refine Subset.antisymm ?_ (inter_subset_inter_left _ (closure_mono (image_mono hWS)))
  rintro q ⟨hqS, hqeq⟩
  refine ⟨?_, hqeq⟩
  obtain ⟨M₀, hM₀⟩ := hB
  let M : ℝ := max M₀ 0
  have hM : ∀ τ x, x ∈ B τ → ‖x‖ ≤ M := fun τ x hx ↦ (hM₀ τ x hx).trans (le_max_left M₀ 0)
  obtain ⟨y, hy_mem, hy_lim⟩ := mem_closure_iff_seq_limit.mp hqS
  choose p hpS hp_eq using hy_mem
  have hp_lim : Tendsto (fun k ↦ poincareEmbed T d (p k)) atTop (𝓝 q) := by
    simpa [hp_eq] using hy_lim
  have hp_div : Tendsto (fun k ↦ ‖(p k).2‖) atTop atTop :=
    (tendsto_poincareEmbed_mem_equator_iff hp_lim).mp hqeq.2
  have hdecomp : ∀ k, ∃ b x, b ∈ B (p k).1 ∧ x ∈ W (p k).1 ∧ b + x = (p k).2 := fun k ↦ by
    simpa [mem_fiberwiseAdd_iff] using hSBW (hpS k)
  choose b x hb hx hbx using hdecomp
  have hu_top : Tendsto (fun k ↦ ‖poincareLift d (b k + x k) 1‖) atTop atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ by
      rw [← hbx k, norm_poincareLift_one]
      calc ‖b k + x k‖ = Real.sqrt (‖b k + x k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (1 + ‖b k + x k‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)) hp_div
  have hdiff_zero : Tendsto (fun k ↦
      ‖((poincareEmbed T d ((p k).1, b k + x k)).2 : EuclideanSpace ℝ (Fin (d + 1))) -
        ((poincareEmbed T d ((p k).1, x k)).2 : EuclideanSpace ℝ (Fin (d + 1)))‖)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (tendsto_inv_atTop_zero.comp hu_top).const_mul (2 * M))
    have hbM : ‖b k‖ ≤ M := hM (p k).1 (b k) (hb k)
    have hinv : 0 ≤ ‖poincareLift d (b k + x k) 1‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    simp only [poincareEmbed_snd]
    nlinarith [norm_poincarePoint_sub_le d (b k) (x k)]
  have hsnd_lim : Tendsto (fun k ↦ (poincareEmbed T d ((p k).1, x k)).2) atTop (𝓝 q.2) := by
    rw [tendsto_subtype_rng]
    have hsum_lim : Tendsto (fun k ↦
        ((poincareEmbed T d ((p k).1, b k + x k)).2 : EuclideanSpace ℝ (Fin (d + 1))))
        atTop (𝓝 (q.2 : EuclideanSpace ℝ (Fin (d + 1)))) :=
      (((continuous_subtype_val.comp continuous_snd).tendsto q).comp hp_lim).congr
        fun k ↦ by simp [hbx k]
    simpa [sub_sub_cancel] using hsum_lim.sub (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_zero)
  have hfst_lim : Tendsto (fun k ↦ (poincareEmbed T d ((p k).1, x k)).1) atTop (𝓝 q.1) :=
    ((continuous_fst.tendsto q).comp hp_lim).congr fun k ↦ by simp
  exact mem_closure_of_tendsto (hfst_lim.prodMk_nhds hsnd_lim)
    (Filter.Eventually.of_forall fun k ↦ ⟨((p k).1, x k), mem_fiberBundleSet_iff.mpr (hx k), rfl⟩)

/-- For a subbundle `W` whose fibers are simultaneously nontrivial, the closure of its Poincaré
image meets the equator bundle if and only if `W 0 ≠ ⊥`. -/
theorem closure_poincareEmbed_fiberBundleSet_inter_equator_nonempty_iff {T : ℝ} {d : ℕ}
    (W : AddCircle T → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hW : ∀ τ, W τ ≠ ⊥ ↔ W 0 ≠ ⊥) :
    (closure (poincareEmbed T d ''
        fiberBundleSet (fun τ ↦ (W τ : Set (EuclideanSpace ℝ (Fin d))))) ∩
        (Set.univ ×ˢ poincareEquator d)).Nonempty ↔ W 0 ≠ ⊥ := by
  refine ⟨fun ⟨q, hqcl, hqeq⟩ hbot ↦ ?_, fun hne ↦ ?_⟩
  · have hW_bot : ∀ τ, W τ = ⊥ := fun τ ↦ not_ne_iff.mp (mt (hW τ).mp (not_not.mpr hbot))
    have himg : poincareEmbed T d ''
        fiberBundleSet (fun τ ↦ (W τ : Set (EuclideanSpace ℝ (Fin d)))) ⊆
        Set.univ ×ˢ {(poincareNorthPole d : PoincareSphere d)} := by
      rintro _ ⟨⟨τ, x⟩, hx, rfl⟩
      have hx0 : x = 0 := by simpa [mem_fiberBundleSet_iff, hW_bot τ] using hx
      subst hx0; simp [poincareEmbed_def]
    have hq_np : q.2 = (poincareNorthPole d : PoincareSphere d) :=
      (closure_minimal himg (isClosed_univ.prod isClosed_singleton) hqcl).2
    have h0 := mem_poincareEquator_iff.mp hqeq.2
    rw [hq_np, poincareNorthPole_last] at h0
    exact one_ne_zero h0
  · obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff _).mp hne
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have huW : u ∈ W 0 := (W 0).smul_mem ‖v‖⁻¹ hvW
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    let s₀ : PoincareSphere d :=
      (equatorPointHomeomorph d ⟨u, mem_sphere_zero_iff_norm.mpr hu_norm⟩).1
    refine ⟨(0, s₀), ?_, ⟨trivial, (equatorPointHomeomorph d ⟨u, _⟩).2⟩⟩
    have hlim : Tendsto (fun k : ℕ ↦ poincareEmbed T d (0, (k : ℝ) • u)) atTop (𝓝 (0, s₀)) := by
      refine tendsto_const_nhds.prodMk_nhds (tendsto_subtype_rng.mpr ?_)
      have hcoeff₁ : Tendsto (fun k : ℕ ↦ (Real.sqrt (1 + (k : ℝ) ^ 2))⁻¹ * (k : ℝ))
          atTop (𝓝 1) := by
        have hsq : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ 2) / (1 + (k : ℝ) ^ 2)) atTop (𝓝 1) := by
          have hinv : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1
              ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))
          have hsub : Tendsto (fun k : ℕ ↦ 1 - (1 + (k : ℝ) ^ 2)⁻¹) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub hinv
          rw [sub_zero] at hsub
          refine hsub.congr fun k ↦ ?_
          have hpos : (0 : ℝ) < 1 + (k : ℝ) ^ 2 := by positivity
          field_simp [hpos.ne']; ring
        have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsq
        rw [Real.sqrt_one] at hsqrt
        refine hsqrt.congr fun k ↦ ?_
        change Real.sqrt (((k : ℝ) ^ 2) / (1 + (k : ℝ) ^ 2)) = _
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg k), div_eq_inv_mul]
      have hcoeff₂ : Tendsto (fun k : ℕ ↦ (Real.sqrt (1 + (k : ℝ) ^ 2))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_mono (fun k : ℕ ↦ by
          calc (k : ℝ) = Real.sqrt ((k : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg k)).symm
            _ ≤ Real.sqrt (1 + (k : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith))
          tendsto_natCast_atTop_atTop)
      have hlin := (hcoeff₁.smul_const (poincareLift d u 0)).add
        (hcoeff₂.smul_const (poincareLift d 0 1))
      simp only [one_smul, zero_smul, add_zero] at hlin
      refine hlin.congr fun k ↦ ?_
      have hknorm : ‖(k : ℝ) • u‖ = (k : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k), hu_norm, mul_one]
      ext i; refine Fin.lastCases (by simp [hknorm]) (fun j ↦ by simp [hknorm]; ring) i
    exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦
      ⟨(0, (k : ℝ) • u), mem_fiberBundleSet_iff.mpr ((W 0).smul_mem _ huW), rfl⟩)

/-- For any subset `S ⊆ AddCircle T × ℝ^d`, the closure of `poincareEmbed T d '' S` lies in the
open upper-hemisphere bundle if and only if it is disjoint from the equator bundle. -/
theorem closure_poincareEmbed_subset_upperHemisphere_iff_inter_equator_eq_empty
    {T : ℝ} {d : ℕ} (S : Set (AddCircle T × EuclideanSpace ℝ (Fin d))) :
    closure (poincareEmbed T d '' S) ⊆
        Set.univ ×ˢ (poincareUpperHemisphere d : Set (PoincareSphere d)) ↔
      closure (poincareEmbed T d '' S) ∩ (Set.univ ×ˢ poincareEquator d) = ∅ := by
  refine ⟨fun hsub ↦ Set.eq_empty_iff_forall_notMem.mpr fun q ⟨hqcl, hqeq⟩ ↦
      (mem_poincareUpperHemisphere_iff.mp (hsub hqcl).2).ne' (mem_poincareEquator_iff.mp hqeq.2),
    fun hemp q hqcl ↦ ⟨trivial, mem_poincareUpperHemisphere_iff.mpr ?_⟩⟩
  have hnonneg : 0 ≤ (q.2 : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) := by
    refine closure_upperHemisphere_subset d (closure_mono ?_
      (mem_closure_image continuous_snd.continuousAt hqcl))
    rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
    exact ⟨poincarePointHomeomorph d p.2, trivial, rfl⟩
  have hne : (q.2 : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) ≠ 0 := fun h0 ↦ by
    have hmem : q ∈ closure (poincareEmbed T d '' S) ∩ (Set.univ ×ˢ poincareEquator d) :=
      ⟨hqcl, trivial, mem_poincareEquator_iff.mpr h0⟩
    rw [hemp] at hmem; exact hmem
  exact lt_of_le_of_ne hnonneg hne.symm

/-- For positive period `T`, a subset `S ⊆ AddCircle T × ℝ^d` is bounded if and only if the
closure of `poincareEmbed T d '' S` is contained in `AddCircle T × poincareUpperHemisphere d`. -/
theorem isBounded_iff_closure_poincareEmbed_subset_upperHemisphere
    {T : ℝ} [Fact (0 < T)] {d : ℕ} (S : Set (AddCircle T × EuclideanSpace ℝ (Fin d))) :
    Bornology.IsBounded S ↔
      closure (poincareEmbed T d '' S) ⊆
        Set.univ ×ˢ (poincareUpperHemisphere d : Set (PoincareSphere d)) := by
  refine ⟨fun hS ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨M₀, hM₀⟩ := hS.exists_norm_le
    let M : ℝ := max M₀ 0
    have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
    have hpos : 0 < (Real.sqrt (1 + M ^ 2))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hcl : IsClosed {q : AddCircle T × PoincareSphere d |
        (Real.sqrt (1 + M ^ 2))⁻¹ ≤ (q.2 : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)} :=
      isClosed_le continuous_const ((EuclideanSpace.proj (Fin.last d)).continuous.comp
        (continuous_subtype_val.comp continuous_snd))
    refine fun q hqcl ↦ ⟨trivial, mem_poincareUpperHemisphere_iff.mpr
      (lt_of_lt_of_le hpos (closure_minimal ?_ hcl hqcl))⟩
    rintro _ ⟨p, hp, rfl⟩
    have hpM : ‖p.2‖ ≤ M := ((norm_snd_le p).trans (hM₀ p hp)).trans (le_max_left M₀ 0)
    simp only [Set.mem_ofPred_eq, poincareEmbed_snd, coe_coe_poincarePointHomeomorph_apply,
      PiLp.smul_apply, smul_eq_mul, poincareLift_last, mul_one]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by gcongr))
  · rw [closure_poincareEmbed_subset_upperHemisphere_iff_inter_equator_eq_empty] at hsub
    have hS2 : Bornology.IsBounded (Prod.snd '' S) := by
      by_contra hunb
      rw [Metric.isBounded_iff_subset_closedBall 0] at hunb
      have hex : ∀ k : ℕ, ∃ p ∈ S, (k : ℝ) < ‖p.2‖ := fun k ↦ by
        obtain ⟨_, ⟨p, hpS, rfl⟩, hy⟩ := Set.not_subset.mp (mt (fun h ↦ h) (by
          intro hk; exact hunb ⟨k, hk⟩))
        rw [mem_closedBall_zero_iff, not_le] at hy
        exact ⟨p, hpS, hy⟩
      choose p hpS hpk using hex
      obtain ⟨q, -, φ, hφ_mono, hφ_lim⟩ :=
        isCompact_univ.tendsto_subseq fun k ↦ mem_univ (poincareEmbed T d (p k))
      have hdiv : Tendsto (fun k ↦ ‖(p (φ k)).2‖) atTop atTop :=
        Filter.tendsto_atTop_mono (fun k ↦ (Nat.cast_le.mpr (hφ_mono.id_le k)).trans (hpk (φ k)).le)
          tendsto_natCast_atTop_atTop
      have hmem : q ∈ closure (poincareEmbed T d '' S) ∩ (Set.univ ×ˢ poincareEquator d) :=
        ⟨mem_closure_of_tendsto hφ_lim
          (Filter.Eventually.of_forall fun k ↦ ⟨p (φ k), hpS (φ k), rfl⟩),
          trivial, (tendsto_poincareEmbed_mem_equator_iff hφ_lim).mpr hdiv⟩
      rw [hsub] at hmem; exact hmem
    exact ((Bornology.IsBounded.all (Set.univ : Set (AddCircle T))).prod hS2).subset
      fun p hp ↦ ⟨trivial, p, hp, rfl⟩

end EquatorLimits

end Papers.arxiv_2212_05308
