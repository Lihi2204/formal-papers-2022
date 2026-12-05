module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Michael Leinert, Alan Stoneham,
   "The Banach algebras $AC(\sigma)$ and $BV(\sigma)$", arXiv:2206.00986,
   https://arxiv.org/abs/2206.00986, DOI: https://doi.org/10.1007/s00025-022-01788-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Side
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Planar Affine Lines and Variation Factors

Foundational geometric infrastructure in `ℂ` for planar bounded variation (`arXiv:2206.00986v1`):
affine planar lines, orthogonal projections, unit normals, crossing segments of finite point lists,
line and global variation factors `vfLine` and `vf`, projected lists, piecewise affine curve
parameterization, and line preimages $L(S, \ell)$.

## Main declarations

* `PlanarLine`, `PlanarLine.mkOfPointDir`, `PlanarLine.SOppSide`, `PlanarLine.proj`,
  `PlanarLine.horizontal`, `PlanarLine.vertical`, `PlanarLine.realAxis`, `PlanarLine.imagAxis`,
  `PlanarLine.throughPair`, `PlanarLine.map`, `PlanarLine.exists_unit_normal`:
  affine lines in `ℂ`, strict opposite-side relation, orthogonal projection, standard constructors,
  affine equivalence transport, and unit-normal characterization.
* `IsCrossingSegment`, `vfLine`, `vf`, `projList`, `piecewiseLinearCurve`, `curveLinePreimage`:
  crossing segments of finite point lists in `ℂ`, line and global variation factors, orthogonal list
  projection, piecewise affine curve parameterization, and line preimage sets $L(S, \ell)$.

## Source correspondence

* `acbv-sigma-arxiv_A.tex` (`arXiv:2206.00986v1`):
  * `defn:x-seg`: `PlanarLine`, `IsCrossingSegment`, `vfLine`, `vf`, `projList`,
    `piecewiseLinearCurve`, `curveLinePreimage`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_00986

noncomputable section

open Filter Set Topology

/-! ### Planar affine lines -/

/-- A line in the complex plane `ℂ`, modeled as a `1`-dimensional real affine subspace. -/
@[ext]
structure PlanarLine where
  /-- Underlying `1`-dimensional real affine subspace of `ℂ`. -/
  toAffineSubspace : AffineSubspace ℝ ℂ
  /-- Witness that `toAffineSubspace` is spanned in direction by a single nonzero vector. -/
  exists_point_dir :
    ∃ p v : ℂ, v ≠ 0 ∧ toAffineSubspace = AffineSubspace.mk' p (Submodule.span ℝ {v})

namespace PlanarLine

/-- Membership of points of `ℂ` in a planar line `ℓ`. -/
instance instSetLike : SetLike PlanarLine ℂ where
  coe ℓ := (ℓ.toAffineSubspace : Set ℂ)
  coe_injective := fun ℓ₁ ℓ₂ h ↦ by ext1; exact SetLike.coe_injective h

@[simp, grind =]
theorem mem_toAffineSubspace {ℓ : PlanarLine} {z : ℂ} : z ∈ ℓ.toAffineSubspace ↔ z ∈ ℓ := Iff.rfl

@[simp]
theorem coe_toAffineSubspace (ℓ : PlanarLine) : (ℓ.toAffineSubspace : Set ℂ) = (ℓ : Set ℂ) := rfl

/-- Parametric point-direction characterization of membership in a planar line `ℓ`. -/
theorem exists_mem_and_dir (ℓ : PlanarLine) :
    ∃ p v : ℂ, p ∈ ℓ ∧ v ≠ 0 ∧ ∀ z : ℂ, z ∈ ℓ ↔ ∃ t : ℝ, z = p + t • v := by
  obtain ⟨p, v, hv, hℓ⟩ := ℓ.exists_point_dir
  refine ⟨p, v, ?_, hv, fun z ↦ ?_⟩
  · rw [← mem_toAffineSubspace, hℓ]; exact AffineSubspace.self_mem_mk' p _
  · rw [← mem_toAffineSubspace, hℓ, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩, fun ⟨t, hz⟩ ↦ ⟨t, ?_⟩⟩
    · rw [vsub_eq_sub] at ht; rw [ht]; abel
    · rw [hz, vsub_eq_sub, add_sub_cancel_left]

/-- Every planar line is nonempty as a subtype of `ℂ`. -/
instance instNonemptyElem (ℓ : PlanarLine) : Nonempty ℓ.toAffineSubspace := by
  obtain ⟨p, _, hp, _, _⟩ := ℓ.exists_mem_and_dir
  exact ⟨⟨p, hp⟩⟩

/-- Every planar line is nonempty as a subset of `ℂ`. -/
theorem nonempty_coe (ℓ : PlanarLine) : (ℓ : Set ℂ).Nonempty := by
  obtain ⟨p, _, hp, _, _⟩ := ℓ.exists_mem_and_dir
  exact ⟨p, hp⟩

/-- Construct a planar line passing through `p : ℂ` with nonzero direction vector `v : ℂ`. -/
def mkOfPointDir (p : ℂ) {v : ℂ} (hv : v ≠ 0) : PlanarLine where
  toAffineSubspace := AffineSubspace.mk' p (Submodule.span ℝ {v})
  exists_point_dir := ⟨p, v, hv, rfl⟩

@[simp, grind =]
theorem toAffineSubspace_mkOfPointDir (p : ℂ) {v : ℂ} (hv : v ≠ 0) :
    (mkOfPointDir p hv).toAffineSubspace = AffineSubspace.mk' p (Submodule.span ℝ {v}) := rfl

@[simp, grind =]
theorem mem_mkOfPointDir {p v z : ℂ} (hv : v ≠ 0) :
    z ∈ mkOfPointDir p hv ↔ ∃ t : ℝ, z = p + t • v := by
  rw [← mem_toAffineSubspace, toAffineSubspace_mkOfPointDir, AffineSubspace.mem_mk',
    Submodule.mem_span_singleton]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩, fun ⟨t, hz⟩ ↦ ⟨t, ?_⟩⟩
  · rw [vsub_eq_sub] at ht; rw [ht]; abel
  · rw [hz, vsub_eq_sub, add_sub_cancel_left]

/-- Two points `x, y : ℂ` lie strictly on opposite sides of the planar line `ℓ`. -/
def SOppSide (ℓ : PlanarLine) (x y : ℂ) : Prop :=
  ℓ.toAffineSubspace.SOppSide x y

@[simp, grind =]
theorem sOppSide_iff (ℓ : PlanarLine) (x y : ℂ) :
    ℓ.SOppSide x y ↔ ℓ.toAffineSubspace.SOppSide x y := Iff.rfl

/-- Symmetry of the strict opposite-side relation across a planar line. -/
theorem SOppSide.symm {ℓ : PlanarLine} {x y : ℂ} (h : ℓ.SOppSide x y) : ℓ.SOppSide y x :=
  AffineSubspace.SOppSide.symm h

theorem sOppSide_comm {ℓ : PlanarLine} {x y : ℂ} : ℓ.SOppSide x y ↔ ℓ.SOppSide y x :=
  AffineSubspace.sOppSide_comm

theorem SOppSide.left_notMem {ℓ : PlanarLine} {x y : ℂ} (h : ℓ.SOppSide x y) : x ∉ ℓ :=
  AffineSubspace.SOppSide.left_notMem h

theorem SOppSide.right_notMem {ℓ : PlanarLine} {x y : ℂ} (h : ℓ.SOppSide x y) : y ∉ ℓ :=
  AffineSubspace.SOppSide.right_notMem h

/-- Orthogonal projection of `ℂ` onto the planar line `ℓ` as a real affine map. -/
def proj (ℓ : PlanarLine) : ℂ →ᵃ[ℝ] ℂ :=
  let x₀ : ℂ := (Classical.arbitrary ℓ.toAffineSubspace : ℂ)
  (AffineEquiv.vaddConst ℝ x₀).toAffineMap.comp
    (ℓ.toAffineSubspace.direction.starProjection.toLinearMap.toAffineMap.comp
      (AffineEquiv.vaddConst ℝ x₀).symm.toAffineMap)

/-- Formula for `ℓ.proj z` relative to any basepoint `p ∈ ℓ`. -/
theorem proj_apply_of_mem {ℓ : PlanarLine} {p : ℂ} (hp : p ∈ ℓ) (z : ℂ) :
    ℓ.proj z = ℓ.toAffineSubspace.direction.starProjection (z - p) + p := by
  set x₀ : ℂ := (Classical.arbitrary ℓ.toAffineSubspace : ℂ)
  have hx₀ : x₀ ∈ ℓ.toAffineSubspace := (Classical.arbitrary ℓ.toAffineSubspace).2
  have hxp : x₀ - p ∈ ℓ.toAffineSubspace.direction :=
    ℓ.toAffineSubspace.vsub_mem_direction hx₀ hp
  have hproj_xp : ℓ.toAffineSubspace.direction.starProjection (x₀ - p) = x₀ - p :=
    (Submodule.starProjection_eq_self_iff).mpr hxp
  have hsub : z - p = (z - x₀) + (x₀ - p) := by abel
  change ℓ.toAffineSubspace.direction.starProjection (z - x₀) + x₀ = _
  rw [hsub, map_add, hproj_xp]; abel

/-- The orthogonal projection `ℓ.proj z` always lies on `ℓ`. -/
@[simp]
theorem proj_mem (ℓ : PlanarLine) (z : ℂ) : ℓ.proj z ∈ ℓ := by
  obtain ⟨p, hp⟩ := ℓ.nonempty_coe
  rw [proj_apply_of_mem hp, ← mem_toAffineSubspace]
  exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.starProjection_apply_mem _ _) hp

/-- The residual `z - ℓ.proj z` is orthogonal to the direction of `ℓ`. -/
theorem sub_proj_mem_orthogonal (ℓ : PlanarLine) (z : ℂ) :
    z - ℓ.proj z ∈ ℓ.toAffineSubspace.directionᗮ := by
  obtain ⟨p, hp⟩ := ℓ.nonempty_coe
  rw [proj_apply_of_mem hp]
  have h : z - (ℓ.toAffineSubspace.direction.starProjection (z - p) + p) =
      (z - p) - ℓ.toAffineSubspace.direction.starProjection (z - p) := by abel
  rw [h]
  exact Submodule.sub_starProjection_mem_orthogonal (z - p)

/-- Characterization of `ℓ.proj z = q` by membership and orthogonality. -/
theorem proj_eq_iff {ℓ : PlanarLine} {z q : ℂ} :
    ℓ.proj z = q ↔ q ∈ ℓ ∧ z - q ∈ ℓ.toAffineSubspace.directionᗮ := by
  refine ⟨fun h ↦ ⟨h ▸ ℓ.proj_mem z, h ▸ ℓ.sub_proj_mem_orthogonal z⟩, fun ⟨hq, horth⟩ ↦ ?_⟩
  rw [proj_apply_of_mem hq]
  have h0 : ℓ.toAffineSubspace.direction.starProjection (z - q) = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) (by simpa using horth)
  rw [h0, zero_add]

@[simp]
theorem proj_eq_self_iff {ℓ : PlanarLine} {z : ℂ} : ℓ.proj z = z ↔ z ∈ ℓ := by
  rw [proj_eq_iff, sub_self]
  exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, Submodule.zero_mem _⟩⟩

@[simp, grind =]
theorem proj_idem (ℓ : PlanarLine) (z : ℂ) : ℓ.proj (ℓ.proj z) = ℓ.proj z :=
  proj_eq_self_iff.mpr (ℓ.proj_mem z)

/-- Orthogonal projection onto a planar line is nonexpansive (`1`-Lipschitz). -/
theorem norm_proj_sub_le (ℓ : PlanarLine) (z w : ℂ) : ‖ℓ.proj z - ℓ.proj w‖ ≤ ‖z - w‖ := by
  obtain ⟨p, hp⟩ := ℓ.nonempty_coe
  rw [proj_apply_of_mem hp z, proj_apply_of_mem hp w, add_sub_add_right_eq_sub, ← map_sub,
    show (z - p) - (w - p) = z - w by abel]
  exact ℓ.toAffineSubspace.direction.norm_starProjection_apply_le (z - w)

/-- The horizontal line `{z : ℂ | z.im = y}` at height `y : ℝ`. -/
def horizontal (y : ℝ) : PlanarLine :=
  mkOfPointDir ((y : ℂ) * Complex.I) one_ne_zero

@[simp, grind =]
theorem mem_horizontal {y : ℝ} {z : ℂ} : z ∈ horizontal y ↔ z.im = y := by
  rw [horizontal, mem_mkOfPointDir]
  refine ⟨fun ⟨t, hz⟩ ↦ ?_, fun hy ↦ ⟨z.re, ?_⟩⟩
  · simp [hz]
  · apply Complex.ext <;> simp [hy]

/-- The vertical line `{z : ℂ | z.re = x}` at abscissa `x : ℝ`. -/
def vertical (x : ℝ) : PlanarLine :=
  mkOfPointDir (x : ℂ) Complex.I_ne_zero

@[simp, grind =]
theorem mem_vertical {x : ℝ} {z : ℂ} : z ∈ vertical x ↔ z.re = x := by
  rw [vertical, mem_mkOfPointDir]
  refine ⟨fun ⟨t, hz⟩ ↦ ?_, fun hx ↦ ⟨z.im, ?_⟩⟩
  · simp [hz]
  · apply Complex.ext <;> simp [hx]

/-- The real axis `{z : ℂ | z.im = 0}` as a planar line. -/
def realAxis : PlanarLine := horizontal 0

@[simp, grind =]
theorem mem_realAxis {z : ℂ} : z ∈ realAxis ↔ z.im = 0 := mem_horizontal

@[simp, grind =]
theorem realAxis_proj (z : ℂ) : realAxis.proj z = (z.re : ℂ) := by
  rw [proj_eq_iff]
  refine ⟨by simp, ?_⟩
  rw [realAxis, horizontal, toAffineSubspace_mkOfPointDir, AffineSubspace.direction_mk',
    Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [Complex.inner]

/-- The imaginary axis `{z : ℂ | z.re = 0}` as a planar line. -/
def imagAxis : PlanarLine := vertical 0

@[simp, grind =]
theorem mem_imagAxis {z : ℂ} : z ∈ imagAxis ↔ z.re = 0 := mem_vertical

@[simp, grind =]
theorem imagAxis_proj (z : ℂ) : imagAxis.proj z = (z.im : ℂ) * Complex.I := by
  rw [proj_eq_iff]
  refine ⟨by simp, ?_⟩
  rw [imagAxis, vertical, toAffineSubspace_mkOfPointDir, AffineSubspace.direction_mk',
    Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [Complex.inner]

/-- Default inhabited instance on `PlanarLine` given by `realAxis`. -/
instance instInhabited : Inhabited PlanarLine := ⟨realAxis⟩

/-- The planar line passing through two distinct points `p ≠ q` in `ℂ`. -/
def throughPair {p q : ℂ} (hpq : p ≠ q) : PlanarLine :=
  mkOfPointDir p (sub_ne_zero.mpr hpq.symm)

@[simp]
theorem left_mem_throughPair {p q : ℂ} (hpq : p ≠ q) : p ∈ throughPair hpq := by
  rw [throughPair, mem_mkOfPointDir]
  exact ⟨0, by simp⟩

@[simp]
theorem right_mem_throughPair {p q : ℂ} (hpq : p ≠ q) : q ∈ throughPair hpq := by
  rw [throughPair, mem_mkOfPointDir]
  exact ⟨1, by simp⟩

/-- The underlying affine subspace of `throughPair hpq` is `affineSpan ℝ {p, q}`. -/
theorem throughPair_toAffineSubspace {p q : ℂ} (hpq : p ≠ q) :
    (throughPair hpq).toAffineSubspace = affineSpan ℝ ({p, q} : Set ℂ) := by
  apply le_antisymm
  · intro z hz
    rw [mem_toAffineSubspace, throughPair, mem_mkOfPointDir] at hz
    obtain ⟨t, rfl⟩ := hz
    have hline : p + t • (q - p) = AffineMap.lineMap p q t := by
      rw [AffineMap.lineMap_apply_module']; abel
    rw [hline]
    exact AffineMap.lineMap_mem t (mem_affineSpan ℝ (by simp)) (mem_affineSpan ℝ (by simp))
  · rw [affineSpan_le]
    rintro z (rfl | rfl)
    · exact left_mem_throughPair hpq
    · exact right_mem_throughPair hpq

/-- Transport of planar lines along an invertible real affine transformation of `ℂ`. -/
def map (ϕ : ℂ ≃ᵃ[ℝ] ℂ) : PlanarLine ≃ PlanarLine where
  toFun ℓ :=
    { toAffineSubspace := ℓ.toAffineSubspace.map ϕ.toAffineMap
      exists_point_dir := by
        obtain ⟨p, v, hv, hℓ⟩ := ℓ.exists_point_dir
        refine ⟨ϕ p, ϕ.linear v, ϕ.linear.map_ne_zero_iff.mpr hv, ?_⟩
        rw [hℓ, AffineSubspace.map_mk', Submodule.map_span, Set.image_singleton]
        rfl }
  invFun ℓ :=
    { toAffineSubspace := ℓ.toAffineSubspace.map ϕ.symm.toAffineMap
      exists_point_dir := by
        obtain ⟨p, v, hv, hℓ⟩ := ℓ.exists_point_dir
        refine ⟨ϕ.symm p, ϕ.symm.linear v, ϕ.symm.linear.map_ne_zero_iff.mpr hv, ?_⟩
        rw [hℓ, AffineSubspace.map_mk', Submodule.map_span, Set.image_singleton]
        rfl }
  left_inv ℓ := by
    ext z
    change z ∈ (ℓ.toAffineSubspace.map ϕ.toAffineMap).map ϕ.symm.toAffineMap ↔ z ∈ ℓ
    simp [AffineSubspace.mem_map]
  right_inv ℓ := by
    ext z
    change z ∈ (ℓ.toAffineSubspace.map ϕ.symm.toAffineMap).map ϕ.toAffineMap ↔ z ∈ ℓ
    refine ⟨?_, fun hz ↦ ⟨ϕ.symm z, ⟨z, hz, rfl⟩, ϕ.apply_symm_apply z⟩⟩
    rintro ⟨w, ⟨u, hu, rfl⟩, hwz⟩
    change ϕ (ϕ.symm u) = z at hwz
    rw [ϕ.apply_symm_apply] at hwz
    rw [← hwz]; exact hu

@[simp, grind =]
theorem toAffineSubspace_map (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (ℓ : PlanarLine) :
    (map ϕ ℓ).toAffineSubspace = ℓ.toAffineSubspace.map ϕ.toAffineMap := rfl

@[simp, grind =]
theorem map_symm (ϕ : ℂ ≃ᵃ[ℝ] ℂ) : (map ϕ).symm = map ϕ.symm := rfl

@[simp, grind =]
theorem mem_map {ϕ : ℂ ≃ᵃ[ℝ] ℂ} {ℓ : PlanarLine} {z : ℂ} :
    z ∈ map ϕ ℓ ↔ ϕ.symm z ∈ ℓ := by
  rw [← mem_toAffineSubspace, toAffineSubspace_map]
  refine ⟨fun ⟨w, hw, hwz⟩ ↦ ?_, fun h ↦ ⟨ϕ.symm z, h, ϕ.apply_symm_apply z⟩⟩
  rw [← hwz]; simpa using hw

theorem apply_mem_map {ϕ : ℂ ≃ᵃ[ℝ] ℂ} {ℓ : PlanarLine} {z : ℂ} :
    ϕ z ∈ map ϕ ℓ ↔ z ∈ ℓ := by
  rw [mem_map, ϕ.symm_apply_apply]

theorem sOppSide_map_iff {ϕ : ℂ ≃ᵃ[ℝ] ℂ} {ℓ : PlanarLine} {x y : ℂ} :
    (map ϕ ℓ).SOppSide (ϕ x) (ϕ y) ↔ ℓ.SOppSide x y := by
  rw [sOppSide_iff, toAffineSubspace_map, AffineEquiv.sOppSide_map_iff, sOppSide_iff]

/-- Normal-functional characterization of a planar line `ℓ` and its strict opposite-side relation:
there exist a unit normal `u : ℂ` (`‖u‖ = 1`) and `c : ℝ` such that `ℓ = {z | inner ℝ u z = c}` and
`ℓ.SOppSide x y ↔ (inner ℝ u x - c) * (inner ℝ u y - c) < 0`. -/
theorem exists_unit_normal (ℓ : PlanarLine) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ c : ℝ,
      (∀ z : ℂ, z ∈ ℓ ↔ inner ℝ u z = c) ∧
      (∀ x y : ℂ, ℓ.SOppSide x y ↔ (inner ℝ u x - c) * (inner ℝ u y - c) < 0) := by
  obtain ⟨p, v, hv, hℓ⟩ := ℓ.exists_point_dir
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : ℂ := ‖v‖⁻¹ • v
  let u : ℂ := Complex.I * e
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
  have hu_norm : ‖u‖ = 1 := by simp [u, he_norm]
  have he_sq : e.re ^ 2 + e.im ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq e
    rw [he_norm, one_pow, Complex.normSq_apply] at hns
    nlinarith
  have hdecomp : ∀ w : ℂ, w = (inner ℝ e w) • e + (inner ℝ u w) • u := fun w ↦ by
    apply Complex.ext
    · simp only [Complex.inner, u, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.add_re, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      calc w.re = w.re * (e.re ^ 2 + e.im ^ 2) := by rw [he_sq, mul_one]
        _ = _ := by ring
    · simp only [Complex.inner, u, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      calc w.im = w.im * (e.re ^ 2 + e.im ^ 2) := by rw [he_sq, mul_one]
        _ = _ := by ring
  have hue : inner ℝ u e = 0 := by simp [Complex.inner, u]; ring
  let c : ℝ := inner ℝ u p
  have hmem : ∀ z : ℂ, z ∈ ℓ ↔ inner ℝ u z = c := fun z ↦ by
    rw [← mem_toAffineSubspace, hℓ, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hiz ↦ ?_⟩
    · have hzp : z = p + t • v := by rw [vsub_eq_sub] at ht; rw [ht]; abel
      have huv : inner ℝ u v = 0 := by
        have hv_eq : v = ‖v‖ • e := by simp only [e, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
        rw [hv_eq, real_inner_smul_right, hue, mul_zero]
      rw [hzp, inner_add_right, real_inner_smul_right, huv, mul_zero, add_zero]
    · refine ⟨inner ℝ e (z - p) * ‖v‖⁻¹, ?_⟩
      have h0 : inner ℝ u (z - p) = 0 := by rw [inner_sub_right, hiz]; exact sub_self c
      have hd := hdecomp (z - p)
      rw [h0, zero_smul, add_zero] at hd
      rw [vsub_eq_sub]
      calc (inner ℝ e (z - p) * ‖v‖⁻¹) • v
          = inner ℝ e (z - p) • (‖v‖⁻¹ • v) := mul_smul _ _ v
        _ = z - p := hd.symm
  refine ⟨u, hu_norm, c, hmem, fun x y ↦ ?_⟩
  constructor
  · rintro ⟨⟨p₁, hp₁, p₂, hp₂, hray⟩, hx, hy⟩
    have hp₁c : inner ℝ u p₁ = c := (hmem p₁).mp hp₁
    have hp₂c : inner ℝ u p₂ = c := (hmem p₂).mp hp₂
    have hsx_ne : inner ℝ u x - c ≠ 0 := sub_ne_zero.mpr ((hmem x).not.mp hx)
    have hsy_ne : inner ℝ u y - c ≠ 0 := sub_ne_zero.mpr ((hmem y).not.mp hy)
    have hray_real : SameRay ℝ (inner ℝ u (x -ᵥ p₁)) (inner ℝ u (p₂ -ᵥ y)) :=
      hray.map (innerSL ℝ u).toLinearMap
    rw [vsub_eq_sub, vsub_eq_sub, inner_sub_right, inner_sub_right, hp₁c, hp₂c,
      show c - inner ℝ u y = -(inner ℝ u y - c) by ring] at hray_real
    rcases hray_real with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, heq⟩
    · exact absurd h0 hsx_ne
    · exact absurd (neg_eq_zero.mp h0) hsy_ne
    · simp only [smul_eq_mul] at heq
      have hpos : 0 < (r₁ * (inner ℝ u x - c)) * (r₂ * -(inner ℝ u y - c)) := by
        rw [heq]
        exact mul_self_pos.mpr (mul_ne_zero hr₂.ne' (neg_ne_zero.mpr hsy_ne))
      have hpos2 : 0 < (r₁ * r₂) * ((inner ℝ u x - c) * -(inner ℝ u y - c)) := by
        linarith
      have hdiv : 0 < (inner ℝ u x - c) * -(inner ℝ u y - c) :=
        pos_of_mul_pos_right hpos2 (mul_pos hr₁ hr₂).le
      linarith
  · intro hneg
    have hsx_ne : inner ℝ u x - c ≠ 0 := fun h ↦ by rw [h, zero_mul] at hneg; exact lt_irrefl 0 hneg
    have hsy_ne : inner ℝ u y - c ≠ 0 := fun h ↦ by rw [h, mul_zero] at hneg; exact lt_irrefl 0 hneg
    have hx : x ∉ ℓ := (hmem x).not.mpr (sub_ne_zero.mp hsx_ne)
    have hy : y ∉ ℓ := (hmem y).not.mpr (sub_ne_zero.mp hsy_ne)
    let px : ℂ := p + (inner ℝ e (x - p)) • e
    let py : ℂ := p + (inner ℝ e (y - p)) • e
    have hpx : px ∈ ℓ := (hmem px).mpr (by
      change inner ℝ u (p + (inner ℝ e (x - p)) • e) = c
      rw [inner_add_right, real_inner_smul_right, hue, mul_zero, add_zero])
    have hpy : py ∈ ℓ := (hmem py).mpr (by
      change inner ℝ u (p + (inner ℝ e (y - p)) • e) = c
      rw [inner_add_right, real_inner_smul_right, hue, mul_zero, add_zero])
    have hxp : x -ᵥ px = (inner ℝ u x - c) • u := by
      have hd := hdecomp (x - p)
      rw [vsub_eq_sub, show x - px = (x - p) - (inner ℝ e (x - p)) • e by dsimp [px]; abel]
      nth_rw 1 [hd]
      rw [add_sub_cancel_left, inner_sub_right]
    have hyp : py -ᵥ y = (-(inner ℝ u y - c)) • u := by
      have hd := hdecomp (y - p)
      rw [vsub_eq_sub, show py - y = (inner ℝ e (y - p)) • e - (y - p) by dsimp [py]; abel]
      nth_rw 2 [hd]
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, inner_sub_right, neg_smul]
    refine ⟨⟨px, hpx, py, hpy, ?_⟩, hx, hy⟩
    rw [hxp, hyp]
    rcases lt_or_gt_of_ne hsx_ne with hsx | hsx
    · have hsy : 0 < inner ℝ u y - c := by nlinarith
      have h1 : (inner ℝ u x - c) • u = (-(inner ℝ u x - c)) • (-u) := by
        rw [neg_smul, smul_neg, neg_neg]
      have h2 : (-(inner ℝ u y - c)) • u = (inner ℝ u y - c) • (-u) := by rw [neg_smul, smul_neg]
      rw [h1, h2]
      exact (SameRay.rfl.nonneg_smul_left (by linarith)).nonneg_smul_right hsy.le
    · have hsy : inner ℝ u y - c < 0 := by nlinarith
      exact (SameRay.rfl.nonneg_smul_left hsx.le).nonneg_smul_right (by linarith)

/-- Explicit opposite-side criterion for a vertical line `{z | z.re = r}`. -/
theorem vertical_sOppSide_iff (r : ℝ) (w w' : ℂ) :
    (vertical r).SOppSide w w' ↔ (w.re - r) * (w'.re - r) < 0 := by
  obtain ⟨u, hu, c, hmem, hopp⟩ := (vertical r).exists_unit_normal
  rw [hopp]
  have hp : (r : ℂ) ∈ vertical r := by simp
  have hpI : (r : ℂ) + Complex.I ∈ vertical r := by simp
  have hc : inner ℝ u (r : ℂ) = c := (hmem _).mp hp
  have huI : inner ℝ u Complex.I = 0 := by
    have h1 := (hmem _).mp hpI
    rw [inner_add_right, hc] at h1; linarith
  have hiu : u.im = 0 := by simpa [Complex.inner] using huI
  have hru_sq : u.re ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq u
    rw [hu, one_pow, Complex.normSq_apply, hiu] at hns; nlinarith
  have hval : ∀ z : ℂ, inner ℝ u z - c = u.re * (z.re - r) := fun z ↦ by
    rw [← hc, ← inner_sub_right]; simp [Complex.inner, hiu]; ring
  rw [hval w, hval w', show u.re * (w.re - r) * (u.re * (w'.re - r)) =
    u.re ^ 2 * ((w.re - r) * (w'.re - r)) by ring, hru_sq, one_mul]

/-- Explicit opposite-side criterion for a horizontal line `{z | z.im = r}`. -/
theorem horizontal_sOppSide_iff (r : ℝ) (w w' : ℂ) :
    (horizontal r).SOppSide w w' ↔ (w.im - r) * (w'.im - r) < 0 := by
  obtain ⟨u, hu, c, hmem, hopp⟩ := (horizontal r).exists_unit_normal
  rw [hopp]
  have hp : (r : ℂ) * Complex.I ∈ horizontal r := by simp
  have hp1 : (r : ℂ) * Complex.I + 1 ∈ horizontal r := by simp
  have hc : inner ℝ u ((r : ℂ) * Complex.I) = c := (hmem _).mp hp
  have hu1 : inner ℝ u 1 = 0 := by
    have h1 := (hmem _).mp hp1
    rw [inner_add_right, hc] at h1; linarith
  have hru : u.re = 0 := by simpa [Complex.inner] using hu1
  have hiu_sq : u.im ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq u
    rw [hu, one_pow, Complex.normSq_apply, hru] at hns; nlinarith
  have hval : ∀ z : ℂ, inner ℝ u z - c = u.im * (z.im - r) := fun z ↦ by
    rw [← hc, ← inner_sub_right]; simp [Complex.inner, hru]; ring
  rw [hval w, hval w', show u.im * (w.im - r) * (u.im * (w'.im - r)) =
    u.im ^ 2 * ((w.im - r) * (w'.im - r)) by ring, hiu_sq, one_mul]

end PlanarLine

/-! ### Crossing segments, variation factor, and curve preimages -/

/-- The `j`-th segment `[S[j], S[j + 1]]` of a point list `S : List ℂ` is a crossing segment on a
planar line `ℓ` if `j + 1 < S.length` and either `S[j], S[j + 1]` lie strictly on opposite sides of
`ℓ`, or `j = 0 ∧ S[0] ∈ ℓ`, or `S[j] ∉ ℓ ∧ S[j + 1] ∈ ℓ`. -/
def IsCrossingSegment (S : List ℂ) (ℓ : PlanarLine) (j : ℕ) : Prop :=
  ∃ hj : j + 1 < S.length,
    ℓ.SOppSide S[j] S[j + 1] ∨ (j = 0 ∧ S[j] ∈ ℓ) ∨ (S[j] ∉ ℓ ∧ S[j + 1] ∈ ℓ)

@[simp, grind =]
theorem isCrossingSegment_iff (S : List ℂ) (ℓ : PlanarLine) (j : ℕ) :
    IsCrossingSegment S ℓ j ↔
      ∃ hj : j + 1 < S.length,
        ℓ.SOppSide S[j] S[j + 1] ∨ (j = 0 ∧ S[j] ∈ ℓ) ∨ (S[j] ∉ ℓ ∧ S[j + 1] ∈ ℓ) :=
  Iff.rfl

/-- Number of crossing segments `vf(S, ℓ)` of a finite list `S : List ℂ` on a planar line `ℓ`,
with `vf([], ℓ) = 0` and `vf([x₀], ℓ) = 1` if `x₀ ∈ ℓ` (`0` otherwise). -/
def vfLine (S : List ℂ) (ℓ : PlanarLine) : ℕ := by
  classical
  exact match S with
    | [] => 0
    | [x₀] => if x₀ ∈ ℓ then 1 else 0
    | _ :: _ :: _ =>
        (Finset.univ.filter fun j : Fin (S.length - 1) ↦ IsCrossingSegment S ℓ j.val).card

@[simp, grind =]
theorem vfLine_nil (ℓ : PlanarLine) : vfLine [] ℓ = 0 := rfl

@[simp, grind =]
theorem vfLine_singleton (x₀ : ℂ) (ℓ : PlanarLine) :
    vfLine [x₀] ℓ = by classical exact if x₀ ∈ ℓ then 1 else 0 := rfl

@[simp, grind =]
theorem vfLine_eq_card_filter {S : List ℂ} (hS : 2 ≤ S.length) (ℓ : PlanarLine) :
    vfLine S ℓ = by
      classical
      exact (Finset.univ.filter fun j : Fin (S.length - 1) ↦ IsCrossingSegment S ℓ j.val).card := by
  rcases S with _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩
  · simp at hS
  · simp at hS
  · rfl

/-- On a list `S` of length at least `2`, `vfLine S ℓ ≤ S.length - 1`. -/
theorem vfLine_le_pred_length {S : List ℂ} (hS : 2 ≤ S.length) (ℓ : PlanarLine) :
    vfLine S ℓ ≤ S.length - 1 := by
  classical
  rw [vfLine_eq_card_filter hS]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

/-- For every list `S : List ℂ`, `Set.range (vfLine S)` is bounded above in `ℕ`. -/
theorem bddAbove_range_vfLine (S : List ℂ) : BddAbove (Set.range (vfLine S)) := by
  classical
  rcases S with _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩
  · exact ⟨0, by rintro _ ⟨ℓ, rfl⟩; simp⟩
  · refine ⟨1, ?_⟩
    rintro _ ⟨ℓ, rfl⟩
    rw [vfLine_singleton]
    split_ifs <;> omega
  · refine ⟨(x₀ :: x₁ :: rest).length - 1, ?_⟩
    rintro _ ⟨ℓ, rfl⟩
    exact vfLine_le_pred_length (by simp) ℓ

/-- The variation factor `vf(S) = sup_ℓ vf(S, ℓ)` of a finite ordered list `S : List ℂ`. -/
def vf (S : List ℂ) : ℕ :=
  sSup (Set.range (vfLine S))

theorem vf_def (S : List ℂ) : vf S = sSup (Set.range (vfLine S)) := rfl

/-- Every line crossing count `vfLine S ℓ` is bounded above by `vf S`. -/
theorem vfLine_le_vf (S : List ℂ) (ℓ : PlanarLine) : vfLine S ℓ ≤ vf S :=
  le_csSup (bddAbove_range_vfLine S) ⟨ℓ, rfl⟩

/-- The supremum in `vf S` is attained on some planar line `ℓ`. -/
theorem exists_vfLine_eq_vf (S : List ℂ) : ∃ ℓ : PlanarLine, vfLine S ℓ = vf S :=
  Nat.sSup_mem (Set.range_nonempty (vfLine S)) (bddAbove_range_vfLine S)

@[simp, grind =]
theorem vf_nil : vf [] = 0 := by
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨ℓ, rfl⟩; simp)
  · exact Nat.zero_le _

@[simp, grind =]
theorem vf_singleton (x₀ : ℂ) : vf [x₀] = 1 := by
  classical
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ℓ, rfl⟩
    rw [vfLine_singleton]
    split_ifs <;> omega
  · have hmem : x₀ ∈ PlanarLine.vertical x₀.re := by simp
    have h1 : vfLine [x₀] (PlanarLine.vertical x₀.re) = 1 := by
      rw [vfLine_singleton]; exact ite_eq_left_iff.mpr fun h ↦ absurd hmem h
    exact h1 ▸ vfLine_le_vf [x₀] (PlanarLine.vertical x₀.re)

/-- Every nonempty list of points in `ℂ` has variation factor at least `1`. -/
theorem one_le_vf_of_ne_nil {S : List ℂ} (hS : S ≠ []) : 1 ≤ vf S := by
  classical
  rcases S with _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩
  · exact absurd rfl hS
  · simp
  · set S' := x₀ :: x₁ :: rest
    let ℓ := PlanarLine.vertical x₀.re
    have hcross : IsCrossingSegment S' ℓ 0 := ⟨by simp [S'], Or.inr (Or.inl ⟨rfl, by simp [S', ℓ]⟩)⟩
    have hmem : (⟨0, by simp [S']⟩ : Fin (S'.length - 1)) ∈
        Finset.univ.filter (fun j : Fin (S'.length - 1) ↦ IsCrossingSegment S' ℓ j.val) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hcross⟩
    have hpos : 1 ≤ vfLine S' ℓ := by
      rw [vfLine_eq_card_filter (by simp [S'])]
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    exact hpos.trans (vfLine_le_vf S' ℓ)

theorem vf_pos_of_ne_nil {S : List ℂ} (hS : S ≠ []) : 0 < vf S :=
  one_le_vf_of_ne_nil hS

/-- On a list `S` of length at least `2`, `vf S ≤ S.length - 1`. -/
theorem vf_le_pred_length {S : List ℂ} (hS : 2 ≤ S.length) : vf S ≤ S.length - 1 :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨ℓ, rfl⟩; exact vfLine_le_pred_length hS ℓ)

@[simp, grind =]
theorem vf_pair (x y : ℂ) : vf [x, y] = 1 :=
  le_antisymm (vf_le_pred_length (by simp)) (one_le_vf_of_ne_nil (by simp))

/-- Affine invariance of `vfLine` under an invertible real affine map `ϕ : ℂ ≃ᵃ[ℝ] ℂ`. -/
@[simp]
theorem vfLine_map (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (S : List ℂ) (ℓ : PlanarLine) :
    vfLine (S.map ϕ) (PlanarLine.map ϕ ℓ) = vfLine S ℓ := by
  classical
  rcases S with _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩
  · simp
  · simp [vfLine_singleton]
  · set S' := x₀ :: x₁ :: rest
    rw [vfLine_eq_card_filter (by simp [S']), vfLine_eq_card_filter (by simp [S'])]
    refine Finset.card_bij
      (fun j _ ↦ ⟨j.val, by simpa [S', List.length_map] using j.isLt⟩) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCrossingSegment_iff,
        List.length_map, List.getElem_map, PlanarLine.sOppSide_map_iff,
        PlanarLine.apply_mem_map] at hj ⊢
      exact hj
    · intro i _ j _ hij; exact Fin.ext (Fin.mk.inj hij)
    · intro j hj
      refine ⟨⟨j.val, by simpa [S', List.length_map] using j.isLt⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCrossingSegment_iff,
        List.length_map, List.getElem_map, PlanarLine.sOppSide_map_iff,
        PlanarLine.apply_mem_map] at hj ⊢
      exact hj

/-- Affine invariance of `vf` under an invertible real affine map `ϕ : ℂ ≃ᵃ[ℝ] ℂ`. -/
@[simp]
theorem vf_map (ϕ : ℂ ≃ᵃ[ℝ] ℂ) (S : List ℂ) : vf (S.map ϕ) = vf S := by
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ℓ, rfl⟩
    have heq : ℓ = PlanarLine.map ϕ (PlanarLine.map ϕ.symm ℓ) := by simp [← PlanarLine.map_symm]
    rw [heq, vfLine_map]
    exact vfLine_le_vf S _
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ℓ, rfl⟩
    rw [← vfLine_map ϕ S ℓ]
    exact vfLine_le_vf (S.map ϕ) _

/-- Orthogonal projection `S_ℓ` of a list `S : List ℂ` onto a planar line `ℓ`. -/
def projList (S : List ℂ) (ℓ : PlanarLine) : List ℂ :=
  S.map ℓ.proj

theorem projList_def (S : List ℂ) (ℓ : PlanarLine) : projList S ℓ = S.map ℓ.proj := rfl

@[simp, grind =]
theorem projList_nil (ℓ : PlanarLine) : projList [] ℓ = [] := rfl

@[simp, grind =]
theorem projList_cons (x : ℂ) (S : List ℂ) (ℓ : PlanarLine) :
    projList (x :: S) ℓ = ℓ.proj x :: projList S ℓ := rfl

@[simp, grind =]
theorem length_projList (S : List ℂ) (ℓ : PlanarLine) : (projList S ℓ).length = S.length :=
  List.length_map _

/-- Piecewise affine curve `γ_S : ℝ → ℂ` interpolating `S[j]` at parameter values `t j`. -/
def piecewiseLinearCurve (S : List ℂ) (t : Fin S.length → ℝ) (s : ℝ) : ℂ := by
  classical
  exact if h0 : S.length = 0 then 0
    else if s ≤ t ⟨0, Nat.pos_of_ne_zero h0⟩ then S[0]'(Nat.pos_of_ne_zero h0)
    else if hex : ∃ j : Fin (S.length - 1),
        s ∈ Set.Ioc (t ⟨j.val, by omega⟩) (t ⟨j.val + 1, by omega⟩) then
      let j := Classical.choose hex
      AffineMap.lineMap S[j.val] S[j.val + 1]
        ((s - t ⟨j.val, by omega⟩) / (t ⟨j.val + 1, by omega⟩ - t ⟨j.val, by omega⟩))
    else S[S.length - 1]'(by omega)

/-- On each subinterval `[t_j, t_{j+1}]` of a strictly increasing knot family `t`,
`piecewiseLinearCurve S t` agrees with affine linear interpolation between `S[j]` and `S[j + 1]`. -/
theorem piecewiseLinearCurve_apply_of_mem_Icc {S : List ℂ} {t : Fin S.length → ℝ}
    (ht : StrictMono t) {j : ℕ} (hj : j + 1 < S.length) {s : ℝ}
    (hs : s ∈ Set.Icc (t ⟨j, by omega⟩) (t ⟨j + 1, hj⟩)) :
    piecewiseLinearCurve S t s =
      AffineMap.lineMap S[j] S[j + 1]
        ((s - t ⟨j, by omega⟩) / (t ⟨j + 1, hj⟩ - t ⟨j, by omega⟩)) := by
  classical
  have hlen0 : S.length ≠ 0 := by omega
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · rw [sub_self, zero_div, AffineMap.lineMap_apply_zero]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [piecewiseLinearCurve, hlen0]
    · have hnotle : ¬ t ⟨j, by omega⟩ ≤ t ⟨0, by omega⟩ :=
        not_le.mpr (ht (show (⟨0, by omega⟩ : Fin S.length) < ⟨j, by omega⟩ from hjpos))
      have hex : ∃ k : Fin (S.length - 1),
          t ⟨j, by omega⟩ ∈ Set.Ioc (t ⟨k.val, by omega⟩) (t ⟨k.val + 1, by omega⟩) := by
        refine ⟨⟨j - 1, by omega⟩, ht (by simp [Fin.lt_def]; omega), ?_⟩
        have hidx : (⟨(⟨j - 1, by omega⟩ : Fin (S.length - 1)).val + 1, by omega⟩ :
            Fin S.length) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
      simp only [piecewiseLinearCurve, hlen0, ↓reduceDIte, hnotle, ↓reduceIte, hex]
      set k := Classical.choose hex
      have hk := Classical.choose_spec hex
      have hk_eq : k = ⟨j - 1, by omega⟩ := by
        apply Fin.ext; dsimp
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt'
        · have : t ⟨k.val + 1, by omega⟩ < t ⟨j, by omega⟩ :=
            ht (by simp [Fin.lt_def]; omega)
          linarith [hk.2]
        · have : t ⟨j, by omega⟩ ≤ t ⟨k.val, by omega⟩ :=
            ht.monotone (by simp [Fin.le_def]; omega)
          linarith [hk.1]
      have hne_denom : t ⟨k.val + 1, by omega⟩ - t ⟨k.val, by omega⟩ ≠ 0 := by
        have : t ⟨k.val, by omega⟩ < t ⟨k.val + 1, by omega⟩ := ht (by simp [Fin.lt_def])
        linarith
      have harg : (t ⟨j, by omega⟩ - t ⟨k.val, by omega⟩) /
          (t ⟨k.val + 1, by omega⟩ - t ⟨k.val, by omega⟩) = 1 := by
        have heq : t ⟨j, by omega⟩ = t ⟨k.val + 1, by omega⟩ := by
          congr 1; apply Fin.ext; simp [hk_eq]; omega
        rw [heq, div_self hne_denom]
      rw [harg, AffineMap.lineMap_apply_one]
      have hval : k.val + 1 = j := by simp [hk_eq]; omega
      exact getElem_congr_idx hval
  · have ht0 : t ⟨0, by omega⟩ ≤ t ⟨j, by omega⟩ :=
      ht.monotone (show (⟨0, by omega⟩ : Fin S.length) ≤ ⟨j, by omega⟩ from Nat.zero_le j)
    have hnotle : ¬ s ≤ t ⟨0, by omega⟩ := not_le.mpr (ht0.trans_lt hgt)
    have hex : ∃ k : Fin (S.length - 1),
        s ∈ Set.Ioc (t ⟨k.val, by omega⟩) (t ⟨k.val + 1, by omega⟩) :=
      ⟨⟨j, by omega⟩, hgt, hs.2⟩
    simp only [piecewiseLinearCurve, hlen0, ↓reduceDIte, hnotle, ↓reduceIte, hex]
    set k := Classical.choose hex
    have hk := Classical.choose_spec hex
    have hk_eq : k = ⟨j, by omega⟩ := by
      apply Fin.ext; dsimp
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · have : t ⟨k.val + 1, by omega⟩ ≤ t ⟨j, by omega⟩ :=
          ht.monotone (by simp [Fin.le_def]; omega)
        linarith [hk.2, hgt]
      · have : t ⟨j + 1, hj⟩ ≤ t ⟨k.val, by omega⟩ :=
          ht.monotone (by simp [Fin.le_def]; omega)
        linarith [hk.1, hs.2]
    have hkj : k.val = j := congrArg Fin.val hk_eq
    have ht_eq : ∀ (a b : ℕ) (ha : a < S.length) (hb : b < S.length), a = b →
        t ⟨a, ha⟩ = t ⟨b, hb⟩ := fun a b ha hb hab ↦ by subst hab; rfl
    have hnum : s - t ⟨k.val, by omega⟩ = s - t ⟨j, by omega⟩ := by
      rw [ht_eq k.val j _ _ hkj]
    have hden : t ⟨k.val + 1, by omega⟩ - t ⟨k.val, by omega⟩ =
        t ⟨j + 1, hj⟩ - t ⟨j, by omega⟩ := by
      rw [ht_eq (k.val + 1) (j + 1) _ hj (congrArg (· + 1) hkj), ht_eq k.val j _ _ hkj]
    rw [getElem_congr_idx hkj, getElem_congr_idx (congrArg (· + 1) hkj), hnum, hden]

/-- At every knot `t i` of a strictly increasing family `t`,
`piecewiseLinearCurve S t (t i) = S[i]`. -/
theorem piecewiseLinearCurve_knot {S : List ℂ} {t : Fin S.length → ℝ} (ht : StrictMono t)
    (i : Fin S.length) : piecewiseLinearCurve S t (t i) = S[i.val] := by
  by_cases hi : i.val + 1 < S.length
  · have hmem : t i ∈ Set.Icc (t ⟨i.val, i.isLt⟩) (t ⟨i.val + 1, hi⟩) :=
      ⟨le_rfl, (ht (by simp [Fin.lt_def])).le⟩
    rw [piecewiseLinearCurve_apply_of_mem_Icc ht hi hmem, sub_self, zero_div,
      AffineMap.lineMap_apply_zero]
  · rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hlen0 : S.length ≠ 0 := Nat.ne_zero_of_lt i.isLt
      have h0 : i = ⟨0, Nat.pos_of_ne_zero hlen0⟩ := Fin.ext hi0
      subst h0
      simp [piecewiseLinearCurve, hlen0]
    · set j : ℕ := i.val - 1
      have hj : j + 1 < S.length := by omega
      have hival : i.val = j + 1 := by omega
      have hlt : (⟨j, by omega⟩ : Fin S.length) < ⟨j + 1, hj⟩ := by simp [Fin.lt_def]
      have hti : t i = t ⟨j + 1, hj⟩ := congrArg t (Fin.ext hival)
      have hmem : t i ∈ Set.Icc (t ⟨j, by omega⟩) (t ⟨j + 1, hj⟩) := by
        rw [hti]; exact ⟨(ht hlt).le, le_rfl⟩
      have hne : t ⟨j + 1, hj⟩ - t ⟨j, by omega⟩ ≠ 0 := sub_ne_zero.mpr (ht hlt).ne'
      rw [piecewiseLinearCurve_apply_of_mem_Icc ht hj hmem, hti, div_self hne,
        AffineMap.lineMap_apply_one]
      exact getElem_congr_idx hival.symm

/-- Preimage set `L(S, ℓ) = {s ∈ [0, 1] | γ_S(s) ∈ ℓ}` of a planar line `ℓ` along `γ_S`. -/
def curveLinePreimage (S : List ℂ) (t : Fin S.length → ℝ) (ℓ : PlanarLine) : Set ℝ :=
  {s ∈ Set.Icc 0 1 | piecewiseLinearCurve S t s ∈ ℓ}

theorem curveLinePreimage_def (S : List ℂ) (t : Fin S.length → ℝ) (ℓ : PlanarLine) :
    curveLinePreimage S t ℓ = {s ∈ Set.Icc 0 1 | piecewiseLinearCurve S t s ∈ ℓ} := rfl

@[simp, grind =]
theorem mem_curveLinePreimage {S : List ℂ} {t : Fin S.length → ℝ} {ℓ : PlanarLine} {s : ℝ} :
    s ∈ curveLinePreimage S t ℓ ↔ s ∈ Set.Icc 0 1 ∧ piecewiseLinearCurve S t s ∈ ℓ := Iff.rfl

end

end Papers.arxiv_2206_00986
