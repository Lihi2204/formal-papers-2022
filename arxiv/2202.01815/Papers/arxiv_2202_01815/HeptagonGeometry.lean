module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Lassak, "Position of the centroid of a planar convex body", arXiv:2202.01815 (v1),
https://arxiv.org/abs/2202.01815. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import «Papers».arxiv_2202_01815.HeptagonAlgebra
public import «Papers».arxiv_2202_01815.HexagonStar
public import «Papers».arxiv_2202_01815.SegmentMonotonicity

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Tactic

/-!
# Planar Heptagon Geometry, Supporting Apex, and Wing Decomposition

This module constructs the planar heptagon $G(w, z)$ and pentagon $P(w)$ of Marek Lassak,
*Position of the centroid of a planar convex body* (`arXiv:2202.01815v1`, Section 2, Parts 1–2),
proves their exact area and vertical centroid formulas matching Eq. (2), extracts the symmetric
supporting lines $L_1, L_2$ at $a_1, a_2$ meeting `x = 0` at $u = (0, w)$ with $w \in [1, 2]$,
and establishes the containment $A \subseteq P(w)$ and wing splitting along $a_6 p_1(z)$.

## Main declarations

- `Papers.«arxiv-2202.01815».apexPoint`, `Papers.«arxiv-2202.01815».wingTipRight`,
  `Papers.«arxiv-2202.01815».wingTipLeft`, `Papers.«arxiv-2202.01815».wingControlRight`,
  `Papers.«arxiv-2202.01815».wingControlLeft`:
  apex $u = (0, w)$, wing tips $m_1, m_2$, and control vertices $p_1(z), p_2(z)$.
- `Papers.«arxiv-2202.01815».topCapTriangle`, `Papers.«arxiv-2202.01815».wingTriangleRight`,
  `Papers.«arxiv-2202.01815».wingTriangleLeft`,
  `Papers.«arxiv-2202.01815».outerCapTriangleRight`,
  `Papers.«arxiv-2202.01815».outerCapTriangleLeft`:
  triangular pieces decomposing $G(w, z)$ and $P(w) \setminus G(w, z)$.
- `Papers.«arxiv-2202.01815».lassakHeptagon`, `Papers.«arxiv-2202.01815».lassakPentagon`,
  `Papers.«arxiv-2202.01815».volumeReal_canonicalHexagon`,
  `Papers.«arxiv-2202.01815».cenY_lassakHeptagon_eq`:
  planar heptagon $G(w, z)$ and pentagon $P(w)$ with $\mathrm{area}(H_0) = 6$,
  $\mathrm{area}(G(w, z)) = \delta(w, z) / 3$, and $\mathrm{cen}_y(G(w, z)) =
  \mathrm{heptagonCenY}(w, z)$ (Part 1, Eq. (2)).
- `Papers.«arxiv-2202.01815».exists_supporting_apex`,
  `Papers.«arxiv-2202.01815».subset_lassakPentagon`,
  `Papers.«arxiv-2202.01815».wingRight_one_subset_union`:
  supporting-line apex parameter $w \in [1, 2]$, enclosure $A \subseteq P(w)$, and wing splitting
  $W_1(1) \subseteq W_1(z) \cup p_1(z) a_6 m_1$.

## Source correspondence

- `arXivCentroid.tex` (`arXiv:2202.01815v1`, Section 2, supporting
  lines $L_1, L_2$ and Part 1 Eq. (2)).
-/

@[expose] public section
noncomputable section

open Convex MeasureTheory Set
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2202_01815

/-! ### Geometric vertices, triangles, heptagon $G(w, z)$, and pentagon $P(w)$ -/

/-- Apex $u = (0, w)$ where the supporting lines $L_1, L_2$ meet the axis $x = 0$. -/
def apexPoint (w : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[0, w]

theorem apexPoint_def (w : ℝ) : apexPoint w = !₂[0, w] := rfl

/-- Right wing tip $m_1 = ((2 + w) / w, (2 - w) / w)$ on the segment $a_6 \bar{a}_1$. -/
def wingTipRight (w : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[(2 + w) / w, (2 - w) / w]

theorem wingTipRight_def (w : ℝ) :
    wingTipRight w = !₂[(2 + w) / w, (2 - w) / w] := rfl

/-- Left wing tip $m_2 = (-(2 + w) / w, (2 - w) / w)$ on the segment $a_3 \bar{a}_3$. -/
def wingTipLeft (w : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[-(2 + w) / w, (2 - w) / w]

theorem wingTipLeft_def (w : ℝ) :
    wingTipLeft w = !₂[-(2 + w) / w, (2 - w) / w] := rfl

/-- Right wing vertex $p_1(z) = (1 - z) a_1 + z m_1 =
(z \frac{2}{w} + 1, z \frac{2 - 2w}{w} + 1)$. -/
def wingControlRight (w z : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z * (2 / w) + 1, z * ((2 - 2 * w) / w) + 1]

theorem wingControlRight_def (w z : ℝ) :
    wingControlRight w z = !₂[z * (2 / w) + 1, z * ((2 - 2 * w) / w) + 1] := rfl

/-- Left wing vertex $p_2(z) = (- (z \frac{2}{w} + 1), z \frac{2 - 2w}{w} + 1)$. -/
def wingControlLeft (w z : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(z * (2 / w) + 1), z * ((2 - 2 * w) / w) + 1]

theorem wingControlLeft_def (w z : ℝ) :
    wingControlLeft w z = !₂[-(z * (2 / w) + 1), z * ((2 - 2 * w) / w) + 1] := rfl

/-- Top cap triangle $a_1 u a_2$. -/
def topCapTriangle (w : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {canonicalHexagonVertices 0, apexPoint w, canonicalHexagonVertices 1}

theorem topCapTriangle_def (w : ℝ) :
    topCapTriangle w =
      convexHull ℝ {canonicalHexagonVertices 0, apexPoint w, canonicalHexagonVertices 1} := rfl

/-- Right wing triangle $W_1 = a_1 a_6 p_1(z)$. -/
def wingTriangleRight (w z : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {canonicalHexagonVertices 0, canonicalHexagonVertices 5, wingControlRight w z}

theorem wingTriangleRight_def (w z : ℝ) :
    wingTriangleRight w z =
      convexHull ℝ {canonicalHexagonVertices 0, canonicalHexagonVertices 5,
        wingControlRight w z} := rfl

/-- Left wing triangle $W_2 = a_2 a_3 p_2(z)$. -/
def wingTriangleLeft (w z : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {canonicalHexagonVertices 1, canonicalHexagonVertices 2, wingControlLeft w z}

theorem wingTriangleLeft_def (w z : ℝ) :
    wingTriangleLeft w z =
      convexHull ℝ {canonicalHexagonVertices 1, canonicalHexagonVertices 2,
        wingControlLeft w z} := rfl

/-- Outer right cap triangle $p_1(z) a_6 m_1$. -/
def outerCapTriangleRight (w z : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {wingControlRight w z, canonicalHexagonVertices 5, wingTipRight w}

theorem outerCapTriangleRight_def (w z : ℝ) :
    outerCapTriangleRight w z =
      convexHull ℝ {wingControlRight w z, canonicalHexagonVertices 5, wingTipRight w} := rfl

/-- Outer left cap triangle $p_2(z) a_3 m_2$. -/
def outerCapTriangleLeft (w z : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {wingControlLeft w z, canonicalHexagonVertices 2, wingTipLeft w}

theorem outerCapTriangleLeft_def (w z : ℝ) :
    outerCapTriangleLeft w z =
      convexHull ℝ {wingControlLeft w z, canonicalHexagonVertices 2, wingTipLeft w} := rfl

/-- The symmetric heptagon $G(w, z) = H_0 \cup a_1 u a_2 \cup W_1 \cup W_2$. -/
def lassakHeptagon (w z : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  canonicalHexagon ∪ topCapTriangle w ∪ wingTriangleRight w z ∪ wingTriangleLeft w z

theorem lassakHeptagon_def (w z : ℝ) :
    lassakHeptagon w z =
      canonicalHexagon ∪ topCapTriangle w ∪ wingTriangleRight w z ∪ wingTriangleLeft w z := rfl

/-- The symmetric pentagon $P(w) = m_1 u m_2 a_4 a_5 = G(w, 1)$. -/
def lassakPentagon (w : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  lassakHeptagon w 1

theorem lassakPentagon_def (w : ℝ) : lassakPentagon w = lassakHeptagon w 1 := rfl

/-- Orthogonal reflection across the vertical axis `x = 0` as a linear isometric equivalence. -/
def horizReflect : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[-p 0, p 1]
  invFun p := !₂[-p 0, p 1]
  map_add' p q := by ext i; fin_cases i <;> simp; ring
  map_smul' r p := by ext i; fin_cases i <;> simp
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp

@[simp]
theorem horizReflect_apply (p : EuclideanSpace ℝ (Fin 2)) :
    horizReflect p = !₂[-p 0, p 1] := rfl

private lemma volume_hyperplane_eq_zero (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
    (hL : LinearMap.ker L ≠ ⊤) (c : ℝ) :
    volume {p : EuclideanSpace ℝ (Fin 2) | L p = c} = 0 := by
  by_cases h_ne : ∃ v : EuclideanSpace ℝ (Fin 2), L v = c
  · obtain ⟨v, rfl⟩ := h_ne
    have heq : {p : EuclideanSpace ℝ (Fin 2) | L p = L v} =
        v +ᵥ (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext p
      simp only [mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe,
        LinearMap.mem_ker, map_add, map_neg]
      constructor <;> intro h <;> linarith
    rw [heq, measure_vadd]
    exact Measure.addHaar_submodule volume (LinearMap.ker L) hL
  · push Not at h_ne
    have hemp : {p : EuclideanSpace ℝ (Fin 2) | L p = c} = ∅ := by ext p; simp [h_ne p]
    rw [hemp, measure_empty]

private lemma volume_inter_eq_zero_of_linear_sep {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (hL : LinearMap.ker L ≠ ⊤) (c : ℝ)
    (h1 : ∀ p ∈ S₁, L p ≤ c) (h2 : ∀ p ∈ S₂, c ≤ L p) :
    volume (S₁ ∩ S₂) = 0 :=
  measure_mono_null (fun p hp ↦ le_antisymm (h1 p hp.1) (h2 p hp.2))
    (volume_hyperplane_eq_zero L hL c)

private lemma ker_coord1_ne_top :
    LinearMap.ker (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap ≠ ⊤ := by
  intro h
  have hmem : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈
      LinearMap.ker (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap :=
    h.symm ▸ Submodule.mem_top
  simp at hmem

private lemma ker_add_coords_ne_top :
    LinearMap.ker ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).toLinearMap +
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap) ≠ ⊤ := by
  intro h
  have hmem : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      LinearMap.ker ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).toLinearMap +
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap) :=
    h.symm ▸ Submodule.mem_top
  simp at hmem

private lemma ker_sub_coords_ne_top :
    LinearMap.ker ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap -
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).toLinearMap) ≠ ⊤ := by
  intro h
  have hmem : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈
      LinearMap.ker ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap -
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).toLinearMap) :=
    h.symm ▸ Submodule.mem_top
  simp at hmem

private lemma sep_coord1 {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} (c : ℝ)
    (h1 : ∀ p ∈ S₁, p 1 ≤ c) (h2 : ∀ p ∈ S₂, c ≤ p 1) : volume (S₁ ∩ S₂) = 0 :=
  volume_inter_eq_zero_of_linear_sep (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap
    ker_coord1_ne_top c h1 h2

private lemma sep_add {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} (c : ℝ)
    (h1 : ∀ p ∈ S₁, p 0 + p 1 ≤ c) (h2 : ∀ p ∈ S₂, c ≤ p 0 + p 1) : volume (S₁ ∩ S₂) = 0 :=
  volume_inter_eq_zero_of_linear_sep
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).toLinearMap +
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap)
    ker_add_coords_ne_top c h1 h2

private lemma sep_sub {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} (c : ℝ)
    (h1 : ∀ p ∈ S₁, p 1 - p 0 ≤ c) (h2 : ∀ p ∈ S₂, c ≤ p 1 - p 0) : volume (S₁ ∩ S₂) = 0 :=
  volume_inter_eq_zero_of_linear_sep
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap -
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).toLinearMap)
    ker_sub_coords_ne_top c h1 h2

/-! ### Triangle areas, centroids, and Part 1 Eq. (2) for `lassakHeptagon` -/

/-- Affine independence of three planar points with nonzero $2 \times 2$ edge determinant. -/
theorem det_triangleRayAffineEquiv (v a b : EuclideanSpace ℝ (Fin 2)) :
    (a 0 - v 0) * (b 1 - v 1) - (b 0 - v 0) * (a 1 - v 1) ≠ 0 →
      AffineIndependent ℝ ![v, a, b] := by
  intro hdet
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![v, a, b] 0, Fintype.linearIndependent_iff]
  intro g hg i
  have hsum : ∑ x : {x : Fin 3 // x ≠ 0}, g x • (![v, a, b] x.1 -ᵥ ![v, a, b] 0) =
      g ⟨1, by decide⟩ • (a - v) + g ⟨2, by decide⟩ • (b - v) := by
    rw [Fintype.sum_eq_add ⟨1, by decide⟩ ⟨2, by decide⟩]
    · simp
    · decide
    · intro x ⟨hx1, hx2⟩
      rcases x with ⟨_ | _ | _ | k, hk⟩
      · exact absurd rfl hk
      · exact absurd (Subtype.ext rfl) hx1
      · exact absurd (Subtype.ext rfl) hx2
      · omega
  rw [hsum] at hg
  have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hg
  have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hg
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.zero_apply] at h0 h1
  have hg1 : g ⟨1, by decide⟩ * ((a 0 - v 0) * (b 1 - v 1) - (b 0 - v 0) * (a 1 - v 1)) = 0 := by
    linear_combination (b 1 - v 1) * h0 - (b 0 - v 0) * h1
  have hg2 : g ⟨2, by decide⟩ * ((a 0 - v 0) * (b 1 - v 1) - (b 0 - v 0) * (a 1 - v 1)) = 0 := by
    linear_combination -(a 1 - v 1) * h0 + (a 0 - v 0) * h1
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · exact absurd rfl hk
  · exact (mul_eq_zero.mp hg1).resolve_right hdet
  · exact (mul_eq_zero.mp hg2).resolve_right hdet
  · omega

private lemma volumeReal_unitClosedTriangle :
    volume.real unitClosedTriangle = 1 / 2 := by
  have h_eq : volume.real unitClosedTriangle = volume.real unitOpenTriangle := by
    rw [measureReal_def, measureReal_def,
      ← measure_sdiff_null volume_unitClosedTriangle_sdiff_unitOpenTriangle]
    congr 2
    ext p
    simp only [mem_unitOpenTriangle, mem_unitClosedTriangle, mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hnot⟩
      by_contra hopen
      exact hnot ⟨⟨h1, h2, h3⟩, hopen⟩
    · intro h
      exact ⟨⟨h.1.le, h.2.1.le, h.2.2.le⟩, fun hnot ↦ hnot.2 h⟩
  rw [h_eq, ← rayPolarMap_image]
  have h_meas : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hray_eq : rayPolarMap = fun p : ℝ × ℝ ↦ (p.1 * (1 - p.2), p.1 * p.2) :=
    funext rayPolarMap_apply
  have h_diff : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      HasFDerivWithinAt rayPolarMap (fderiv ℝ rayPolarMap p)
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) p :=
    fun p _ ↦ (DifferentiableAt.hasFDerivAt (by rw [hray_eq]; fun_prop)).hasFDerivWithinAt
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have h_vol := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume h_meas h_diff
    rayPolarMap_injOn
  rw [measureReal_def, ← h_vol]
  simp_rw [det_fderiv_rayPolarMap]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ p.1)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (continuous_fst.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have h_int : ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ENNReal.ofReal |p.1| =
      ENNReal.ofReal (1 / 2) := by
    have h_eq2 : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        ENNReal.ofReal |p.1| = ENNReal.ofReal p.1 := fun p hp ↦ by rw [abs_of_pos hp.1.1]
    rw [setLIntegral_congr_fun h_meas h_eq2, ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [Measure.volume_eq_prod, setIntegral_prod]
      · simp only [integral_const, Measure.real, smul_eq_mul]
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        norm_num
      · exact hint_prod
    · rw [Measure.volume_eq_prod]
      exact hint_prod
    · exact ae_restrict_of_forall_mem h_meas fun p hp ↦ hp.1.1.le
  rw [h_int, ENNReal.toReal_ofReal (by norm_num)]

/-- Area and vertical centroid of any positively oriented planar triangle
`convexHull ℝ {v, a, b}`. -/
theorem volumeReal_and_cenY_triangle {v a b : EuclideanSpace ℝ (Fin 2)}
    (hdet : 0 < (a 0 - v 0) * (b 1 - v 1) - (b 0 - v 0) * (a 1 - v 1)) :
    volume.real (convexHull ℝ {v, a, b}) =
      ((a 0 - v 0) * (b 1 - v 1) - (b 0 - v 0) * (a 1 - v 1)) / 2 ∧
    cenY (convexHull ℝ {v, a, b}) = (v 1 + a 1 + b 1) / 3 := by
  have hind := det_triangleRayAffineEquiv v a b hdet.ne'
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![v, a, b], hind⟩
  have h_hull : convexHull ℝ {v, a, b} = t.closedSimplex := by
    rw [Affine.Simplex.closedSimplex_def]; congr 1; ext x; simp [t]; tauto
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hcen := centroid_triangle_closedSimplex t hdim
  have hcen_y : cenY (convexHull ℝ {v, a, b}) = (v 1 + a 1 + b 1) / 3 := by
    rw [cenY_def, h_hull, hcen]; simp [t]; ring
  let Φ := triangleRayAffineEquiv hind
  have himg := triangleRayAffineEquiv_image_unitClosedTriangle hind
  let M : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    Φ.linear.trans ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ))
  have hM_apply : ∀ s : ℝ × ℝ, M s =
      (s.1 * (a 0 - v 0) + s.2 * (b 0 - v 0), s.1 * (a 1 - v 1) + s.2 * (b 1 - v 1)) := by
    intro s
    have hL : Φ.linear s = s.1 • (a - v) + s.2 • (b - v) := by
      have hvadd := Φ.map_vadd (0 : ℝ × ℝ) s
      have h0 : Φ 0 = v := by simp [Φ]
      simp only [vadd_eq_add, add_zero] at hvadd
      rw [triangleRayAffineEquiv_apply, h0, add_assoc, add_comm (Φ.linear s) v] at hvadd
      exact (add_left_cancel hvadd).symm
    ext <;> simp [M, hL]
  have hdetM : LinearMap.det (M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      (a 0 - v 0) * (b 1 - v 1) - (b 0 - v 0) * (a 1 - v 1) := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hM_apply]
  have hvol : volume.real (convexHull ℝ {v, a, b}) =
      ((a 0 - v 0) * (b 1 - v 1) - (b 0 - v 0) * (a 1 - v 1)) / 2 := by
    rw [← himg]
    let eMeas : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow).symm
    have hΦ_eq : (Φ : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)) =
        (fun x ↦ v + x) ∘ eMeas ∘ (M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := by
      funext s; ext i
      fin_cases i <;> simp [Φ, eMeas, triangleRayAffineEquiv_apply, hM_apply] <;> ring
    rw [hΦ_eq, Set.image_comp, Set.image_comp]
    have h_vadd : volume.real ((fun x : EuclideanSpace ℝ (Fin 2) ↦ v + x) ''
        (eMeas '' ((M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) '' unitClosedTriangle))) =
        volume.real (eMeas '' ((M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) '' unitClosedTriangle)) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ v + x) ''
          (eMeas '' ((M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) '' unitClosedTriangle)) =
          v +ᵥ (eMeas '' ((M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) '' unitClosedTriangle)) := by
        ext x; simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      rw [heq, measureReal_def, measure_vadd, ← measureReal_def]
    rw [h_vadd]
    have hmp : MeasurePreserving eMeas volume volume :=
      (volume_preserving_finTwoArrow ℝ).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)) |>.symm
    have h_img_e : (eMeas : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)) ''
        ((M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) '' unitClosedTriangle) =
        eMeas.symm ⁻¹' ((M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) '' unitClosedTriangle) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [eMeas] using hy
      · intro hx
        exact ⟨eMeas.symm x, hx, eMeas.apply_symm_apply x⟩
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure volume volume
    rw [h_img_e, measureReal_def, hmp.symm.measure_preimage_equiv, ← measureReal_def,
      measureReal_def, Measure.addHaar_image_linearMap volume (M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def,
      hdetM, abs_of_pos hdet, volumeReal_unitClosedTriangle]
    ring
  exact ⟨hvol, hcen_y⟩

private lemma mem_convex_of_three_pts {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x y z : E} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    a • x + b • y + c • z ∈ S := by
  by_cases hbc : b + c = 0
  · have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have ha1 : a = 1 := by linarith
    simpa [hb0, hc0, ha1] using hx
  · have hpos : 0 < b + c := lt_of_le_of_ne (add_nonneg hb hc) (Ne.symm hbc)
    have h1 : a + (b + c) = 1 := by linarith
    have h2 : b / (b + c) + c / (b + c) = 1 := by field_simp [hpos.ne']
    have hyz : (b / (b + c)) • y + (c / (b + c)) • z ∈ S :=
      hS hy hz (div_nonneg hb hpos.le) (div_nonneg hc hpos.le) h2
    have heq : a • x + b • y + c • z =
        a • x + (b + c) • ((b / (b + c)) • y + (c / (b + c)) • z) := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
        mul_div_cancel₀ _ hpos.ne', add_assoc]
    rw [heq]
    exact hS hx hyz ha hpos.le h1

/-- The area of `canonicalHexagon` equals `6` (Part 1). -/
theorem volumeReal_canonicalHexagon : volume.real canonicalHexagon = 6 := by
  let T : Fin 6 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦
    convexHull ℝ {0, canonicalHexagonVertices i, canonicalHexagonVertices (i + 1)}
  have hT_vol : ∀ i : Fin 6, volume.real (T i) = 1 := fun i ↦ by
    have h : volume.real (T i) = _ := (volumeReal_and_cenY_triangle
      (by fin_cases i <;> simp [canonicalHexagonVertices_def])).1
    fin_cases i <;>
      (dsimp only [T] at h ⊢; rw [h]; norm_num [canonicalHexagonVertices_def])
  have hT_sect : ∀ i : Fin 6, ∀ p ∈ T i,
      (i.1 = 0 → 0 ≤ p 1 - p 0 ∧ 0 ≤ p 1 + p 0) ∧
      (i.1 = 1 → 0 ≤ p 1 ∧ p 0 + p 1 ≤ 0) ∧
      (i.1 = 2 → p 1 ≤ 0 ∧ 0 ≤ p 1 - p 0) ∧
      (i.1 = 3 → p 1 - p 0 ≤ 0 ∧ p 0 + p 1 ≤ 0) ∧
      (i.1 = 4 → p 1 ≤ 0 ∧ 0 ≤ p 0 + p 1) ∧
      (i.1 = 5 → 0 ≤ p 1 ∧ p 1 - p 0 ≤ 0) := by
    intro i p hp
    have hsub : T i ⊆ {q : EuclideanSpace ℝ (Fin 2) |
        (i.1 = 0 → 0 ≤ q 1 - q 0 ∧ 0 ≤ q 1 + q 0) ∧
        (i.1 = 1 → 0 ≤ q 1 ∧ q 0 + q 1 ≤ 0) ∧
        (i.1 = 2 → q 1 ≤ 0 ∧ 0 ≤ q 1 - q 0) ∧
        (i.1 = 3 → q 1 - q 0 ≤ 0 ∧ q 0 + q 1 ≤ 0) ∧
        (i.1 = 4 → q 1 ≤ 0 ∧ 0 ≤ q 0 + q 1) ∧
        (i.1 = 5 → 0 ≤ q 1 ∧ q 1 - q 0 ≤ 0)} := by
      refine convexHull_min ?_ ?_
      · rintro _ (rfl | rfl | rfl)
        · simp
        · fin_cases i <;> simp [canonicalHexagonVertices_def]
        · fin_cases i <;> simp [canonicalHexagonVertices_def]
      · intro x hx y hy a b ha hb hab
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
        · exact ⟨by nlinarith [(hx.1 h).1, (hy.1 h).1], by nlinarith [(hx.1 h).2, (hy.1 h).2]⟩
        · exact ⟨by nlinarith [(hx.2.1 h).1, (hy.2.1 h).1],
            by nlinarith [(hx.2.1 h).2, (hy.2.1 h).2]⟩
        · exact ⟨by nlinarith [(hx.2.2.1 h).1, (hy.2.2.1 h).1],
            by nlinarith [(hx.2.2.1 h).2, (hy.2.2.1 h).2]⟩
        · exact ⟨by nlinarith [(hx.2.2.2.1 h).1, (hy.2.2.2.1 h).1],
            by nlinarith [(hx.2.2.2.1 h).2, (hy.2.2.2.1 h).2]⟩
        · exact ⟨by nlinarith [(hx.2.2.2.2.1 h).1, (hy.2.2.2.2.1 h).1],
            by nlinarith [(hx.2.2.2.2.1 h).2, (hy.2.2.2.2.1 h).2]⟩
        · exact ⟨by nlinarith [(hx.2.2.2.2.2 h).1, (hy.2.2.2.2.2 h).1],
            by nlinarith [(hx.2.2.2.2.2 h).2, (hy.2.2.2.2.2 h).2]⟩
    exact hsub hp
  have hT0 : ∀ p ∈ T 0, 0 ≤ p 1 - p 0 ∧ 0 ≤ p 1 + p 0 := fun p hp ↦ (hT_sect 0 p hp).1 rfl
  have hT1 : ∀ p ∈ T 1, 0 ≤ p 1 ∧ p 0 + p 1 ≤ 0 := fun p hp ↦ (hT_sect 1 p hp).2.1 rfl
  have hT2 : ∀ p ∈ T 2, p 1 ≤ 0 ∧ 0 ≤ p 1 - p 0 := fun p hp ↦ (hT_sect 2 p hp).2.2.1 rfl
  have hT3 : ∀ p ∈ T 3, p 1 - p 0 ≤ 0 ∧ p 0 + p 1 ≤ 0 := fun p hp ↦ (hT_sect 3 p hp).2.2.2.1 rfl
  have hT4 : ∀ p ∈ T 4, p 1 ≤ 0 ∧ 0 ≤ p 0 + p 1 := fun p hp ↦ (hT_sect 4 p hp).2.2.2.2.1 rfl
  have hT5 : ∀ p ∈ T 5, 0 ≤ p 1 ∧ p 1 - p 0 ≤ 0 := fun p hp ↦ (hT_sect 5 p hp).2.2.2.2.2 rfl
  have hT_lt : ∀ i j : Fin 6, i < j → volume (T i ∩ T j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
    all_goals try exact absurd hij (by decide)
    · rw [Set.inter_comm]
      exact sep_add 0 (fun p hp ↦ (hT1 p hp).2) (fun p hp ↦ by linarith [(hT0 p hp).2])
    · rw [Set.inter_comm]
      exact sep_add 0 (fun p hp ↦ by linarith [(hT2 p hp).1, (hT2 p hp).2])
        (fun p hp ↦ by linarith [(hT0 p hp).2])
    · rw [Set.inter_comm]
      exact sep_add 0 (fun p hp ↦ (hT3 p hp).2) (fun p hp ↦ by linarith [(hT0 p hp).2])
    · rw [Set.inter_comm]
      exact sep_sub 0 (fun p hp ↦ by linarith [(hT4 p hp).1, (hT4 p hp).2])
        (fun p hp ↦ (hT0 p hp).1)
    · rw [Set.inter_comm]
      exact sep_sub 0 (fun p hp ↦ (hT5 p hp).2) (fun p hp ↦ (hT0 p hp).1)
    · rw [Set.inter_comm]
      exact sep_coord1 0 (fun p hp ↦ (hT2 p hp).1) (fun p hp ↦ (hT1 p hp).1)
    · rw [Set.inter_comm]
      exact sep_coord1 0 (fun p hp ↦ by linarith [(hT3 p hp).1, (hT3 p hp).2])
        (fun p hp ↦ (hT1 p hp).1)
    · rw [Set.inter_comm]
      exact sep_coord1 0 (fun p hp ↦ (hT4 p hp).1) (fun p hp ↦ (hT1 p hp).1)
    · exact sep_add 0 (fun p hp ↦ (hT1 p hp).2)
        (fun p hp ↦ by linarith [(hT5 p hp).1, (hT5 p hp).2])
    · rw [Set.inter_comm]
      exact sep_sub 0 (fun p hp ↦ (hT3 p hp).1)
        (fun p hp ↦ by linarith [(hT2 p hp).1, (hT2 p hp).2])
    · exact sep_add 0 (fun p hp ↦ by linarith [(hT2 p hp).1, (hT2 p hp).2])
        (fun p hp ↦ (hT4 p hp).2)
    · exact sep_coord1 0 (fun p hp ↦ (hT2 p hp).1) (fun p hp ↦ (hT5 p hp).1)
    · exact sep_add 0 (fun p hp ↦ (hT3 p hp).2) (fun p hp ↦ (hT4 p hp).2)
    · exact sep_add 0 (fun p hp ↦ (hT3 p hp).2)
        (fun p hp ↦ by linarith [(hT5 p hp).1, (hT5 p hp).2])
    · exact sep_coord1 0 (fun p hp ↦ (hT4 p hp).1) (fun p hp ↦ (hT5 p hp).1)
  have hT_disj : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).Pairwise
      (fun i j ↦ volume (T i ∩ T j) = 0) := by
    intro i _ j _ hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hT_lt i j hlt
    · exact absurd rfl hij
    · rw [Set.inter_comm]
      exact hT_lt j i hgt
  have h_union : canonicalHexagon = ⋃ i ∈ (Finset.univ : Finset (Fin 6)), T i := by
    apply Subset.antisymm
    · intro p hp
      rw [mem_canonicalHexagon_iff, abs_le, abs_le, abs_le] at hp
      have hv : ∀ i : Fin 6, ∀ {x y z : EuclideanSpace ℝ (Fin 2)},
          x ∈ ({0, canonicalHexagonVertices i, canonicalHexagonVertices (i + 1)} : Set _) →
          y ∈ ({0, canonicalHexagonVertices i, canonicalHexagonVertices (i + 1)} : Set _) →
          z ∈ ({0, canonicalHexagonVertices i, canonicalHexagonVertices (i + 1)} : Set _) →
          ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
          a • x + b • y + c • z ∈ ⋃ j ∈ (Finset.univ : Finset (Fin 6)), T j := by
        intro i x y z hx hy hz a b c ha hb hc habc
        refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, ?_⟩
        exact mem_convex_of_three_pts (convex_convexHull ℝ _) (subset_convexHull ℝ _ hx)
          (subset_convexHull ℝ _ hy) (subset_convexHull ℝ _ hz) ha hb hc habc
      by_cases hy0 : 0 ≤ p 1
      · by_cases h1 : p 1 ≤ p 0
        · have hp_eq : p = ((2 - p 0 - p 1) / 2) • (0 : EuclideanSpace ℝ (Fin 2)) +
              ((p 0 - p 1) / 2) • canonicalHexagonVertices 5 +
              p 1 • canonicalHexagonVertices 0 := by
            ext j; fin_cases j <;> simp [canonicalHexagonVertices_def]
          rw [hp_eq]
          exact hv 5 (by simp) (by simp) (by simp)
            (by linarith [hp.2.1.2]) (by linarith) hy0 (by ring)
        · by_cases h2 : -p 1 ≤ p 0
          · have hp_eq : p = (1 - p 1) • (0 : EuclideanSpace ℝ (Fin 2)) +
                ((p 1 + p 0) / 2) • canonicalHexagonVertices 0 +
                ((p 1 - p 0) / 2) • canonicalHexagonVertices 1 := by
              ext j; fin_cases j <;> simp [canonicalHexagonVertices_def] <;> ring
            rw [hp_eq]
            exact hv 0 (by simp) (by simp) (by simp)
              (by linarith [hp.1.2]) (by linarith) (by linarith) (by ring)
          · have hp_eq : p = ((2 + p 0 - p 1) / 2) • (0 : EuclideanSpace ℝ (Fin 2)) +
                p 1 • canonicalHexagonVertices 1 +
                ((-p 0 - p 1) / 2) • canonicalHexagonVertices 2 := by
              ext j; fin_cases j <;> simp [canonicalHexagonVertices_def]
            rw [hp_eq]
            exact hv 1 (by simp) (by simp) (by simp)
              (by linarith [hp.2.2.1]) hy0 (by linarith) (by ring)
      · by_cases h1 : -p 1 ≤ -p 0
        · have hp_eq : p = ((2 + p 0 + p 1) / 2) • (0 : EuclideanSpace ℝ (Fin 2)) +
              ((-p 0 + p 1) / 2) • canonicalHexagonVertices 2 +
              (-p 1) • canonicalHexagonVertices 3 := by
            ext j; fin_cases j <;> simp [canonicalHexagonVertices_def]
          rw [hp_eq]
          exact hv 2 (by simp) (by simp) (by simp)
            (by linarith [hp.2.1.1]) (by linarith) (by linarith) (by ring)
        · by_cases h2 : p 1 ≤ -p 0
          · have hp_eq : p = (1 + p 1) • (0 : EuclideanSpace ℝ (Fin 2)) +
                ((-p 1 - p 0) / 2) • canonicalHexagonVertices 3 +
                ((-p 1 + p 0) / 2) • canonicalHexagonVertices 4 := by
              ext j; fin_cases j <;> simp [canonicalHexagonVertices_def] <;> ring
            rw [hp_eq]
            exact hv 3 (by simp) (by simp) (by simp)
              (by linarith [hp.1.1]) (by linarith) (by linarith) (by ring)
          · have hp_eq : p = ((2 - p 0 + p 1) / 2) • (0 : EuclideanSpace ℝ (Fin 2)) +
                (-p 1) • canonicalHexagonVertices 4 +
                ((p 0 + p 1) / 2) • canonicalHexagonVertices 5 := by
              ext j; fin_cases j <;> simp [canonicalHexagonVertices_def]
            rw [hp_eq]
            exact hv 4 (by simp) (by simp) (by simp)
              (by linarith [hp.2.2.2]) (by linarith) (by linarith) (by ring)
    · refine Set.iUnion₂_subset fun i _ ↦
        convexHull_min ?_ isConvexBody_canonicalHexagon.1.convex
      rintro _ (rfl | rfl | rfl)
      · rw [mem_canonicalHexagon_iff]; norm_num
      · exact subset_convexHull ℝ _ ⟨i, rfl⟩
      · exact subset_convexHull ℝ _ ⟨i + 1, rfl⟩
  rw [h_union, measureReal_biUnion_eq_sum Finset.univ
    (fun i _ ↦ ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.nullMeasurableSet)
    (fun i _ ↦ ((Set.toFinite _).isCompact_convexHull ℝ).measure_lt_top.ne) hT_disj,
    Finset.sum_congr rfl fun i _ ↦ hT_vol i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private lemma volumeReal_and_int_topCapTriangle {w : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) 2) :
    volume.real (topCapTriangle w) = w - 1 ∧
      volume.real (topCapTriangle w) * cenY (topCapTriangle w) = ((2 + w) / 3) * (w - 1) := by
  rcases eq_or_lt_of_le hw.1 with rfl | hw1
  · have hsub : topCapTriangle 1 ⊆ {p : EuclideanSpace ℝ (Fin 2) | p 1 = 1} := by
      refine convexHull_min ?_ ?_
      · rintro _ (rfl | rfl | rfl) <;> simp [canonicalHexagonVertices_def, apexPoint_def]
      · intro x hx y hy a b ha hb hab
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        rw [hx, hy]; linear_combination hab
    have hvol0 : volume (topCapTriangle 1) = 0 :=
      measure_mono_null hsub (volume_hyperplane_eq_zero _ ker_coord1_ne_top 1)
    simp [measureReal_def, hvol0]
  · have hdet : 0 < (apexPoint w 0 - canonicalHexagonVertices 0 0) *
        (canonicalHexagonVertices 1 1 - canonicalHexagonVertices 0 1) -
        (canonicalHexagonVertices 1 0 - canonicalHexagonVertices 0 0) *
        (apexPoint w 1 - canonicalHexagonVertices 0 1) := by
      simp [canonicalHexagonVertices_def, apexPoint_def]; linarith
    obtain ⟨hvol, hcen⟩ := volumeReal_and_cenY_triangle hdet
    have hvol' : volume.real (topCapTriangle w) = w - 1 := by
      rw [topCapTriangle_def, hvol]; simp [canonicalHexagonVertices_def, apexPoint_def]; ring
    have hcen' : cenY (topCapTriangle w) = (2 + w) / 3 := by
      rw [topCapTriangle_def, hcen]; simp [canonicalHexagonVertices_def, apexPoint_def]; ring
    exact ⟨hvol', by rw [hvol', hcen', mul_comm]⟩

private lemma volumeReal_and_int_wingTriangleRight {w z : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) 2)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    volume.real (wingTriangleRight w z) = z * (2 - w) / w ∧
      volume.real (wingTriangleRight w z) * cenY (wingTriangleRight w z) =
        (1 / 3 : ℝ) * (2 + z * ((2 - 2 * w) / w)) * (z * (2 - w) / w) := by
  have hw0 : w ≠ 0 := by linarith [hw.1]
  have hdet_eq : (canonicalHexagonVertices 5 0 - canonicalHexagonVertices 0 0) *
      (wingControlRight w z 1 - canonicalHexagonVertices 0 1) -
      (wingControlRight w z 0 - canonicalHexagonVertices 0 0) *
      (canonicalHexagonVertices 5 1 - canonicalHexagonVertices 0 1) =
      2 * z * (2 - w) / w := by
    simp [canonicalHexagonVertices_def, wingControlRight_def]; field_simp [hw0]; ring
  by_cases hzero : z * (2 - w) = 0
  · have hzw : z = 0 ∨ w = 2 := by
      rcases mul_eq_zero.mp hzero with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr (by linarith)
    have hvol0 : volume.real (wingTriangleRight w z) = 0 := by
      rcases hzw with rfl | rfl
      · have hsub : wingTriangleRight w 0 ⊆
            {p : EuclideanSpace ℝ (Fin 2) | p 0 + p 1 = 2} := by
          refine convexHull_min ?_ ?_
          · rintro _ (rfl | rfl | rfl) <;>
              simp [canonicalHexagonVertices_def, wingControlRight_def] <;> ring
          · intro x hx y hy a b ha hb hab
            simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
            linear_combination a * hx + b * hy + 2 * hab
        rw [measureReal_def, measure_mono_null hsub
          (volume_hyperplane_eq_zero _ ker_add_coords_ne_top 2), ENNReal.toReal_zero]
      · have hsub : wingTriangleRight 2 z ⊆
            {p : EuclideanSpace ℝ (Fin 2) | p 0 + p 1 = 2} := by
          refine convexHull_min ?_ ?_
          · rintro _ (rfl | rfl | rfl) <;>
              simp [canonicalHexagonVertices_def, wingControlRight_def] <;> ring
          · intro x hx y hy a b ha hb hab
            simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
            linear_combination a * hx + b * hy + 2 * hab
        rw [measureReal_def, measure_mono_null hsub
          (volume_hyperplane_eq_zero _ ker_add_coords_ne_top 2), ENNReal.toReal_zero]
    have hrhs0 : z * (2 - w) / w = 0 := by rw [hzero, zero_div]
    rw [hvol0, hrhs0]; simp
  · have hmul_pos : 0 < z * (2 - w) :=
      lt_of_le_of_ne (mul_nonneg hz.1 (sub_nonneg.mpr hw.2)) (Ne.symm hzero)
    have hdet : 0 < 2 * z * (2 - w) / w := div_pos (by linarith) (by linarith [hw.1])
    obtain ⟨hvol, hcen⟩ := volumeReal_and_cenY_triangle (hdet_eq ▸ hdet)
    have hvol' : volume.real (wingTriangleRight w z) = z * (2 - w) / w := by
      rw [wingTriangleRight_def, hvol, hdet_eq]; ring
    have hcen' : cenY (wingTriangleRight w z) = (2 + z * ((2 - 2 * w) / w)) / 3 := by
      rw [wingTriangleRight_def, hcen];
      simp [canonicalHexagonVertices_def, wingControlRight_def]; ring
    exact ⟨hvol', by rw [hvol', hcen']; ring⟩

/-- Left wing `wingTriangleLeft w z` is the horizontal reflection of `wingTriangleRight w z`. -/
theorem wingTriangleLeft_eq_image (w z : ℝ) :
    wingTriangleLeft w z = horizReflect '' wingTriangleRight w z := by
  rw [wingTriangleLeft_def, wingTriangleRight_def, ← LinearIsometryEquiv.coe_toLinearEquiv,
    ← LinearEquiv.coe_toAffineEquiv, ← AffineEquiv.coe_toAffineMap,
    AffineMap.image_convexHull]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨canonicalHexagonVertices 0, Or.inl rfl,
        by ext i; fin_cases i <;> simp [horizReflect_apply, canonicalHexagonVertices_def]⟩
    · exact ⟨canonicalHexagonVertices 5, Or.inr (Or.inl rfl),
        by ext i; fin_cases i <;> simp [horizReflect_apply, canonicalHexagonVertices_def]⟩
    · exact ⟨wingControlRight w z, Or.inr (Or.inr rfl),
        by ext i; fin_cases i <;>
          simp [horizReflect_apply, wingControlRight_def, wingControlLeft_def]⟩
  · rintro ⟨q, rfl | rfl | rfl, rfl⟩
    · left; ext i; fin_cases i <;> simp [horizReflect_apply, canonicalHexagonVertices_def]
    · right; left; ext i; fin_cases i <;> simp [horizReflect_apply, canonicalHexagonVertices_def]
    · right; right; ext i; fin_cases i <;>
      simp [horizReflect_apply, wingControlRight_def, wingControlLeft_def]

/-- Outer left cap `outerCapTriangleLeft w z` is the horizontal reflection of
`outerCapTriangleRight w z`. -/
theorem outerCapTriangleLeft_eq_image (w z : ℝ) :
    outerCapTriangleLeft w z = horizReflect '' outerCapTriangleRight w z := by
  rw [outerCapTriangleLeft_def, outerCapTriangleRight_def, ← LinearIsometryEquiv.coe_toLinearEquiv,
    ← LinearEquiv.coe_toAffineEquiv, ← AffineEquiv.coe_toAffineMap,
    AffineMap.image_convexHull]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨wingControlRight w z, Or.inl rfl,
        by ext i; fin_cases i <;>
          simp [horizReflect_apply, wingControlRight_def, wingControlLeft_def]⟩
    · exact ⟨canonicalHexagonVertices 5, Or.inr (Or.inl rfl),
        by ext i; fin_cases i <;> simp [horizReflect_apply, canonicalHexagonVertices_def]⟩
    · exact ⟨wingTipRight w, Or.inr (Or.inr rfl), by
        ext i; fin_cases i
        · simp [horizReflect_apply, wingTipRight_def, wingTipLeft]; ring
        · simp [horizReflect_apply, wingTipRight_def, wingTipLeft]⟩
  · rintro ⟨q, rfl | rfl | rfl, rfl⟩
    · left; ext i; fin_cases i <;>
      simp [horizReflect_apply, wingControlRight_def, wingControlLeft_def]
    · right; left; ext i; fin_cases i <;> simp [horizReflect_apply, canonicalHexagonVertices_def]
    · right; right; ext i; fin_cases i
      · simp [horizReflect_apply, wingTipRight_def, wingTipLeft]; ring
      · simp [horizReflect_apply, wingTipRight_def, wingTipLeft]

private lemma volumeReal_and_int_wingTriangleLeft {w z : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) 2)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    volume.real (wingTriangleLeft w z) = z * (2 - w) / w ∧
      volume.real (wingTriangleLeft w z) * cenY (wingTriangleLeft w z) =
        (1 / 3 : ℝ) * (2 + z * ((2 - 2 * w) / w)) * (z * (2 - w) / w) := by
  obtain ⟨hvol, hint⟩ := volumeReal_and_int_wingTriangleRight hw hz
  have hvolL : volume.real (wingTriangleLeft w z) = volume.real (wingTriangleRight w z) := by
    let e := horizReflect.toHomeomorph.toMeasurableEquiv
    have himg : horizReflect '' wingTriangleRight w z = e.symm ⁻¹' wingTriangleRight w z := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      have hsym_eq : e.symm x = horizReflect x := by ext i; fin_cases i <;> rfl
      rw [hsym_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩
        convert hy using 1
        ext i; fin_cases i <;> simp [horizReflect_apply]
      · intro hx
        exact ⟨horizReflect x, hx, by ext i; fin_cases i <;> simp [horizReflect_apply]⟩
    rw [wingTriangleLeft_eq_image, himg, measureReal_def,
      horizReflect.measurePreserving.symm.measure_preimage_equiv, ← measureReal_def]
  have hcenL : cenY (wingTriangleLeft w z) = cenY (wingTriangleRight w z) := by
    rw [wingTriangleLeft_eq_image, cenY_def, centroid_image_linearIsometryEquiv]
    simp [horizReflect_apply, cenY_def]
  rw [hvolL, hcenL]
  exact ⟨hvol, hint⟩

/-- Part 1 Eq. (2): for every $w \in [1, 2]$ and $z \in [0, 1]$, `lassakHeptagon w z` has area
`heptagonDelta w z / 3` and vertical centroid coordinate `heptagonCenY w z`. -/
theorem cenY_lassakHeptagon_eq {w z : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) 2)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    volume.real (lassakHeptagon w z) = heptagonDelta w z / 3 ∧
      cenY (lassakHeptagon w z) = heptagonCenY w z := by
  have hw0 : w ≠ 0 := by linarith [hw.1]
  have h_top_y : ∀ p ∈ topCapTriangle w, 1 ≤ p 1 := by
    intro p hp
    have hsub : topCapTriangle w ⊆ {q : EuclideanSpace ℝ (Fin 2) | 1 ≤ q 1} := by
      refine convexHull_min ?_ ?_
      · rintro _ (rfl | rfl | rfl) <;> simp [canonicalHexagonVertices_def, apexPoint_def, hw.1]
      · intro x hx y hy a b ha hb hab; simp only [mem_ofPred_eq, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul] at hx hy ⊢; nlinarith
    exact hsub hp
  have h_wr_xy : ∀ p ∈ wingTriangleRight w z, 2 ≤ p 0 + p 1 ∧ p 1 ≤ 1 := by
    intro p hp
    have hsub : wingTriangleRight w z ⊆
        {q : EuclideanSpace ℝ (Fin 2) | 2 ≤ q 0 + q 1 ∧ q 1 ≤ 1} := by
      refine convexHull_min ?_ ?_
      · rintro _ (rfl | rfl | rfl)
        · simp [canonicalHexagonVertices_def]; norm_num
        · simp [canonicalHexagonVertices_def]
        · simp only [wingControlRight_def, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
          have h1 : 0 ≤ z * (4 - 2 * w) / w :=
            div_nonneg (mul_nonneg hz.1 (by linarith [hw.2])) (by linarith [hw.1])
          have h2 : z * ((2 - 2 * w) / w) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hz.1 (div_nonpos_of_nonpos_of_nonneg (by linarith [hw.1])
              (by linarith [hw.1]))
          have heq : z * (2 / w) + 1 + (z * ((2 - 2 * w) / w) + 1) = 2 + z * (4 - 2 * w) / w := by
            field_simp [hw0]; ring
          exact ⟨by linarith, by linarith⟩
      · intro x hx y hy a b ha hb hab; simp only [mem_ofPred_eq, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
    exact hsub hp
  have h_wl_xy : ∀ p ∈ wingTriangleLeft w z, 2 ≤ -p 0 + p 1 ∧ p 1 ≤ 1 := by
    intro p hp
    rw [wingTriangleLeft_eq_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simpa [horizReflect_apply] using h_wr_xy q hq
  let B : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![canonicalHexagon, topCapTriangle w, wingTriangleRight w z, wingTriangleLeft w z]
  have h_union : lassakHeptagon w z = ⋃ i ∈ (Finset.univ : Finset (Fin 4)), B i := by
    ext p
    have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [huniv]
    simp only [lassakHeptagon_def, mem_union, Set.mem_iUnion, Finset.mem_insert,
      Finset.mem_singleton, exists_prop, B]
    constructor
    · rintro (((h | h) | h) | h)
      · exact ⟨0, Or.inl rfl, h⟩
      · exact ⟨1, Or.inr (Or.inl rfl), h⟩
      · exact ⟨2, Or.inr (Or.inr (Or.inl rfl)), h⟩
      · exact ⟨3, Or.inr (Or.inr (Or.inr rfl)), h⟩
    · rintro ⟨i, rfl | rfl | rfl | rfl, h⟩
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have h_lt : ∀ i j : Fin 4, i < j → volume (B i ∩ B j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      dsimp only [B, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hij ⊢
    all_goals try exact absurd hij (by decide)
    · exact sep_coord1 1
        (fun p hp ↦ (abs_le.mp ((mem_canonicalHexagon_iff p).mp hp).1).2) h_top_y
    · exact sep_add 2
        (fun p hp ↦ (abs_le.mp ((mem_canonicalHexagon_iff p).mp hp).2.1).2)
        (fun p hp ↦ (h_wr_xy p hp).1)
    · exact sep_sub 2
        (fun p hp ↦ by linarith [(abs_le.mp ((mem_canonicalHexagon_iff p).mp hp).2.2).1])
        (fun p hp ↦ by linarith [(h_wl_xy p hp).1])
    · rw [Set.inter_comm]
      exact sep_coord1 1 (fun p hp ↦ (h_wr_xy p hp).2) h_top_y
    · rw [Set.inter_comm]
      exact sep_coord1 1 (fun p hp ↦ (h_wl_xy p hp).2) h_top_y
    · refine measure_mono_null (fun p ⟨hpr, hpl⟩ ↦ ?_)
        (volume_hyperplane_eq_zero _ ker_coord1_ne_top 1)
      have h1 := (h_wr_xy p hpr).1
      have h2 := (h_wr_xy p hpr).2
      have h3 := (h_wl_xy p hpl).1
      simp only [mem_ofPred_eq]
      linarith
  have h_disj : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).Pairwise
      (fun i j ↦ volume (B i ∩ B j) = 0) := by
    intro i _ j _ hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact h_lt i j hlt
    · exact absurd rfl hij
    · rw [Set.inter_comm]
      exact h_lt j i hgt
  have hB_cpt : ∀ i ∈ (Finset.univ : Finset (Fin 4)), IsCompact (B i) := by
    intro i _
    fin_cases i
    · exact isConvexBody_canonicalHexagon.1.isCompact
    · exact (Set.toFinite _).isCompact_convexHull ℝ
    · exact (Set.toFinite _).isCompact_convexHull ℝ
    · exact (Set.toFinite _).isCompact_convexHull ℝ
  obtain ⟨hv_top, hi_top⟩ := volumeReal_and_int_topCapTriangle hw
  obtain ⟨hv_wr, hi_wr⟩ := volumeReal_and_int_wingTriangleRight hw hz
  obtain ⟨hv_wl, hi_wl⟩ := volumeReal_and_int_wingTriangleLeft hw hz
  have hvol_sum : ∑ i ∈ (Finset.univ : Finset (Fin 4)), volume.real (B i) =
      heptagonDelta w z / 3 := by
    rw [Fin.sum_univ_four]
    change volume.real canonicalHexagon + volume.real (topCapTriangle w) +
        volume.real (wingTriangleRight w z) + volume.real (wingTriangleLeft w z) =
      heptagonDelta w z / 3
    rw [volumeReal_canonicalHexagon, hv_top, hv_wr, hv_wl, heptagonDelta_def]
    field_simp [hw0]
    ring
  have hdelta_pos : 0 < heptagonDelta w z := heptagonDelta_pos hw hz
  have hvol_hep : volume.real (lassakHeptagon w z) = heptagonDelta w z / 3 := by
    rw [h_union, measureReal_biUnion_eq_sum Finset.univ
      (fun i hi ↦ (hB_cpt i hi).isClosed.nullMeasurableSet)
      (fun i hi ↦ (hB_cpt i hi).measure_lt_top.ne) h_disj, hvol_sum]
  have hcent := centroid_biUnion_eq Finset.univ
    (fun i hi ↦ (hB_cpt i hi).isClosed.nullMeasurableSet)
    (fun i hi ↦ (hB_cpt i hi).measure_lt_top.ne) h_disj
    (fun i hi ↦ continuous_id.continuousOn.integrableOn_compact (hB_cpt i hi))
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcent
  rw [← h_union] at h1
  have hcen_hep : cenY (lassakHeptagon w z) = heptagonCenY w z := by
    rw [cenY_def, h1, hvol_sum, Fin.sum_univ_four]
    change ((heptagonDelta w z / 3)⁻¹ •
        (volume.real canonicalHexagon • centroid canonicalHexagon +
          volume.real (topCapTriangle w) • centroid (topCapTriangle w) +
          volume.real (wingTriangleRight w z) • centroid (wingTriangleRight w z) +
          volume.real (wingTriangleLeft w z) • centroid (wingTriangleLeft w z))).ofLp 1 =
      heptagonCenY w z
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change (heptagonDelta w z / 3)⁻¹ *
        (volume.real canonicalHexagon * cenY canonicalHexagon +
          volume.real (topCapTriangle w) * cenY (topCapTriangle w) +
          volume.real (wingTriangleRight w z) * cenY (wingTriangleRight w z) +
          volume.real (wingTriangleLeft w z) * cenY (wingTriangleLeft w z)) =
      heptagonCenY w z
    rw [isConvexBody_canonicalHexagon.2, mul_zero, zero_add,
      hi_top, hi_wr, hi_wl, ← partOne_ratio_eq_heptagonCenY hw0, heptagonDelta_def]
    have hden1 : 6 + 2 * z * (2 - w) / w + w - 1 ≠ 0 := by
      have hterm : 0 ≤ 2 * z * (2 - w) / w :=
        div_nonneg (mul_nonneg (by linarith [hz.1]) (sub_nonneg.mpr hw.2)) (by linarith [hw.1])
      linarith [hw.1]
    have hd1 : w * 5 - w * z * 2 + w ^ 2 + z * 4 ≠ 0 := by
      nlinarith [hw.1, hw.2, hz.1, hz.2]
    have hd3 : w * 15 - w * z * 6 + w ^ 2 * 3 + z * 12 ≠ 0 := by
      nlinarith [hw.1, hw.2, hz.1, hz.2]
    field_simp [hw0, hdelta_pos.ne', hden1]
    rw [div_eq_div_iff (fun h ↦ hd3 (by linear_combination h))
      (fun h ↦ hd1 (by linear_combination h))]
    ring
  exact ⟨hvol_hep, hcen_hep⟩

/-! ### Supporting lines $L_1, L_2$, apex parameter $w \in [1, 2]$, and wing splitting -/

/-- Existence of symmetric supporting lines $L_1, L_2$ at $a_1, a_2$ meeting `x = 0` at
$u = (0, w)$ with $w \in [1, 2]$. -/
theorem exists_supporting_apex {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsConvexBody A) (hHA : canonicalHexagon ⊆ A)
    (hfr0 : canonicalHexagonVertices 0 ∈ frontier A)
    (hsym : horizReflect '' A = A) :
    ∃ w ∈ Set.Icc (1 : ℝ) 2, ∀ p ∈ A,
      (w - 1) * p 0 + p 1 ≤ w ∧ -(w - 1) * p 0 + p 1 ≤ w := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hA.convex.interior isOpen_interior hfr0.2
  obtain ⟨y₀, hy₀⟩ := hA.nonempty_interior
  have hf_le : ∀ p ∈ A, f (canonicalHexagonVertices 0) ≤ f p := by
    intro p hp
    have hcont : Continuous (fun t : ℝ ↦ f (t • y₀ + (1 - t) • p)) :=
      f.continuous.comp ((continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const))
    have hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        f (canonicalHexagonVertices 0) ≤ f (t • y₀ + (1 - t) • p) := fun t ht ↦
      (hf _ (hA.convex.combo_interior_self_mem_interior hy₀ hp ht.1 (sub_nonneg.mpr ht.2.le)
        (by ring))).le
    have h0 := (isClosed_le continuous_const hcont).closure_subset_iff.mpr
      (fun t ht ↦ hle t ht) (mem_closure_iff_nhds.mpr fun U hU ↦ by
        obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
        refine ⟨min (δ / 2) (1 / 2), hsub ?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
        · exact ⟨lt_min (half_pos hδ) (by norm_num),
            lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩)
    simpa using h0
  let c₀ : ℝ := -f !₂[1, 0]
  let c₁ : ℝ := -f !₂[0, 1]
  have hf_apply : ∀ p : EuclideanSpace ℝ (Fin 2), -f p = c₀ * p 0 + c₁ * p 1 := by
    intro p
    have hp : p = p 0 • !₂[(1 : ℝ), 0] + p 1 • !₂[0, 1] := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hp]
    simp only [c₀, c₁, map_add, map_smul, smul_eq_mul]
    ring
  have hf_ge : ∀ p ∈ A, -f p ≤ -f (canonicalHexagonVertices 0) := fun p hp ↦
    neg_le_neg (hf_le p hp)
  have ha1_val : -f (canonicalHexagonVertices 0) = c₀ + c₁ := by
    rw [hf_apply]; simp [canonicalHexagonVertices_def]
  have hvA : ∀ i : Fin 6, canonicalHexagonVertices i ∈ A := fun i ↦
    hHA (subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hc0_nonneg : 0 ≤ c₀ := by
    have h := hf_ge (canonicalHexagonVertices 1) (hvA 1)
    rw [hf_apply, ha1_val] at h
    simp [canonicalHexagonVertices_def] at h
    linarith
  have hc1_nonneg : 0 ≤ c₁ := by
    have h := hf_ge (canonicalHexagonVertices 4) (hvA 4)
    rw [hf_apply, ha1_val] at h
    simp [canonicalHexagonVertices_def] at h
    linarith
  have hc0_le_c1 : c₀ ≤ c₁ := by
    have h := hf_ge (canonicalHexagonVertices 5) (hvA 5)
    rw [hf_apply, ha1_val] at h
    simp [canonicalHexagonVertices_def] at h
    linarith
  have hc1_pos : 0 < c₁ := by
    have hlt := neg_lt_neg (hf y₀ hy₀)
    rw [ha1_val] at hlt
    by_contra hnot
    have hc1_0 : c₁ = 0 := le_antisymm (not_lt.mp hnot) hc1_nonneg
    have hc0_0 : c₀ = 0 := le_antisymm (hc0_le_c1.trans hc1_0.le) hc0_nonneg
    rw [hf_apply, hc0_0, hc1_0] at hlt
    simp at hlt
  refine ⟨1 + c₀ / c₁, ⟨le_add_of_nonneg_right (div_nonneg hc0_nonneg hc1_pos.le), ?_⟩, ?_⟩
  · have hdiv : c₀ / c₁ ≤ 1 := (div_le_one hc1_pos).mpr hc0_le_c1
    linarith
  · intro p hp
    have h1 := hf_ge p hp
    rw [hf_apply, ha1_val] at h1
    have hsym_p : horizReflect p ∈ A := hsym ▸ ⟨p, hp, rfl⟩
    have h2 := hf_ge (horizReflect p) hsym_p
    rw [hf_apply, ha1_val] at h2
    simp only [horizReflect_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    have hdiv1 : (c₀ * p 0 + c₁ * p 1) / c₁ ≤ (c₀ + c₁) / c₁ :=
      div_le_div_of_nonneg_right h1 hc1_pos.le
    have hdiv2 : (c₀ * -p 0 + c₁ * p 1) / c₁ ≤ (c₀ + c₁) / c₁ :=
      div_le_div_of_nonneg_right h2 hc1_pos.le
    field_simp [hc1_pos.ne'] at hdiv1 hdiv2 ⊢
    exact ⟨by linarith, by linarith⟩

/-- Any upper-truncated body $A$ bounded by the supporting lines $L_1, L_2$ lies inside
`lassakPentagon w = lassakHeptagon w 1`. -/
theorem subset_lassakPentagon {w : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) 2)
    {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hsub : A ⊆ canonicalHexagon ∪ starTriangle 0 ∪ starTriangle 1 ∪ starTriangle 2)
    (hL : ∀ p ∈ A, (w - 1) * p 0 + p 1 ≤ w ∧ -(w - 1) * p 0 + p 1 ≤ w) :
    A ⊆ lassakPentagon w := by
  have hw0 : w ≠ 0 := by linarith [hw.1]
  intro p hp
  obtain ⟨hL1, hL2⟩ := hL p hp
  rcases hsub hp with ((hpHex | hp0) | hp1) | hp2
  · exact Or.inl (Or.inl (Or.inl hpHex))
  · rcases mem_starTriangle_coord_bounds hp0 with ⟨_, h0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ |
      ⟨h4, _⟩ | ⟨h5, _⟩
    · refine Or.inl (Or.inr ?_)
      rw [wingTriangleRight_def]
      rcases lt_or_eq_of_le hw.2 with hw2 | rfl
      · have hw2_ne : 2 - w ≠ 0 := sub_ne_zero.mpr hw2.ne'
        have hp_eq : p =
            ((2 - p 0 + p 1) / 2) • canonicalHexagonVertices 0 +
            ((w - (w - 1) * p 0 - p 1) / (2 - w)) • canonicalHexagonVertices 5 +
            ((w * (p 0 + p 1 - 2)) / (2 * (2 - w))) • wingControlRight w 1 := by
          ext j; fin_cases j <;>
            simp [canonicalHexagonVertices_def, wingControlRight_def] <;>
            field_simp [hw0, hw2_ne] <;> ring
        rw [hp_eq]
        exact mem_convex_of_three_pts (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (div_nonneg (by linarith [h0.2.2]) (by norm_num))
          (div_nonneg (by linarith) (by linarith))
          (div_nonneg (mul_nonneg (by linarith [hw.1]) (by linarith [h0.1])) (by linarith))
          (by field_simp [hw0, hw2_ne]; ring)
      · have hsum2 : p 0 + p 1 = 2 := le_antisymm (by linarith) h0.1
        have hp_eq : p =
            ((2 - p 0 + p 1) / 2) • canonicalHexagonVertices 0 +
            ((p 0 - p 1) / 2) • canonicalHexagonVertices 5 +
            (0 : ℝ) • wingControlRight 2 1 := by
          ext j; fin_cases j <;>
            simp [canonicalHexagonVertices_def, wingControlRight_def] <;> linarith [hsum2]
        rw [hp_eq]
        exact mem_convex_of_three_pts (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (div_nonneg (by linarith [h0.2.2]) (by norm_num))
          (div_nonneg (by linarith [h0.1, h0.2.1]) (by norm_num))
          le_rfl (by ring)
    all_goals contradiction
  · rcases mem_starTriangle_coord_bounds hp1 with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ |
      ⟨h4, _⟩ | ⟨h5, _⟩
    · contradiction
    · refine Or.inl (Or.inl (Or.inr ?_))
      rw [topCapTriangle_def]
      rcases eq_or_lt_of_le hw.1 with rfl | hw1
      · have hy1 : p 1 = 1 := le_antisymm (by linarith) h1.1
        have hp_eq : p = ((1 + p 0) / 2) • canonicalHexagonVertices 0 +
            (0 : ℝ) • apexPoint 1 + ((1 - p 0) / 2) • canonicalHexagonVertices 1 := by
          ext j; fin_cases j <;> simp [canonicalHexagonVertices_def, apexPoint_def, hy1] <;> ring
        rw [hp_eq]
        exact mem_convex_of_three_pts (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (by linarith [h1.2.2]) le_rfl (by linarith [h1.2.1]) (by ring)
      · have hw1_ne : w - 1 ≠ 0 := sub_ne_zero.mpr hw1.ne'
        have hp_eq : p = ((w + (w - 1) * p 0 - p 1) / (2 * (w - 1))) • canonicalHexagonVertices 0 +
            ((p 1 - 1) / (w - 1)) • apexPoint w +
            ((w - (w - 1) * p 0 - p 1) / (2 * (w - 1))) • canonicalHexagonVertices 1 := by
          ext j; fin_cases j <;>
            simp [canonicalHexagonVertices_def, apexPoint_def] <;> field_simp [hw1_ne] <;> ring
        rw [hp_eq]
        exact mem_convex_of_three_pts (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (div_nonneg (by linarith) (by linarith))
          (div_nonneg (by linarith [h1.1]) (by linarith))
          (div_nonneg (by linarith) (by linarith))
          (by field_simp [hw1_ne]; ring)
    all_goals contradiction
  · rcases mem_starTriangle_coord_bounds hp2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩ |
      ⟨h4, _⟩ | ⟨h5, _⟩
    · contradiction
    · contradiction
    · refine Or.inr ?_
      rw [wingTriangleLeft_eq_image]
      refine ⟨horizReflect p, ?_, horizReflect.left_inv p⟩
      rw [wingTriangleRight_def]
      rcases lt_or_eq_of_le hw.2 with hw2 | rfl
      · have hw2_ne : 2 - w ≠ 0 := sub_ne_zero.mpr hw2.ne'
        have hp_eq : horizReflect p =
            ((2 + p 0 + p 1) / 2) • canonicalHexagonVertices 0 +
            ((w + (w - 1) * p 0 - p 1) / (2 - w)) • canonicalHexagonVertices 5 +
            ((w * (-p 0 + p 1 - 2)) / (2 * (2 - w))) • wingControlRight w 1 := by
          ext j; fin_cases j <;>
            simp [horizReflect_apply, canonicalHexagonVertices_def, wingControlRight_def] <;>
            field_simp [hw0, hw2_ne] <;> ring
        rw [hp_eq]
        exact mem_convex_of_three_pts (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (div_nonneg (by linarith [h2.2.2]) (by norm_num))
          (div_nonneg (by linarith) (by linarith))
          (div_nonneg (mul_nonneg (by linarith [hw.1]) (by linarith [h2.1])) (by linarith))
          (by field_simp [hw0, hw2_ne]; ring)
      · have hsum2 : -p 0 + p 1 = 2 := le_antisymm (by linarith) h2.1
        have hp_eq : horizReflect p =
            ((2 + p 0 + p 1) / 2) • canonicalHexagonVertices 0 +
            ((-p 0 - p 1) / 2) • canonicalHexagonVertices 5 +
            (0 : ℝ) • wingControlRight 2 1 := by
          ext j; fin_cases j <;>
            simp [horizReflect_apply, canonicalHexagonVertices_def, wingControlRight_def] <;>
            linarith [hsum2]
        rw [hp_eq]
        exact mem_convex_of_three_pts (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (div_nonneg (by linarith [h2.2.2]) (by norm_num))
          (div_nonneg (by linarith [h2.1, h2.2.1]) (by norm_num))
          le_rfl (by ring)
    all_goals contradiction

private lemma mem_convexHull_three_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y z p : E) :
    p ∈ convexHull ℝ ({x, y, z} : Set E) ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ a • x + b • y + c • z = p := by
  constructor
  · intro hp
    let S : Set E := {q | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      a • x + b • y + c • z = q}
    have hS_conv : Convex ℝ S := by
      rintro q₁ ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, h1, rfl⟩
        q₂ ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, h2, rfl⟩ u v hu hv huv
      refine ⟨u * a₁ + v * a₂, u * b₁ + v * b₂, u * c₁ + v * c₂,
        by positivity, by positivity, by positivity,
        by linear_combination u * h1 + v * h2 + huv, ?_⟩
      module
    have hsub : ({x, y, z} : Set E) ⊆ S := by
      rintro q (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    exact convexHull_min hsub hS_conv hp
  · rintro ⟨a, b, c, ha, hb, hc, habc, rfl⟩
    exact mem_convex_of_three_pts (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) ha hb hc habc

/-- Splitting the full right wing `wingTriangleRight w 1` along `a_6 p_1(z)` into
`wingTriangleRight w z` and `outerCapTriangleRight w z` for $z \in (0, 1)$. -/
theorem wingRight_one_subset_union {w z : ℝ} (hw : w ∈ Set.Icc (1 : ℝ) 2)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    wingTriangleRight w 1 ⊆ wingTriangleRight w z ∪ outerCapTriangleRight w z := by
  have hw0 : w ≠ 0 := by linarith [hw.1]
  have hz0 : z ≠ 0 := hz.1.ne'
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.ne'
  have hp1_comb : wingControlRight w z =
      (1 - z) • canonicalHexagonVertices 0 + z • wingTipRight w := by
    ext j; fin_cases j <;>
      simp [wingControlRight_def, canonicalHexagonVertices_def, wingTipRight_def] <;>
        field_simp [hw0] <;> ring
  have hm1_eq : wingControlRight w 1 = wingTipRight w := by
    ext j; fin_cases j
    · simp [wingControlRight_def, wingTipRight_def]; field_simp [hw0]
    · simp [wingControlRight_def, wingTipRight_def]; field_simp [hw0]; ring
  intro p hp
  rw [wingTriangleRight_def, hm1_eq, mem_convexHull_three_iff] at hp
  obtain ⟨a, b, c, ha, hb, hc, habc, rfl⟩ := hp
  by_cases hsplit : c ≤ z * (a + c)
  · left
    rw [wingTriangleRight_def, mem_convexHull_three_iff]
    refine ⟨a - c * (1 - z) / z, b, c / z, ?_, hb, div_nonneg hc hz.1.le, ?_, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ hz.1]; linarith
    · field_simp [hz0]; ring_nf at *; linear_combination z * habc
    · rw [hp1_comb]
      have h1 : (c / z) • ((1 - z) • canonicalHexagonVertices 0 + z • wingTipRight w) =
          (c * (1 - z) / z) • canonicalHexagonVertices 0 + c • wingTipRight w := by
        rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hz0]; ring_nf
      rw [h1]
      module
  · push Not at hsplit
    right
    rw [outerCapTriangleRight_def, mem_convexHull_three_iff]
    refine ⟨a / (1 - z), b, c - a * z / (1 - z),
      div_nonneg ha (sub_nonneg.mpr hz.2.le), hb, ?_, ?_, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ (sub_pos.mpr hz.2)]; linarith
    · field_simp [hz1]; ring_nf at *; linear_combination (1 - z) * habc
    · rw [hp1_comb]
      have h1 : (a / (1 - z)) • ((1 - z) • canonicalHexagonVertices 0 + z • wingTipRight w) =
          a • canonicalHexagonVertices 0 + (a * z / (1 - z)) • wingTipRight w := by
        rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hz1]; ring_nf
      rw [h1]
      module

end Papers.arxiv_2202_01815
