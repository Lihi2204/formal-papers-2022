module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Regions exhibiting
   stationary values of average cross section", arXiv:2211.09704 (v1),
   https://arxiv.org/abs/2211.09704. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.OrthogonalGroup
public import PaperLib.Geometry.Convex.StarBody
public import PaperLib.MeasureTheory.Geometric.SubspaceBall
public import Mathlib.Analysis.Convex.Star
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Core Definitions for Stationary Average Cross-Sectional Regions

Core geometric, measure-theoretic, and variational definitions for `arXiv:2211.09704v1`
(*Regions exhibiting stationary values of average cross section* by Kyeong Min Kim), stated on
canonical `EuclideanSpace ℝ (Fin n)`, `Metric.ball`, `Metric.closedBall`, `Metric.sphere`,
`MeasureTheory.volume`, `MeasureTheory.Measure.toSphere`, `EuclideanSpace.unitBallVolume`,
`TauCeti.roundSphereVolume`, `TauCeti.orthogonalGroupMeasure`, `Convex.starSetOfSphereFun`, and
`Convex.centroid` carriers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.09704».coordInclusion`, `Papers.«arxiv-2211.09704».orthogonalSliceEmbed`:
  isometric coordinate inclusion $\mathbb{R}^m \hookrightarrow \mathbb{R}^n$ and its
  $O(n)$-rotated slice embeddings.
* `Papers.«arxiv-2211.09704».avgCrossSectionENNReal`,
  `Papers.«arxiv-2211.09704».avgCrossSection`: $O(n)$-Haar-averaged $m$-dimensional
  cross-sectional volume through the origin.
* `Papers.«arxiv-2211.09704».radialKernelThickness`,
  `Papers.«arxiv-2211.09704».starThickness`: radial kernel representation (Eq. 3.13) and
  star-shaped boundary integral representation (Eq. 3.3) of $T(m, n)$.
* `Papers.«arxiv-2211.09704».radialDir`: unit radial direction map $x \mapsto x / \|x\|$ on
  $\mathbb{R}^n \setminus \{0\}$, bridged to `Convex.starSetOfSphereFun`.
* `Papers.«arxiv-2211.09704».regionMoment`, `Papers.«arxiv-2211.09704».axialMoment`:
  first moment vector $M(\Omega) = \int_\Omega x \, dx$ (bridged to `Convex.centroid`,
  Eqs. 1.2--1.3) and scalar axial moment.
* `Papers.«arxiv-2211.09704».IsStationaryBoundaryPoint`,
  `Papers.«arxiv-2211.09704».polarStationaryEq`, `Papers.«arxiv-2211.09704».cylRadiusSq`,
  `Papers.«arxiv-2211.09704».axialCoord`, `Papers.«arxiv-2211.09704».transverseRadiusSq`,
  `Papers.«arxiv-2211.09704».cylindricalRegion`, `Papers.«arxiv-2211.09704».criticalMu`,
  `Papers.«arxiv-2211.09704».eccentricityMu`: stationary boundary equations (Eqs. 4.6, 5.8, 6.4,
  6.8), hyper-cylindrical regions (Eqs. 6.5--6.8, 7.36--7.37), and critical/eccentricity
  multiplier parametrizations (Eqs. 7.3--7.4).

## Source correspondence

* `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex`, Eqs. (1.2)--(1.4), (2.17)--(2.18),
  (3.3), (3.13), (4.6), (5.8), (6.4)--(6.8), (7.3)--(7.4), (7.36)--(7.37) (`arXiv:2211.09704v1`).
  See `Papers/arxiv-2211.09704/README.md` (`## Formalization Notes`) for downstream equation
  repairs.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_09704

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

/-! ### Unit ball volumes and unit sphere areas -/

/-- The Lebesgue volume of the open unit ball in `EuclideanSpace ℝ (Fin n)` agrees with
`EuclideanSpace.unitBallVolume n` ($V_n = \pi^{n/2} / \Gamma(n/2 + 1)$). -/
theorem volume_real_ball_one_eq_unitBallVolume (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1) =
      EuclideanSpace.unitBallVolume n := by
  rcases n with _ | n
  · rw [EuclideanSpace.unitBallVolume_zero, measureReal_def,
      TauCeti.volume_eq_one_of_subsingleton ⟨0, mem_ball_self zero_lt_one⟩]
    simp
  · rw [EuclideanSpace.unitBallVolume_def, measureReal_def, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    have hpos : 0 ≤ Real.sqrt Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) := by
      have hgam : 0 < Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) :=
        Real.Gamma_pos_of_pos (by positivity)
      positivity
    rw [ENNReal.toReal_ofReal hpos, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_pos.le]
    ring_nf

/-- The Lebesgue volume of an open Euclidean ball of positive radius $R > 0$ in $\mathbb{R}^n$
equals $V_n R^n$. -/
theorem volume_real_ball_eq_unitBallVolume_mul_pow (n : ℕ) {R : ℝ} (hR : 0 < R) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 R) =
      EuclideanSpace.unitBallVolume n * R ^ n := by
  rcases n with _ | n
  · rw [EuclideanSpace.unitBallVolume_zero, pow_zero, mul_one, measureReal_def,
      TauCeti.volume_eq_one_of_subsingleton ⟨0, mem_ball_self hR⟩]
    simp
  · rw [EuclideanSpace.unitBallVolume_def, measureReal_def, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin]
    have hpos : 0 ≤ Real.sqrt Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) := by
      have hgam : 0 < Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) :=
        Real.Gamma_pos_of_pos (by positivity)
      positivity
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
      ENNReal.toReal_ofReal hpos, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_pos.le]
    ring_nf

theorem unitBallVolume_nonneg (n : ℕ) : 0 ≤ EuclideanSpace.unitBallVolume n :=
  (EuclideanSpace.unitBallVolume_pos n).le

@[scoped simp]
theorem unitBallVolume_three : EuclideanSpace.unitBallVolume 3 = 4 / 3 * Real.pi := by
  rw [← volume_real_ball_one_eq_unitBallVolume, measureReal_def,
    EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

@[scoped simp]
theorem unitBallVolume_four : EuclideanSpace.unitBallVolume 4 = Real.pi ^ 2 / 2 := by
  rw [EuclideanSpace.unitBallVolume_def]
  have h1 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
  have h2 : (2 : ℝ) + 1 = (2 : ℕ) + 1 := by norm_num
  rw [h1, Real.rpow_two, h2, Real.Gamma_nat_eq_factorial]
  norm_num

@[scoped simp]
theorem roundSphereVolume_zero : TauCeti.roundSphereVolume 0 = 2 := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    show (((0 : ℕ) : ℝ) + 1) / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have hpi : (0 : ℝ) < Real.pi ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  field_simp

@[scoped simp]
theorem roundSphereVolume_one : TauCeti.roundSphereVolume 1 = 2 * Real.pi := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  norm_num

@[scoped simp]
theorem roundSphereVolume_two : TauCeti.roundSphereVolume 2 = 4 * Real.pi := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have h : (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  rw [h, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.sqrt_eq_rpow,
    show (1 / 2 + 1 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add Real.pi_pos, Real.rpow_one]
  have hpi : (0 : ℝ) < Real.pi ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  field_simp
  ring

@[scoped simp]
theorem roundSphereVolume_three : TauCeti.roundSphereVolume 3 = 2 * Real.pi ^ 2 := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have h : (((3 : ℕ) : ℝ) + 1) / 2 = 2 := by norm_num
  have h2 : (2 : ℝ) = (1 : ℕ) + 1 := by norm_num
  rw [h, Real.rpow_two, h2, Real.Gamma_nat_eq_factorial]
  norm_num

/-- The total surface measure `toSphere.real univ` on `EuclideanSpace ℝ (Fin (n + 1))` equals
`TauCeti.roundSphereVolume n` ($S_n$). -/
theorem toSphere_real_univ_eq_roundSphereVolume (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ =
      TauCeti.roundSphereVolume n := by
  rw [measureReal_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, Nat.cast_add, Nat.cast_one,
    ENNReal.toReal_ofReal (by positivity)]

/-! ### Canonical subspace slice embeddings and average cross-sectional thickness -/

private def coordInclusionLinear (m n : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 fun i : Fin n ↦ if h : (i : ℕ) < m then y ⟨i, h⟩ else 0
  map_add' y₁ y₂ := by
    ext i
    simp only [PiLp.add_apply]
    change (if h : (i : ℕ) < m then (y₁ + y₂) ⟨i, h⟩ else 0) =
      (if h : (i : ℕ) < m then y₁ ⟨i, h⟩ else 0) + (if h : (i : ℕ) < m then y₂ ⟨i, h⟩ else 0)
    split_ifs <;> simp
  map_smul' c y := by
    ext i
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    change (if h : (i : ℕ) < m then (c • y) ⟨i, h⟩ else 0) =
      c * (if h : (i : ℕ) < m then y ⟨i, h⟩ else 0)
    split_ifs <;> simp

/-- Canonical isometric coordinate inclusion $\mathbb{R}^m \hookrightarrow \mathbb{R}^n$ sending
$y \in \mathbb{R}^m$ to $(y_1, \dots, y_m, 0, \dots, 0) \in \mathbb{R}^n$. -/
def coordInclusion {m n : ℕ} (hmn : m ≤ n) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearMap := coordInclusionLinear m n
  norm_map' y := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have hsub :
        (∑ i : Fin n, ‖(coordInclusionLinear m n y) i‖ ^ 2) =
          ∑ i ∈ Finset.univ.map (Fin.castLEEmb hmn),
            ‖(coordInclusionLinear m n y) i‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot ↦ ?_
      have hge : ¬ (i : ℕ) < m := by
        intro hlt
        exact hnot (Finset.mem_map.mpr ⟨⟨i, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      change ‖if h : (i : ℕ) < m then y ⟨i, h⟩ else 0‖ ^ 2 = 0
      simp [hge]
    rw [hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ‖if h : ((Fin.castLEEmb hmn j : Fin n) : ℕ) < m then y ⟨_, h⟩ else 0‖ ^ 2 = ‖y j‖ ^ 2
    simp [j.isLt]

@[simp]
theorem coordInclusion_apply {m n : ℕ} (hmn : m ≤ n) (y : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    coordInclusion hmn y i = if h : (i : ℕ) < m then y ⟨i, h⟩ else 0 := by
  rfl

theorem coordInclusion_apply_castLE {m n : ℕ} (hmn : m ≤ n) (y : EuclideanSpace ℝ (Fin m))
    (j : Fin m) :
    coordInclusion hmn y (Fin.castLE hmn j) = y j := by
  simp [j.isLt]

/-- The $O(n)$-rotated isometric $m$-plane embedding $y \mapsto g(\iota_{m,n}(y))$ parametrizing
$m$-dimensional linear subspaces through the origin in $\mathbb{R}^n$. -/
def orthogonalSliceEmbed {m n : ℕ} (hmn : m ≤ n) (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.UnitaryGroup.toLinearIsometryEquiv g).toLinearIsometry.comp (coordInclusion hmn)

@[simp]
theorem orthogonalSliceEmbed_apply {m n : ℕ} (hmn : m ≤ n) (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    orthogonalSliceEmbed hmn g y =
      Matrix.UnitaryGroup.toLinearIsometryEquiv g (coordInclusion hmn y) := by
  rfl

/-- Extended-nonnegative average $m$-dimensional cross-sectional volume of a region
$\Omega \subseteq \mathbb{R}^n$ through the origin, defined by averaging the $m$-dimensional
Lebesgue slice measure $\mathrm{vol}_m((g \circ \iota_{m,n})^{-1}(\Omega))$ with respect to the
normalized Haar probability measure on $O(n)$. -/
def avgCrossSectionENNReal (m n : ℕ) (hmn : m ≤ n) (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  (TauCeti.orthogonalGroupMeasure n univ)⁻¹ *
    ∫⁻ g, (volume : Measure (EuclideanSpace ℝ (Fin m))) (orthogonalSliceEmbed hmn g ⁻¹' Ω)
      ∂TauCeti.orthogonalGroupMeasure n

theorem avgCrossSectionENNReal_def (m n : ℕ) (hmn : m ≤ n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    avgCrossSectionENNReal m n hmn Ω =
      (TauCeti.orthogonalGroupMeasure n univ)⁻¹ *
        ∫⁻ g, (volume : Measure (EuclideanSpace ℝ (Fin m))) (orthogonalSliceEmbed hmn g ⁻¹' Ω)
          ∂TauCeti.orthogonalGroupMeasure n := by
  rfl

/-- Real-valued average $m$-dimensional cross-sectional volume $T(m, n)(\Omega)$ of a region
$\Omega \subseteq \mathbb{R}^n$ through the origin. -/
def avgCrossSection (m n : ℕ) (hmn : m ≤ n) (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (avgCrossSectionENNReal m n hmn Ω).toReal

theorem avgCrossSection_def (m n : ℕ) (hmn : m ≤ n) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    avgCrossSection m n hmn Ω = (avgCrossSectionENNReal m n hmn Ω).toReal := by
  rfl

/-- Radial kernel integral representation $\frac{m V_m}{S_{n-1}} \int_\Omega \|x\|^{-(n-m)} \, dx$
of the average $m$-dimensional cross-sectional thickness (Eq. 3.13 of `arXiv:2211.09704v1`). -/
def radialKernelThickness (m n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ((m : ℝ) * EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)) *
    ∫ x in Ω, ‖x‖ ^ (-((n : ℝ) - (m : ℝ)))

theorem radialKernelThickness_def (m n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    radialKernelThickness m n Ω =
      ((m : ℝ) * EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)) *
        ∫ x in Ω, ‖x‖ ^ (-((n : ℝ) - (m : ℝ))) := by
  rfl

/-- Spherical boundary integral representation
$\frac{V_m}{S_{n-1}} \int_{S^{n-1}} f(u)^m \, d\sigma_{n-1}(u)$ of the average $m$-dimensional
cross-sectional thickness of a star-shaped region with radial profile $f$ (Eq. 3.3). -/
def starThickness (m n : ℕ) (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) : ℝ :=
  (EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)) *
    ∫ u, f u ^ m ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

theorem starThickness_def (m n : ℕ) (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    starThickness m n f =
      (EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)) *
        ∫ u, f u ^ m ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rfl

/-! ### Star-shaped radial regions (`Convex.starSetOfSphereFun`), moments, and centroids -/

/-- Radial projection $x \mapsto x / \|x\| \in S^{n-1}$ of a nonzero vector in $\mathbb{R}^n$. -/
def radialDir {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

@[simp]
theorem coe_radialDir {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    (radialDir x hx : EuclideanSpace ℝ (Fin n)) = ‖x‖⁻¹ • x := by
  rfl

@[simp]
theorem radialDir_smul {n : ℕ} {r : ℝ} (hr : 0 < r) (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    radialDir (r • (u : EuclideanSpace ℝ (Fin n)))
      (smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (by simp))) = u := by
  ext1
  have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  simp [radialDir, norm_smul, abs_of_pos hr, hu, inv_smul_smul₀ hr.ne']

/-- Away from the origin, membership in `Convex.starSetOfSphereFun f` reduces to
$\|x\| \le f(x / \|x\|)$. -/
theorem mem_starSetOfSphereFun_of_ne_zero {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) :
    x ∈ Convex.starSetOfSphereFun f ↔ ‖x‖ ≤ f (radialDir x hx) := by
  rw [Convex.mem_starSetOfSphereFun]
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine ⟨fun h ↦ h (radialDir x hx) (by simp [smul_smul, mul_inv_cancel₀ hnorm]),
    fun hle u hu ↦ ?_⟩
  have hux : radialDir x hx = u := by
    ext1
    apply smul_right_injective (EuclideanSpace ℝ (Fin n)) hnorm
    simpa [coe_radialDir, smul_inv_smul₀ hnorm] using hu
  rwa [← hux]

/-- Along any open ray $r u$ ($r > 0, u \in S^{n-1}$), membership in `Convex.starSetOfSphereFun f`
is equivalent to $r \le f(u)$. -/
theorem smul_mem_starSetOfSphereFun_iff {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} {r : ℝ} (hr : 0 < r)
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    r • (u : EuclideanSpace ℝ (Fin n)) ∈ Convex.starSetOfSphereFun f ↔ r ≤ f u := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hne : r • (u : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    smul_ne_zero hr.ne' (norm_ne_zero_iff.mp (by simp [hu]))
  rw [mem_starSetOfSphereFun_of_ne_zero hne, radialDir_smul hr u, norm_smul,
    Real.norm_of_nonneg hr.le, hu, mul_one]

/-- Every `Convex.starSetOfSphereFun f` with nonnegative radial profile $f \ge 0$ is star-shaped
(`StarConvex`) with respect to the origin. -/
theorem starConvex_starSetOfSphereFun {n : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : ∀ u, 0 ≤ f u) :
    StarConvex ℝ 0 (Convex.starSetOfSphereFun f) := by
  rw [starConvex_zero_iff]
  intro x hx a ha0 ha1 u hu
  rcases ha0.eq_or_lt with rfl | ha_pos
  · simpa using hf u
  · by_cases hx0 : x = 0
    · subst hx0
      simpa using hf u
    · have hnorm : ‖a • x‖ = a * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg ha_pos.le]
      have hx_u : x = ‖x‖ • u.1 := by
        apply smul_right_injective (EuclideanSpace ℝ (Fin n)) ha_pos.ne'
        simpa [hnorm, mul_smul] using hu
      calc ‖a • x‖ = a * ‖x‖ := hnorm
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ha1 (norm_nonneg x)
        _ = ‖x‖ := one_mul _
        _ ≤ f u := hx u hx_u

/-- A constant nonnegative radial profile on $S^{n-1}$ defines the closed ball
$\overline{B}(0, R)$. -/
theorem starSetOfSphereFun_const {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    Convex.starSetOfSphereFun (fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ R) =
      closedBall 0 R := by
  ext x
  by_cases hx : x = 0
  · subst hx
    simp [Convex.zero_mem_starSetOfSphereFun (fun _ ↦ hR), hR]
  · simp [mem_starSetOfSphereFun_of_ne_zero hx]

/-- First moment vector $M(\Omega) = \int_\Omega x \, dx \in \mathbb{R}^n$ of a region
$\Omega \subseteq \mathbb{R}^n$ (Eqs. 1.2--1.3). -/
def regionMoment {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
  ∫ x in Ω, x

theorem regionMoment_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    regionMoment Ω = ∫ x in Ω, x := by
  rfl

/-- The canonical `Convex.centroid` of $\Omega \subseteq \mathbb{R}^n$ equals
$\mathrm{vol}_n(\Omega)^{-1} M(\Omega)$ (Eqs. 1.2--1.3). -/
theorem centroid_eq_inv_volume_smul_regionMoment {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Convex.centroid Ω = (volume.real Ω)⁻¹ • regionMoment Ω := by
  rfl

/-- Scalar moment $M_e(\Omega) = \langle e, M(\Omega) \rangle$ of $\Omega$ along a direction vector
$e \in \mathbb{R}^n$. -/
def axialMoment {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ⟪e, regionMoment Ω⟫

@[simp]
theorem axialMoment_apply {n : ℕ} (e : EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    axialMoment e Ω = ⟪e, regionMoment Ω⟫ := by
  rfl

/-! ### Stationary shape equations, hyper-cylindrical regions, and eccentricity parameters -/

/-- Stationary boundary equation $\|x\|^{m-1} - \lambda \|x\|^{n-1} - \|x\|^{n-1} \langle \mu, x
\rangle = 0$ derived by Lagrange multipliers (Eq. 4.6) and by $(n+2)$-point boundary deformations
(Eq. 5.8). -/
def IsStationaryBoundaryPoint (m n : ℕ) (lam : ℝ) (mu : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖x‖ ^ (m - 1) - lam * ‖x‖ ^ (n - 1) - ‖x‖ ^ (n - 1) * ⟪mu, x⟫ = 0

@[simp]
theorem isStationaryBoundaryPoint_iff (m n : ℕ) (lam : ℝ) (mu : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsStationaryBoundaryPoint m n lam mu x ↔
      ‖x‖ ^ (m - 1) - lam * ‖x‖ ^ (n - 1) - ‖x‖ ^ (n - 1) * ⟪mu, x⟫ = 0 := by
  rfl

/-- Axisymmetric polar stationary shape equation $1 - \lambda r^k - \mu r^{k+1} \cos\theta = 0$
for codimension $k = n - m$ (Eq. 6.4). -/
def polarStationaryEq (k : ℕ) (lam mu r θ : ℝ) : Prop :=
  1 - lam * r ^ k - mu * r ^ (k + 1) * Real.cos θ = 0

@[simp]
theorem polarStationaryEq_iff (k : ℕ) (lam mu r θ : ℝ) :
    polarStationaryEq k lam mu r θ ↔
      1 - lam * r ^ k - mu * r ^ (k + 1) * Real.cos θ = 0 := by
  rfl

/-- Squared cross-sectional radius $R^2(z) = (\lambda + \mu z)^{-2/k} - z^2$ in hyper-cylindrical
coordinates for codimension $k = n - m$ (Eq. 6.8). -/
def cylRadiusSq (k : ℕ) (lam mu z : ℝ) : ℝ :=
  (1 / (lam + mu * z)) ^ ((2 : ℝ) / (k : ℝ)) - z ^ 2

@[simp]
theorem cylRadiusSq_apply (k : ℕ) (lam mu z : ℝ) :
    cylRadiusSq k lam mu z = (1 / (lam + mu * z)) ^ ((2 : ℝ) / (k : ℝ)) - z ^ 2 := by
  rfl

/-- Axial coordinate $z = x_{d+1}$ in hyper-cylindrical coordinates on $\mathbb{R}^{d+1}$
(Eq. 6.5). -/
def axialCoord {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  x (Fin.last d)

@[simp]
theorem axialCoord_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) :
    axialCoord x = x (Fin.last d) := by
  rfl

/-- Squared transverse radius $R^2 = \sum_{j=1}^d x_j^2$ in hyper-cylindrical coordinates on
$\mathbb{R}^{d+1}$ (Eqs. 6.5--6.6). -/
def transverseRadiusSq {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ∑ j : Fin d, (x (Fin.castSucc j)) ^ 2

@[simp]
theorem transverseRadiusSq_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) :
    transverseRadiusSq x = ∑ j : Fin d, (x (Fin.castSucc j)) ^ 2 := by
  rfl

/-- Pythagorean identity $R^2 + z^2 = \|x\|^2$ in hyper-cylindrical coordinates (Eq. 6.6). -/
theorem transverseRadiusSq_add_axialCoord_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) :
    transverseRadiusSq x + axialCoord x ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [transverseRadiusSq, axialCoord]

/-- Axisymmetric region
$\{x \in \mathbb{R}^{d+1} : z_- \le x_{d+1} \le z_+,\ R^2 \le \rho(x_{d+1})\}$ bounded by squared
cross-sectional radius profile $\rho : \mathbb{R} \to \mathbb{R}$ over axial interval $[z_-, z_+]$
(Eqs. 6.8, 7.36--7.37). -/
def cylindricalRegion (d : ℕ) (zMin zMax : ℝ) (radSq : ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {x | zMin ≤ axialCoord x ∧ axialCoord x ≤ zMax ∧ transverseRadiusSq x ≤ radSq (axialCoord x)}

@[simp]
theorem mem_cylindricalRegion_iff {d : ℕ} {zMin zMax : ℝ} {radSq : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ cylindricalRegion d zMin zMax radSq ↔
      zMin ≤ axialCoord x ∧ axialCoord x ≤ zMax ∧ transverseRadiusSq x ≤ radSq (axialCoord x) := by
  rfl

/-- Critical multiplier $\mu_{\mathrm{crit}}(k, \lambda) =
-k \frac{\lambda^{(k+1)/k}}{(k+1)^{(k+1)/k}}$ at which $R^2(z)$ acquires a positive double root
(Eq. 7.3). -/
def criticalMu (k : ℕ) (lam : ℝ) : ℝ :=
  -(k : ℝ) * (lam ^ (((k : ℝ) + 1) / (k : ℝ)) / ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ)))

theorem criticalMu_def (k : ℕ) (lam : ℝ) :
    criticalMu k lam =
      -(k : ℝ) *
        (lam ^ (((k : ℝ) + 1) / (k : ℝ)) / ((k : ℝ) + 1) ^ (((k : ℝ) + 1) / (k : ℝ))) := by
  rfl

/-- Eccentricity-parametrized multiplier $\mu(k, \lambda, e) = \mu_{\mathrm{crit}}(k, \lambda) e$
governing the sphere ($e = 0$), egg ($0 < e < 1$), critical ($e = 1$), and open ($e > 1$) regimes
(Eq. 7.4). -/
def eccentricityMu (k : ℕ) (lam e : ℝ) : ℝ :=
  criticalMu k lam * e

@[simp]
theorem eccentricityMu_apply (k : ℕ) (lam e : ℝ) :
    eccentricityMu k lam e = criticalMu k lam * e := by
  rfl

end Papers.arxiv_2211_09704

end

end
