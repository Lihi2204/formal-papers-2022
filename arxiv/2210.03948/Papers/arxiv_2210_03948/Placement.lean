module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavan Reddy M., SaiDhiraj Amuru, Kiran
   Kuchi, "Optimizing the Placement and Beamforming of RIS in Cellular Networks: A System-Level
   Modeling Perspective", arXiv:2210.03948 (v1), https://arxiv.org/abs/2210.03948. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Sector Organization and Optimal RIS Placement Geometry

This module formalizes Section III-A (`\label{sec:Proposed}`) and Lemma 1 (`\label{lemma:LemmaP}`)
of `arXiv:2210.03948v1`, together with the geometric constructions of Figures 2 (`RISorg1.png`)
and 3 (`Theorem.png`):

1. **Three-Sector Boresight Orientations and Hexagonal Cell Distances**:
   - The proposed three-sector boresight directions $[30^\circ, 150^\circ, 270^\circ]$
     (`proposedSectorBoresight`) versus the conventional $[0^\circ, 120^\circ, 240^\circ]$
     orientations (`conventionalSectorBoresight`), with uniform $120^\circ = \frac{2\pi}{3}$
     inter-sector spacing and a $+30^\circ = \frac{\pi}{6}$ rotation.
   - The base-station-to-RIS cell-edge distance in a hexagonal layout of inter-site distance
     $\mathrm{ISD}$: $\frac{\mathrm{ISD}}{2}$ for the proposed edge-midpoint placement
     (`proposedBsRisDist`) versus $\frac{\mathrm{ISD}}{\sqrt{3}}$ for the conventional vertex
     placement (`conventionalBsRisDist`), proving $\frac{\mathrm{ISD}}{2} <
     \frac{\mathrm{ISD}}{\sqrt{3}}$ for all $\mathrm{ISD} > 0$
     (`proposedBsRisDist_lt_conventionalBsRisDist`).

2. **RIS Reflection Amplitude as a Function of Incidence Angle**:
   - The cosine reflection amplitude model $\cos(\theta)$ (`risReflectionAmplitude`) for angle of
     incidence $\theta \in [-\frac{\pi}{2}, \frac{\pi}{2}]$: vanishing
     ($\cos(\pm\frac{\pi}{2}) = 0$) when the RIS is placed along the radial sector boundaries $OA$
     or $OB$ with grazing $90^\circ$ incidence from the base station, and uniquely maximized
     ($\cos(0) = 1$) when the RIS boresight faces the base station boresight ($\theta = 0$).

3. **Minimax Optimal RIS Placement on a $120^\circ$ Circular Sector (`\label{lemma:LemmaP}`)**:
   - Euclidean plane geometry (`EuclideanSpace ℝ (Fin 2)`) of a circular cell site of radius $r$
     centered at the base station $O = 0$ (`bsOrigin`) and divided into three $120^\circ$ sectors
     by rays $OA$ ($\alpha = \frac{\pi}{3}$), $OB$ ($\alpha = -\frac{\pi}{3}$), and $OC$
     ($\alpha = \pi$), with opposite arc midpoint $D$ ($\alpha = 0$, `sectorMidpointD`).
   - Proof that every point on the boundary arc $AB$ (`sectorArcAB`) has distance $r$ from the
     base station $O$ (`dist_circlePoint_bsOrigin`), and that $AD = BD = r$
     (`dist_sectorMidpointD_sectorVertexA`, `dist_sectorMidpointD_sectorVertexB`).
   - Proof that when the RIS is placed at the opposite midpoint $D$, every user location $X$ in the
     $120^\circ$ circular sector $OAB$ (`circularSector`) is at distance at most $r$ from $D$
     (`dist_sectorMidpointD_le_of_mem_circularSector`), so the worst-case RIS-to-user distance
     across the sector equals $r$ (`worstCaseSectorDist_sectorMidpointD`).
   - Proof that at any point $E$ on the arc $AB$ with angle $\alpha \in (0, \frac{\pi}{3}]$
     ($> 0^\circ$ from $D$), the distance to vertex $B$ strictly exceeds $r$ ($EB > r$,
     `radius_lt_dist_sectorVertexB_of_pos_angle`), and at any point $F$ on the arc $AB$ with angle
     $\alpha \in [-\frac{\pi}{3}, 0)$ ($< 0^\circ$ from $D$), the distance to vertex $A$ strictly
     exceeds $r$ ($FA > r$, `radius_lt_dist_sectorVertexA_of_neg_angle`).
   - Complete proof of Lemma 1 (`\label{lemma:LemmaP}`): $D$ ($\alpha = 0$) is the unique point on
     the boundary arc $AB$ whose distance to every user in the sector $OAB$ is at most $r$, and the
     unique global minimizer on the arc $AB$ of the worst-case RIS-to-user distance across the
     sector (`forall_mem_circularSector_dist_le_radius_iff`,
     `unique_optimal_ris_placement_on_sectorArcAB`).

## Main declarations

- `Papers.arxiv_2210_03948.proposedSectorBoresight`
- `Papers.arxiv_2210_03948.conventionalSectorBoresight`
- `Papers.arxiv_2210_03948.proposedBsRisDist`
- `Papers.arxiv_2210_03948.conventionalBsRisDist`
- `Papers.arxiv_2210_03948.proposedBsRisDist_lt_conventionalBsRisDist`
- `Papers.arxiv_2210_03948.risReflectionAmplitude`
- `Papers.arxiv_2210_03948.risReflectionAmplitude_eq_one_iff_of_mem_Icc`
- `Papers.arxiv_2210_03948.bsOrigin`
- `Papers.arxiv_2210_03948.circlePoint`
- `Papers.arxiv_2210_03948.sectorVertexA`
- `Papers.arxiv_2210_03948.sectorVertexB`
- `Papers.arxiv_2210_03948.sectorVertexC`
- `Papers.arxiv_2210_03948.sectorMidpointD`
- `Papers.arxiv_2210_03948.circularSector`
- `Papers.arxiv_2210_03948.sectorArcAB`
- `Papers.arxiv_2210_03948.dist_sectorMidpointD_le_of_mem_circularSector`
- `Papers.arxiv_2210_03948.radius_lt_dist_sectorVertexB_of_pos_angle`
- `Papers.arxiv_2210_03948.radius_lt_dist_sectorVertexA_of_neg_angle`
- `Papers.arxiv_2210_03948.forall_mem_circularSector_dist_le_radius_iff`
- `Papers.arxiv_2210_03948.worstCaseSectorDist`
- `Papers.arxiv_2210_03948.worstCaseSectorDist_sectorMidpointD`
- `Papers.arxiv_2210_03948.unique_optimal_ris_placement_on_sectorArcAB`

## Source correspondence

- `main_let.tex`:
  - Section III-A (`\label{sec:Proposed}`, lines 287–289) and Figure 2 (`\label{fig:RISorg}`):
    `proposedSectorBoresight`, `conventionalSectorBoresight`, `proposedBsRisDist`,
    `conventionalBsRisDist`, `proposedBsRisDist_lt_conventionalBsRisDist`.
  - Lemma 1 (`\label{lemma:LemmaP}`, lines 290–309) and Figure 3 (`\label{fig:Theorem}`):
    `risReflectionAmplitude`, `circlePoint`, `sectorVertexA`, `sectorVertexB`, `sectorVertexC`,
    `sectorMidpointD`, `circularSector`, `sectorArcAB`,
    `dist_sectorMidpointD_le_of_mem_circularSector`,
    `radius_lt_dist_sectorVertexB_of_pos_angle`,
    `radius_lt_dist_sectorVertexA_of_neg_angle`,
    `forall_mem_circularSector_dist_le_radius_iff`,
    `unique_optimal_ris_placement_on_sectorArcAB`.
-/

@[expose] public section

namespace Papers.arxiv_2210_03948

open scoped Real InnerProductSpace

/-! ### Section III-A: Sector Boresight Orientations and Hexagonal Cell Distances -/

/-- The proposed three-sector base station boresight directions $[30^\circ, 150^\circ, 270^\circ]$
expressed in radians as $[\frac{\pi}{6}, \frac{5\pi}{6}, \frac{3\pi}{2}]$ (Section III-A,
Fig. 2). -/
noncomputable def proposedSectorBoresight : Fin 3 → ℝ :=
  ![Real.pi / 6, 5 * Real.pi / 6, 3 * Real.pi / 2]

lemma proposedSectorBoresight_def :
    proposedSectorBoresight = ![Real.pi / 6, 5 * Real.pi / 6, 3 * Real.pi / 2] := rfl

@[simp]
lemma proposedSectorBoresight_zero : proposedSectorBoresight 0 = Real.pi / 6 := rfl

@[simp]
lemma proposedSectorBoresight_one : proposedSectorBoresight 1 = 5 * Real.pi / 6 := rfl

@[simp]
lemma proposedSectorBoresight_two : proposedSectorBoresight 2 = 3 * Real.pi / 2 := rfl

/-- The conventional three-sector base station boresight directions
$[0^\circ, 120^\circ, 240^\circ]$ expressed in radians as $[0, \frac{2\pi}{3}, \frac{4\pi}{3}]$
(Section III-A). -/
noncomputable def conventionalSectorBoresight : Fin 3 → ℝ :=
  ![0, 2 * Real.pi / 3, 4 * Real.pi / 3]

lemma conventionalSectorBoresight_def :
    conventionalSectorBoresight = ![0, 2 * Real.pi / 3, 4 * Real.pi / 3] := rfl

@[simp]
lemma conventionalSectorBoresight_zero : conventionalSectorBoresight 0 = 0 := rfl

@[simp]
lemma conventionalSectorBoresight_one : conventionalSectorBoresight 1 = 2 * Real.pi / 3 := rfl

@[simp]
lemma conventionalSectorBoresight_two : conventionalSectorBoresight 2 = 4 * Real.pi / 3 := rfl

/-- Each proposed sector boresight is rotated by $+30^\circ = \frac{\pi}{6}$ relative to the
conventional sector boresight. -/
theorem proposedSectorBoresight_eq_conventional_add_pi_div_six (i : Fin 3) :
    proposedSectorBoresight i = conventionalSectorBoresight i + Real.pi / 6 := by
  fin_cases i <;> simp <;> ring

/-- Consecutive sector boresights in the proposed three-sector organization are separated by
$120^\circ = \frac{2\pi}{3}$. -/
theorem proposedSectorBoresight_spacing :
    proposedSectorBoresight 1 - proposedSectorBoresight 0 = 2 * Real.pi / 3 ∧
      proposedSectorBoresight 2 - proposedSectorBoresight 1 = 2 * Real.pi / 3 := by
  simp
  constructor <;> ring

/-- Base-station-to-RIS distance $\frac{\mathrm{ISD}}{2}$ under the proposed hexagonal sector
organization with inter-site distance $\mathrm{ISD}$ (Section III-A, Fig. 2). -/
noncomputable def proposedBsRisDist (isd : ℝ) : ℝ :=
  isd / 2

lemma proposedBsRisDist_def (isd : ℝ) : proposedBsRisDist isd = isd / 2 := rfl

/-- Base-station-to-RIS distance $\frac{\mathrm{ISD}}{\sqrt{3}}$ under the conventional hexagonal
sector organization with inter-site distance $\mathrm{ISD}$ (Section III-A). -/
noncomputable def conventionalBsRisDist (isd : ℝ) : ℝ :=
  isd / Real.sqrt 3

lemma conventionalBsRisDist_def (isd : ℝ) :
    conventionalBsRisDist isd = isd / Real.sqrt 3 := rfl

/-- For any positive inter-site distance $\mathrm{ISD} > 0$, the proposed RIS organization
strictly reduces the BS-to-RIS distance from $\frac{\mathrm{ISD}}{\sqrt{3}}$ to
$\frac{\mathrm{ISD}}{2}$ (Section III-A). -/
theorem proposedBsRisDist_lt_conventionalBsRisDist {isd : ℝ} (hisd : 0 < isd) :
    proposedBsRisDist isd < conventionalBsRisDist isd := by
  rw [proposedBsRisDist, conventionalBsRisDist]
  have h_sqrt3_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have h_sqrt3_lt_two : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact div_lt_div_of_pos_left hisd h_sqrt3_pos h_sqrt3_lt_two

/-- The ratio of the proposed BS-to-RIS distance to the conventional BS-to-RIS distance is
$\frac{\sqrt{3}}{2}$ for any nonzero inter-site distance $\mathrm{ISD}$. -/
theorem proposedBsRisDist_div_conventionalBsRisDist {isd : ℝ} (hisd : isd ≠ 0) :
    proposedBsRisDist isd / conventionalBsRisDist isd = Real.sqrt 3 / 2 := by
  rw [proposedBsRisDist, conventionalBsRisDist]
  have h_sqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hisd, h_sqrt3_ne]

/-! ### RIS Reflection Amplitude as a Function of Angle of Incidence -/

/-- The RIS reflection amplitude $\cos(\theta)$ as a function of the angle of incidence $\theta$
on the RIS surface (Section III-A, proof of Lemma 1). -/
noncomputable def risReflectionAmplitude (θ : ℝ) : ℝ :=
  Real.cos θ

lemma risReflectionAmplitude_def (θ : ℝ) : risReflectionAmplitude θ = Real.cos θ := rfl

@[simp]
lemma risReflectionAmplitude_zero : risReflectionAmplitude 0 = 1 := by
  simp [risReflectionAmplitude]

/-- When the RIS is placed along the radial sector boundary rays $OA$ or $OB$ facing the sector
interior, the signal from the base station arrives at a $90^\circ = \pm\frac{\pi}{2}$ angle of
incidence, yielding zero reflection amplitude. -/
@[simp]
theorem risReflectionAmplitude_pi_div_two :
    risReflectionAmplitude (Real.pi / 2) = 0 := by
  simp [risReflectionAmplitude]

@[simp]
theorem risReflectionAmplitude_neg_pi_div_two :
    risReflectionAmplitude (-(Real.pi / 2)) = 0 := by
  simp [risReflectionAmplitude]

theorem risReflectionAmplitude_nonneg_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    0 ≤ risReflectionAmplitude θ :=
  Real.cos_nonneg_of_mem_Icc hθ

theorem risReflectionAmplitude_le_one (θ : ℝ) :
    risReflectionAmplitude θ ≤ 1 :=
  Real.cos_le_one θ

/-- Across all angles of incidence $\theta \in [-\frac{\pi}{2}, \frac{\pi}{2}]$, the RIS reflection
amplitude $\cos(\theta)$ achieves its maximum value $1$ if and only if $\theta = 0$ (i.e., when the
boresight of the RIS directly faces the boresight of the base station). -/
theorem risReflectionAmplitude_eq_one_iff_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    risReflectionAmplitude θ = 1 ↔ θ = 0 := by
  rw [risReflectionAmplitude]
  constructor
  · intro hcos
    rcases lt_trichotomy θ 0 with hlt | rfl | hgt
    · have h_cos_lt : Real.cos (-θ) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨by linarith, by linarith [hθ.1, Real.pi_pos]⟩ (neg_pos.mpr hlt)
      rw [Real.cos_neg, Real.cos_zero, hcos] at h_cos_lt
      exact False.elim (lt_irrefl 1 h_cos_lt)
    · rfl
    · have h_cos_lt : Real.cos θ < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨hgt.le, by linarith [hθ.2, Real.pi_pos]⟩ hgt
      rw [Real.cos_zero, hcos] at h_cos_lt
      exact False.elim (lt_irrefl 1 h_cos_lt)
  · rintro rfl
    exact Real.cos_zero

/-! ### Euclidean Circular-Sector Geometry and Proof of Lemma 1 (`\label{lemma:LemmaP}`) -/

/-- The base station position $O = (0, 0) \in \mathbb{R}^2$ at the center of the circular cell
site in Fig. 3 (`Theorem.png`). -/
noncomputable def bsOrigin : EuclideanSpace ℝ (Fin 2) :=
  0

lemma bsOrigin_def : bsOrigin = (0 : EuclideanSpace ℝ (Fin 2)) := rfl

/-- The point $(\rho \cos\alpha, \rho \sin\alpha) \in \mathbb{R}^2$ at radial distance $\rho$ from
the base station $O$ and angle $\alpha$ measured from the sector boresight axis $OD$ in Fig. 3. -/
noncomputable def circlePoint (ρ α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ρ * Real.cos α, ρ * Real.sin α]

lemma circlePoint_def (ρ α : ℝ) :
    circlePoint ρ α = WithLp.toLp 2 ![ρ * Real.cos α, ρ * Real.sin α] := rfl

@[simp]
lemma circlePoint_zero_apply (ρ α : ℝ) :
    circlePoint ρ α 0 = ρ * Real.cos α := rfl

@[simp]
lemma circlePoint_one_apply (ρ α : ℝ) :
    circlePoint ρ α 1 = ρ * Real.sin α := rfl

@[simp]
lemma circlePoint_zero_radius (α : ℝ) :
    circlePoint 0 α = bsOrigin := by
  ext i
  fin_cases i <;> simp [circlePoint, bsOrigin]

/-- The sector boundary vertex $A = (r \cos\frac{\pi}{3}, r \sin\frac{\pi}{3})$ at $+60^\circ$ from
the boresight axis $OD$ in Fig. 3 (`Theorem.png`). -/
noncomputable def sectorVertexA (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  circlePoint r (Real.pi / 3)

lemma sectorVertexA_def (r : ℝ) : sectorVertexA r = circlePoint r (Real.pi / 3) := rfl

/-- The sector boundary vertex $B = (r \cos(-\frac{\pi}{3}), r \sin(-\frac{\pi}{3}))$ at
$-60^\circ$ from the boresight axis $OD$ in Fig. 3 (`Theorem.png`). -/
noncomputable def sectorVertexB (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  circlePoint r (-(Real.pi / 3))

lemma sectorVertexB_def (r : ℝ) : sectorVertexB r = circlePoint r (-(Real.pi / 3)) := rfl

/-- The third sector division vertex $C = (r \cos\pi, r \sin\pi)$ at $180^\circ$ from the
boresight axis $OD$ in Fig. 3 (`Theorem.png`), dividing the cell into three $120^\circ$ sectors
$OAB$, $OBC$, and $OCA$. -/
noncomputable def sectorVertexC (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  circlePoint r Real.pi

lemma sectorVertexC_def (r : ℝ) : sectorVertexC r = circlePoint r Real.pi := rfl

/-- The opposite arc midpoint $D = (r, 0)$ at $0^\circ$ on the boundary arc $AB$ directly facing
the base station boresight in Fig. 3 (`Theorem.png`). -/
noncomputable def sectorMidpointD (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  circlePoint r 0

lemma sectorMidpointD_def (r : ℝ) : sectorMidpointD r = circlePoint r 0 := rfl

/-- Polar law of cosines in $\mathbb{R}^2$: for any two polar points
$P_1 = (\rho_1 \cos\alpha_1, \rho_1 \sin\alpha_1)$ and
$P_2 = (\rho_2 \cos\alpha_2, \rho_2 \sin\alpha_2)$,
$\mathrm{dist}(P_1, P_2)^2 = \rho_1^2 + \rho_2^2 - 2 \rho_1 \rho_2 \cos(\alpha_1 - \alpha_2)$. -/
theorem dist_sq_circlePoint_circlePoint (ρ₁ α₁ ρ₂ α₂ : ℝ) :
    dist (circlePoint ρ₁ α₁) (circlePoint ρ₂ α₂) ^ 2 =
      ρ₁ ^ 2 + ρ₂ ^ 2 - 2 * ρ₁ * ρ₂ * Real.cos (α₁ - α₂) := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  rw [Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  dsimp [circlePoint]
  have h₁ : Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq α₁
  have h₂ : Real.cos α₂ ^ 2 + Real.sin α₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq α₂
  rw [Real.cos_sub]
  calc
    (ρ₁ * Real.cos α₁ - ρ₂ * Real.cos α₂) ^ 2 + (ρ₁ * Real.sin α₁ - ρ₂ * Real.sin α₂) ^ 2
      = ρ₁ ^ 2 * (Real.cos α₁ ^ 2 + Real.sin α₁ ^ 2) +
          ρ₂ ^ 2 * (Real.cos α₂ ^ 2 + Real.sin α₂ ^ 2) -
          2 * ρ₁ * ρ₂ * (Real.cos α₁ * Real.cos α₂ + Real.sin α₁ * Real.sin α₂) := by ring
    _ = ρ₁ ^ 2 * 1 + ρ₂ ^ 2 * 1 -
          2 * ρ₁ * ρ₂ * (Real.cos α₁ * Real.cos α₂ + Real.sin α₁ * Real.sin α₂) := by
        rw [h₁, h₂]
    _ = ρ₁ ^ 2 + ρ₂ ^ 2 -
          2 * ρ₁ * ρ₂ * (Real.cos α₁ * Real.cos α₂ + Real.sin α₁ * Real.sin α₂) := by ring

/-- Every point on the circle of radius $r \ge 0$ is at Euclidean distance $r$ from the base
station $O$ (proof of Lemma 1, line 304: all points $D, E, F$ on arc $AB$ have the same distance
to the base station $O$). -/
@[simp]
theorem dist_circlePoint_bsOrigin {r : ℝ} (hr : 0 ≤ r) (α : ℝ) :
    dist (circlePoint r α) bsOrigin = r := by
  rw [← circlePoint_zero_radius 0]
  have h_sq : dist (circlePoint r α) (circlePoint 0 0) ^ 2 = r ^ 2 := by
    rw [dist_sq_circlePoint_circlePoint]
    ring
  have h_sqrt := congrArg Real.sqrt h_sq
  rw [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hr] at h_sqrt
  exact h_sqrt

/-- Squared chord length between two points at angles $\alpha_1, \alpha_2$ on the circle of radius
$r$: $\mathrm{dist}(P(\alpha_1), P(\alpha_2))^2 = 2 r^2 (1 - \cos(\alpha_1 - \alpha_2))$. -/
theorem dist_sq_same_radius_circlePoint (r α₁ α₂ : ℝ) :
    dist (circlePoint r α₁) (circlePoint r α₂) ^ 2 =
      2 * r ^ 2 * (1 - Real.cos (α₁ - α₂)) := by
  rw [dist_sq_circlePoint_circlePoint]
  ring

/-- Since $OA = OD = r$ and $\angle AOD = 60^\circ = \frac{\pi}{3}$, the distance $AD$ from the
midpoint $D$ to sector vertex $A$ equals $r$ (proof of Lemma 1, line 305). -/
@[simp]
theorem dist_sectorMidpointD_sectorVertexA {r : ℝ} (hr : 0 ≤ r) :
    dist (sectorMidpointD r) (sectorVertexA r) = r := by
  have h_sq : dist (sectorMidpointD r) (sectorVertexA r) ^ 2 = r ^ 2 := by
    rw [sectorMidpointD, sectorVertexA, dist_sq_same_radius_circlePoint, zero_sub, Real.cos_neg,
      Real.cos_pi_div_three]
    ring
  have h_sqrt := congrArg Real.sqrt h_sq
  rw [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hr] at h_sqrt
  exact h_sqrt

/-- Symmetrically, since $OB = OD = r$ and $\angle BOD = 60^\circ = \frac{\pi}{3}$, the distance
$BD$ from the midpoint $D$ to sector vertex $B$ equals $r$. -/
@[simp]
theorem dist_sectorMidpointD_sectorVertexB {r : ℝ} (hr : 0 ≤ r) :
    dist (sectorMidpointD r) (sectorVertexB r) = r := by
  have h_sq : dist (sectorMidpointD r) (sectorVertexB r) ^ 2 = r ^ 2 := by
    rw [sectorMidpointD, sectorVertexB, dist_sq_same_radius_circlePoint, sub_neg_eq_add, zero_add,
      Real.cos_pi_div_three]
    ring
  have h_sqrt := congrArg Real.sqrt h_sq
  rw [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hr] at h_sqrt
  exact h_sqrt

/-- The $120^\circ$ circular sector $OAB$ of radius $r$ centered at the base station $O$ with
boresight axis $OD$ (`\label{fig:Theorem}`):
$\mathrm{Sector}(r) = \{(\rho \cos\phi, \rho \sin\phi) \mid 0 \le \rho \le r,\;
\phi \in [-\frac{\pi}{3}, \frac{\pi}{3}]\}$. -/
def circularSector (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {X | ∃ ρ ∈ Set.Icc 0 r, ∃ φ ∈ Set.Icc (-(Real.pi / 3)) (Real.pi / 3), X = circlePoint ρ φ}

lemma circularSector_def (r : ℝ) :
    circularSector r =
      {X | ∃ ρ ∈ Set.Icc 0 r, ∃ φ ∈ Set.Icc (-(Real.pi / 3)) (Real.pi / 3),
        X = circlePoint ρ φ} := rfl

/-- The outer boundary arc $AB$ of the $120^\circ$ circular sector $OAB$ of radius $r$
(`\label{fig:Theorem}`):
$\mathrm{Arc}_{AB}(r) = \{(r \cos\alpha, r \sin\alpha) \mid
\alpha \in [-\frac{\pi}{3}, \frac{\pi}{3}]\}$. -/
def sectorArcAB (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {P | ∃ α ∈ Set.Icc (-(Real.pi / 3)) (Real.pi / 3), P = circlePoint r α}

lemma sectorArcAB_def (r : ℝ) :
    sectorArcAB r =
      {P | ∃ α ∈ Set.Icc (-(Real.pi / 3)) (Real.pi / 3), P = circlePoint r α} := rfl

theorem sectorArcAB_subset_circularSector {r : ℝ} (hr : 0 ≤ r) :
    sectorArcAB r ⊆ circularSector r := by
  rintro P ⟨α, hα, rfl⟩
  exact ⟨r, ⟨hr, le_rfl⟩, α, hα, rfl⟩

theorem bsOrigin_mem_circularSector {r : ℝ} (hr : 0 ≤ r) :
    bsOrigin ∈ circularSector r :=
  ⟨0, ⟨le_rfl, hr⟩, 0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    (circlePoint_zero_radius 0).symm⟩

theorem sectorMidpointD_mem_sectorArcAB (r : ℝ) :
    sectorMidpointD r ∈ sectorArcAB r :=
  ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, rfl⟩

theorem sectorVertexA_mem_sectorArcAB (r : ℝ) :
    sectorVertexA r ∈ sectorArcAB r :=
  ⟨Real.pi / 3, ⟨by linarith [Real.pi_pos], le_rfl⟩, rfl⟩

theorem sectorVertexB_mem_sectorArcAB (r : ℝ) :
    sectorVertexB r ∈ sectorArcAB r :=
  ⟨-(Real.pi / 3), ⟨le_rfl, by linarith [Real.pi_pos]⟩, rfl⟩

theorem sectorVertexA_mem_circularSector {r : ℝ} (hr : 0 ≤ r) :
    sectorVertexA r ∈ circularSector r :=
  sectorArcAB_subset_circularSector hr (sectorVertexA_mem_sectorArcAB r)

theorem sectorVertexB_mem_circularSector {r : ℝ} (hr : 0 ≤ r) :
    sectorVertexB r ∈ circularSector r :=
  sectorArcAB_subset_circularSector hr (sectorVertexB_mem_sectorArcAB r)

theorem sectorMidpointD_mem_circularSector {r : ℝ} (hr : 0 ≤ r) :
    sectorMidpointD r ∈ circularSector r :=
  sectorArcAB_subset_circularSector hr (sectorMidpointD_mem_sectorArcAB r)

private lemma half_le_cos_of_mem_Icc_pi_div_three {φ : ℝ}
    (hφ : φ ∈ Set.Icc (-(Real.pi / 3)) (Real.pi / 3)) :
    (1 / 2 : ℝ) ≤ Real.cos φ := by
  rw [← Real.cos_pi_div_three]
  rcases le_total 0 φ with hφ_nonneg | hφ_nonpos
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hφ_nonneg (by linarith [Real.pi_pos]) hφ.2
  · rw [← Real.cos_neg φ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr hφ_nonpos)
      (by linarith [Real.pi_pos]) (neg_le.mp hφ.1)

/-- When the RIS is placed at the opposite midpoint $D$ ($\alpha = 0$), the distance from $D$ to
any user location $X$ in the entire $120^\circ$ circular sector $OAB$ does not exceed the sector
radius $r$ (proof of Lemma 1, line 305). -/
theorem dist_sectorMidpointD_le_of_mem_circularSector {r : ℝ}
    {X : EuclideanSpace ℝ (Fin 2)} (hX : X ∈ circularSector r) :
    dist X (sectorMidpointD r) ≤ r := by
  rcases hX with ⟨ρ, ⟨hρ_nonneg, hρ_le⟩, φ, hφ, rfl⟩
  have hr : 0 ≤ r := hρ_nonneg.trans hρ_le
  have hcos : (1 / 2 : ℝ) ≤ Real.cos φ := half_le_cos_of_mem_Icc_pi_div_three hφ
  have h_sq : dist (circlePoint ρ φ) (sectorMidpointD r) ^ 2 ≤ r ^ 2 := by
    rw [sectorMidpointD, dist_sq_circlePoint_circlePoint, sub_zero]
    have h_prod_nonneg : 0 ≤ 2 * ρ * r := by positivity
    have h_sub_nonneg : 0 ≤ ρ * (r - ρ) := mul_nonneg hρ_nonneg (sub_nonneg.mpr hρ_le)
    calc
      ρ ^ 2 + r ^ 2 - 2 * ρ * r * Real.cos φ
        ≤ ρ ^ 2 + r ^ 2 - 2 * ρ * r * (1 / 2) := by
          linarith [mul_le_mul_of_nonneg_left hcos h_prod_nonneg]
      _ = r ^ 2 - ρ * (r - ρ) := by ring
      _ ≤ r ^ 2 := by linarith
  have h_sqrt := Real.sqrt_le_sqrt h_sq
  rw [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hr] at h_sqrt
  exact h_sqrt

/-- When the RIS is placed at any point $E = (r \cos\alpha, r \sin\alpha)$ on the arc $AB$ with
$\alpha \in (0, \frac{\pi}{3}]$ ($> 0^\circ$ from $D$ toward $A$), its distance to the opposite
sector corner $B$ strictly exceeds the sector radius $r$, i.e. $EB > r$ (proof of Lemma 1,
lines 306–308). -/
theorem radius_lt_dist_sectorVertexB_of_pos_angle {r α : ℝ} (hr : 0 < r)
    (hα_pos : 0 < α) (hα_le : α ≤ Real.pi / 3) :
    r < dist (circlePoint r α) (sectorVertexB r) := by
  have h_cos_lt : Real.cos (α + Real.pi / 3) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    refine Real.strictAntiOn_cos ?_ ?_ (by linarith)
    · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h_sq : r ^ 2 < dist (circlePoint r α) (sectorVertexB r) ^ 2 := by
    rw [sectorVertexB, dist_sq_same_radius_circlePoint, sub_neg_eq_add]
    have hr2_pos : 0 < 2 * r ^ 2 := by positivity
    calc
      r ^ 2 = 2 * r ^ 2 * (1 - 1 / 2) := by ring
      _ < 2 * r ^ 2 * (1 - Real.cos (α + Real.pi / 3)) :=
        mul_lt_mul_of_pos_left (by linarith) hr2_pos
  have h_sqrt := Real.sqrt_lt_sqrt (sq_nonneg r) h_sq
  rw [Real.sqrt_sq hr.le, Real.sqrt_sq dist_nonneg] at h_sqrt
  exact h_sqrt

/-- When the RIS is placed at any point $F = (r \cos\alpha, r \sin\alpha)$ on the arc $AB$ with
$\alpha \in [-\frac{\pi}{3}, 0)$ ($< 0^\circ$ from $D$ toward $B$), its distance to the opposite
sector corner $A$ strictly exceeds the sector radius $r$, i.e. $FA > r$ (proof of Lemma 1,
lines 306–308). -/
theorem radius_lt_dist_sectorVertexA_of_neg_angle {r α : ℝ} (hr : 0 < r)
    (hα_ge : -(Real.pi / 3) ≤ α) (hα_neg : α < 0) :
    r < dist (circlePoint r α) (sectorVertexA r) := by
  have h_cos_lt : Real.cos (Real.pi / 3 - α) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    refine Real.strictAntiOn_cos ?_ ?_ (by linarith)
    · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h_sq : r ^ 2 < dist (circlePoint r α) (sectorVertexA r) ^ 2 := by
    rw [sectorVertexA, dist_sq_same_radius_circlePoint, ← Real.cos_neg (α - Real.pi / 3), neg_sub]
    have hr2_pos : 0 < 2 * r ^ 2 := by positivity
    calc
      r ^ 2 = 2 * r ^ 2 * (1 - 1 / 2) := by ring
      _ < 2 * r ^ 2 * (1 - Real.cos (Real.pi / 3 - α)) :=
        mul_lt_mul_of_pos_left (by linarith) hr2_pos
  have h_sqrt := Real.sqrt_lt_sqrt (sq_nonneg r) h_sq
  rw [Real.sqrt_sq hr.le, Real.sqrt_sq dist_nonneg] at h_sqrt
  exact h_sqrt

/-- **Lemma 1 (`\label{lemma:LemmaP}`) — Uniform Coverage Radius Characterization**:
For a sector of radius $r > 0$ and any candidate RIS angle
$\alpha \in [-\frac{\pi}{3}, \frac{\pi}{3}]$ on the boundary arc $AB$, every user in the sector
$OAB$ lies within distance $r$ of the RIS at $P(\alpha) = (r \cos\alpha, r \sin\alpha)$ if and
only if $\alpha = 0$ (i.e., the RIS is located at the opposite midpoint $D$ with its boresight
facing the base station boresight). -/
theorem forall_mem_circularSector_dist_le_radius_iff {r α : ℝ} (hr : 0 < r)
    (hα : α ∈ Set.Icc (-(Real.pi / 3)) (Real.pi / 3)) :
    (∀ X ∈ circularSector r, dist X (circlePoint r α) ≤ r) ↔ α = 0 := by
  constructor
  · intro h_all
    rcases lt_trichotomy α 0 with h_neg | rfl | h_pos
    · have hA_le : dist (sectorVertexA r) (circlePoint r α) ≤ r :=
        h_all (sectorVertexA r) (sectorVertexA_mem_circularSector hr.le)
      rw [dist_comm (sectorVertexA r) (circlePoint r α)] at hA_le
      have hA_gt : r < dist (circlePoint r α) (sectorVertexA r) :=
        radius_lt_dist_sectorVertexA_of_neg_angle hr hα.1 h_neg
      linarith
    · rfl
    · have hB_le : dist (sectorVertexB r) (circlePoint r α) ≤ r :=
        h_all (sectorVertexB r) (sectorVertexB_mem_circularSector hr.le)
      rw [dist_comm (sectorVertexB r) (circlePoint r α)] at hB_le
      have hB_gt : r < dist (circlePoint r α) (sectorVertexB r) :=
        radius_lt_dist_sectorVertexB_of_pos_angle hr h_pos hα.2
      linarith
  · rintro rfl X hX
    exact dist_sectorMidpointD_le_of_mem_circularSector hX

/-- The worst-case (supremum) Euclidean distance
$\sup_{X \in \mathrm{Sector}(r)} \mathrm{dist}(X, P)$ from a candidate RIS location
$P \in \mathbb{R}^2$ to any user location $X$ in the $120^\circ$ circular sector $OAB$. -/
noncomputable def worstCaseSectorDist (r : ℝ) (P : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup ((fun X ↦ dist X P) '' circularSector r)

lemma worstCaseSectorDist_def (r : ℝ) (P : EuclideanSpace ℝ (Fin 2)) :
    worstCaseSectorDist r P = sSup ((fun X ↦ dist X P) '' circularSector r) := rfl

private lemma bddAbove_image_dist_circularSector (r : ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) :
    BddAbove ((fun X ↦ dist X P) '' circularSector r) := by
  refine ⟨r + dist bsOrigin P, ?_⟩
  rintro _ ⟨X, ⟨ρ, ⟨hρ_nonneg, hρ_le⟩, φ, _, rfl⟩, rfl⟩
  have h_tri : dist (circlePoint ρ φ) P ≤ dist (circlePoint ρ φ) bsOrigin + dist bsOrigin P :=
    dist_triangle (circlePoint ρ φ) bsOrigin P
  rw [dist_circlePoint_bsOrigin hρ_nonneg] at h_tri
  linarith

lemma dist_le_worstCaseSectorDist (r : ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) {X : EuclideanSpace ℝ (Fin 2)}
    (hX : X ∈ circularSector r) :
    dist X P ≤ worstCaseSectorDist r P :=
  le_csSup (bddAbove_image_dist_circularSector r P) ⟨X, hX, rfl⟩

/-- At the opposite midpoint $D$, the worst-case RIS-to-user distance across the $120^\circ$
circular sector $OAB$ is exactly the sector radius $r$ (`\label{lemma:LemmaP}`, line 305). -/
@[simp]
theorem worstCaseSectorDist_sectorMidpointD {r : ℝ} (hr : 0 ≤ r) :
    worstCaseSectorDist r (sectorMidpointD r) = r := by
  apply le_antisymm
  · rw [worstCaseSectorDist]
    have h_ne : ((fun X ↦ dist X (sectorMidpointD r)) '' circularSector r).Nonempty :=
      ⟨dist bsOrigin (sectorMidpointD r), bsOrigin, bsOrigin_mem_circularSector hr, rfl⟩
    refine csSup_le h_ne ?_
    rintro _ ⟨X, hX, rfl⟩
    exact dist_sectorMidpointD_le_of_mem_circularSector hX
  · have h_le : dist (sectorVertexA r) (sectorMidpointD r) ≤
        worstCaseSectorDist r (sectorMidpointD r) :=
      dist_le_worstCaseSectorDist r (sectorMidpointD r) (sectorVertexA_mem_circularSector hr)
    have h_eq : dist (sectorVertexA r) (sectorMidpointD r) = r := by
      rw [dist_comm (sectorVertexA r) (sectorMidpointD r),
        dist_sectorMidpointD_sectorVertexA hr]
    linarith

/-- **Lemma 1 (`\label{lemma:LemmaP}`) — Unique Minimax Optimality of $D$ on the Arc $AB$**:
For a sector of radius $r > 0$ and any candidate RIS placement $P \in \mathrm{Arc}_{AB}(r)$ on
the boundary arc $AB$:
1. The worst-case RIS-to-user distance across the sector satisfies
   $\mathrm{worstCaseSectorDist}(r, D) = r \le \mathrm{worstCaseSectorDist}(r, P)$;
2. Equality $\mathrm{worstCaseSectorDist}(r, P) = \mathrm{worstCaseSectorDist}(r, D)$ holds if and
   only if $P = D$ (the opposite end of the sector along the BS boresight). -/
theorem unique_optimal_ris_placement_on_sectorArcAB {r : ℝ} (hr : 0 < r)
    {P : EuclideanSpace ℝ (Fin 2)} (hP : P ∈ sectorArcAB r) :
    worstCaseSectorDist r (sectorMidpointD r) ≤ worstCaseSectorDist r P ∧
      (worstCaseSectorDist r P = worstCaseSectorDist r (sectorMidpointD r) ↔
        P = sectorMidpointD r) := by
  rcases hP with ⟨α, hα, rfl⟩
  rw [worstCaseSectorDist_sectorMidpointD hr.le]
  have h_ge : r ≤ worstCaseSectorDist r (circlePoint r α) := by
    rcases lt_trichotomy α 0 with h_neg | rfl | h_pos
    · have hA : r < dist (circlePoint r α) (sectorVertexA r) :=
        radius_lt_dist_sectorVertexA_of_neg_angle hr hα.1 h_neg
      rw [dist_comm (circlePoint r α) (sectorVertexA r)] at hA
      exact hA.le.trans (dist_le_worstCaseSectorDist r (circlePoint r α)
        (sectorVertexA_mem_circularSector hr.le))
    · rw [← sectorMidpointD_def, worstCaseSectorDist_sectorMidpointD hr.le]
    · have hB : r < dist (circlePoint r α) (sectorVertexB r) :=
        radius_lt_dist_sectorVertexB_of_pos_angle hr h_pos hα.2
      rw [dist_comm (circlePoint r α) (sectorVertexB r)] at hB
      exact hB.le.trans (dist_le_worstCaseSectorDist r (circlePoint r α)
        (sectorVertexB_mem_circularSector hr.le))
  refine ⟨h_ge, ?_⟩
  constructor
  · intro h_eq
    have h_all : ∀ X ∈ circularSector r, dist X (circlePoint r α) ≤ r := by
      intro X hX
      exact (dist_le_worstCaseSectorDist r (circlePoint r α) hX).trans h_eq.le
    have hα0 : α = 0 := (forall_mem_circularSector_dist_le_radius_iff hr hα).mp h_all
    rw [hα0, sectorMidpointD_def]
  · intro h_pt
    rw [h_pt, worstCaseSectorDist_sectorMidpointD hr.le]

end Papers.arxiv_2210_03948
