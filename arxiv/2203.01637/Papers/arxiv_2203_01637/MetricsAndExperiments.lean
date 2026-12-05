module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrine O Bangsgaard, Genoveva Burca,
   Evelina Ametova, Martin S Andersen, Jakob S Jørgensen, "Low-rank flat-field correction for
   artifact reduction in spectral computed tomography", arXiv:2203.01637,
   https://arxiv.org/abs/2203.01637. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Fin.Tuple.Sort

/-!
# SVD Complexity Scaling, Experimental Dimensions, and Relative Difference Metric

This module formalizes the computational complexity scaling, experimental scan dimensions, and
channel-wise relative difference metric from Bangsgaard, Burca, Ametova, Andersen, and Jørgensen
(2022), *Low-rank flat-field correction for artifact reduction in spectral computed tomography*
(`arXiv:2203.01637`), under standard Lean axioms.

Specifically, it covers:
1. The SVD operation count $\min(rs, m)^2 \max(rs, m)$ for an $rs \times m$ stacked spectral
   flat-field matrix, together with upper bounds, regime reductions, monotonicity, and
   single-versus-multiple flat-field scaling laws.
2. The experimental parameter record `SpectralCTDimensions`, its derived quantities, and exact
   evaluation on the IMAT neutron CT scan parameters ($r = 460$ detectors, $p = 120$ projections,
   $m = 339$ energy channels, $s = 8$ spectral flat-fields, pixel size $0.055\,\mathrm{mm}$, and
   angular step $1.5^\circ$), plus the $s = 1$ single-flat-field comparison and spectral redundancy
   inequalities.
3. The energy-channel relative difference metric $\mathrm{RD}(k) = \|X_k^{\mathrm{FBP}} -
   X_k^{\mathrm{LR-FBP}}\|_2 / \|X_k^{\mathrm{LR-FBP}}\|_2$, its bridge to
   `NumericalAnalysis.relativeL2Error`, norm/scaling/triangle properties, extremal and median
   channel existence over any nonempty energy grid, and a 339-channel closed-form non-vacuity
   witness.

Note: the contrast-to-noise ratio (CNR) discussed in Section 4.1 cites external ROI-based
conventions without specifying an explicit closed-form formula in the paper and is therefore
left unformalized.

## Main declarations

* **SVD complexity scaling**: `Papers.arxiv_2203_01637.svdComplexity`,
  `svdComplexity_def`, `svdComplexity_eq_mul_mul`, `svdComplexity_le_sq_mul`,
  `svdComplexity_le_mul_sq`, `svdComplexity_eq_sq_mul_of_le`, `svdComplexity_eq_mul_sq_of_le`,
  `svdComplexity_pos_iff`, `svdComplexity_mono`, `svdComplexity_mul_flatFields_of_le`,
  `svdComplexity_eq_mul_single_of_le`, `svdComplexity_neutron_eight`,
  `svdComplexity_neutron_single`, `svdComplexity_neutron_ratio`.
* **Experimental dimensions**: `Papers.arxiv_2203_01637.SpectralCTDimensions`,
  `SpectralCTDimensions.pixels`, `SpectralCTDimensions.sinogramSize`,
  `SpectralCTDimensions.stackedRows`, `SpectralCTDimensions.svdOps`,
  `neutronScanDimensions`, `neutronSingleFlatFieldDimensions`, `pixelSizeMm`, `angularStepDeg`,
  `neutron_fieldOfViewMm`, `neutron_angularCoverageDeg`.
* **Relative difference metric**: `Papers.arxiv_2203_01637.relativeDifference`,
  `Papers.arxiv_2203_01637.channelRelativeDifference`, `relativeDifference_eq_relativeL2Error`,
  `relativeDifference_nonneg`, `relativeDifference_self`, `relativeDifference_zero_right`,
  `relativeDifference_eq_zero_iff`, `relativeDifference_pos_iff`, `relativeDifference_smul`,
  `norm_sub_eq_relativeDifference_mul`, `relativeDifference_triangle_le`,
  `exists_min_max_channelRelativeDifference`, `exists_median_channelRelativeDifference`,
  `exists_median_channelRelativeDifference_odd`,
  `exists_neutronChannel_relativeDifference_witness`.

## Source correspondence

* `main_spectral.tex`, Section 2.1 (low-rank approximation
  complexity $\mathcal{O}(\min(rs, m)^2 \max(rs, m))$): `svdComplexity` and its scaling theorems.
* `main_spectral.tex`, Section 3.1, Table 1: `SpectralCTDimensions`, `neutronScanDimensions`,
  `neutronSingleFlatFieldDimensions`, `pixelSizeMm`, `angularStepDeg`, and the exact neutron
  parameter theorems.
* `main_spectral.tex`, Section 4.2:
  `relativeDifference`, `channelRelativeDifference`, `relativeDifference_eq_relativeL2Error`,
  `exists_min_max_channelRelativeDifference`, `exists_median_channelRelativeDifference`, and
  `exists_neutronChannel_relativeDifference_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_01637

/-! ### Section 2.1: SVD Computational Scaling -/

/-- Exact SVD operation-count scaling expression $\min(rs, m)^2 \max(rs, m)$ for an $rs \times m$
stacked spectral flat-field matrix with `r` detectors, `s` spectral flat-fields, and `m` energy
channels. -/
def svdComplexity (r s m : ℕ) : ℕ :=
  min (r * s) m ^ 2 * max (r * s) m

/-- Definitional expansion of `svdComplexity`. -/
theorem svdComplexity_def (r s m : ℕ) :
    svdComplexity r s m = min (r * s) m ^ 2 * max (r * s) m :=
  rfl

/-- Zero detectors give zero SVD complexity. -/
@[simp, grind =]
theorem svdComplexity_zero_left (s m : ℕ) : svdComplexity 0 s m = 0 := by
  simp [svdComplexity]

/-- Zero spectral flat-fields give zero SVD complexity. -/
@[simp, grind =]
theorem svdComplexity_zero_mid (r m : ℕ) : svdComplexity r 0 m = 0 := by
  simp [svdComplexity]

/-- Zero energy channels give zero SVD complexity. -/
@[simp, grind =]
theorem svdComplexity_zero_right (r s : ℕ) : svdComplexity r s 0 = 0 := by
  simp [svdComplexity]

/-- Product decomposition `svdComplexity r s m = min (r * s) m * (r * s * m)`, obtained from
`min a b * max a b = a * b`. -/
theorem svdComplexity_eq_mul_mul (r s m : ℕ) :
    svdComplexity r s m = min (r * s) m * (r * s * m) := by
  rw [svdComplexity_def, sq, mul_assoc]
  rcases le_total (r * s) m with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, mul_comm]

/-- Upper bound `svdComplexity r s m ≤ (r * s) ^ 2 * m`. -/
theorem svdComplexity_le_sq_mul (r s m : ℕ) :
    svdComplexity r s m ≤ (r * s) ^ 2 * m := by
  rw [svdComplexity_eq_mul_mul]
  calc
    min (r * s) m * (r * s * m) ≤ r * s * (r * s * m) := Nat.mul_le_mul_right _ (min_le_left _ _)
    _ = (r * s) ^ 2 * m := by ring

/-- Upper bound `svdComplexity r s m ≤ r * s * m ^ 2`. -/
theorem svdComplexity_le_mul_sq (r s m : ℕ) :
    svdComplexity r s m ≤ r * s * m ^ 2 := by
  rw [svdComplexity_eq_mul_mul]
  calc
    min (r * s) m * (r * s * m) ≤ m * (r * s * m) := Nat.mul_le_mul_right _ (min_le_right _ _)
    _ = r * s * m ^ 2 := by ring

/-- Exact formula `(r * s) ^ 2 * m` in the row-limited regime `r * s ≤ m`. -/
theorem svdComplexity_eq_sq_mul_of_le {r s m : ℕ} (h : r * s ≤ m) :
    svdComplexity r s m = (r * s) ^ 2 * m := by
  rw [svdComplexity_def, min_eq_left h, max_eq_right h]

/-- Exact formula `r * s * m ^ 2` in the energy-limited regime `m ≤ r * s`. -/
theorem svdComplexity_eq_mul_sq_of_le {r s m : ℕ} (h : m ≤ r * s) :
    svdComplexity r s m = r * s * m ^ 2 := by
  rw [svdComplexity_def, min_eq_right h, max_eq_left h, mul_comm]

/-- Positivity characterization: `svdComplexity r s m > 0` iff all three dimensions are
positive. -/
theorem svdComplexity_pos_iff {r s m : ℕ} :
    0 < svdComplexity r s m ↔ 0 < r ∧ 0 < s ∧ 0 < m := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp at h
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp at h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at h
    exact ⟨hr, hs, hm⟩
  · rintro ⟨hr, hs, hm⟩
    rw [svdComplexity_eq_mul_mul]
    exact Nat.mul_pos (lt_min (Nat.mul_pos hr hs) hm) (Nat.mul_pos (Nat.mul_pos hr hs) hm)

/-- Componentwise monotonicity of `svdComplexity`. -/
theorem svdComplexity_mono {r₁ r₂ s₁ s₂ m₁ m₂ : ℕ} (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) (hm : m₁ ≤ m₂) :
    svdComplexity r₁ s₁ m₁ ≤ svdComplexity r₂ s₂ m₂ := by
  have hrs : r₁ * s₁ ≤ r₂ * s₂ := Nat.mul_le_mul hr hs
  rw [svdComplexity_def, svdComplexity_def]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (min_le_min hrs hm) 2) (max_le_max hrs hm)

/-- Linear scaling with the flat-field multiplier `k` once `m ≤ r * s`. -/
theorem svdComplexity_mul_flatFields_of_le {r s k m : ℕ} (h : m ≤ r * s) :
    svdComplexity r (k * s) m = k * svdComplexity r s m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hmul : m ≤ r * (k * s) := by
      calc
        m ≤ r * s := h
        _ = 1 * (r * s) := (one_mul _).symm
        _ ≤ k * (r * s) := Nat.mul_le_mul_right _ hk
        _ = r * (k * s) := by ring
    rw [svdComplexity_eq_mul_sq_of_le hmul, svdComplexity_eq_mul_sq_of_le h]
    ring

/-- Linear scaling in the number of flat-fields `s` relative to a single flat-field whenever
`m ≤ r`. -/
theorem svdComplexity_eq_mul_single_of_le {r s m : ℕ} (h : m ≤ r) :
    svdComplexity r s m = s * svdComplexity r 1 m := by
  have h' : m ≤ r * 1 := by simpa using h
  simpa using svdComplexity_mul_flatFields_of_le (r := r) (s := 1) (k := s) (m := m) h'

/-- Quadratic scaling with the flat-field multiplier `k` when `k * (r * s) ≤ m`. -/
theorem svdComplexity_mul_flatFields_sq_of_le {r s k m : ℕ} (h : k * (r * s) ≤ m) :
    svdComplexity r (k * s) m = k ^ 2 * svdComplexity r s m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hrs : r * s ≤ m := by
      calc
        r * s = 1 * (r * s) := (one_mul _).symm
        _ ≤ k * (r * s) := Nat.mul_le_mul_right _ hk
        _ ≤ m := h
    have hmul : r * (k * s) ≤ m := by
      calc
        r * (k * s) = k * (r * s) := by ring
        _ ≤ m := h
    rw [svdComplexity_eq_sq_mul_of_le hmul, svdComplexity_eq_sq_mul_of_le hrs]
    ring

/-- Global quadratic upper bound relative to the single-flat-field SVD complexity. -/
theorem svdComplexity_le_sq_mul_single (r s m : ℕ) :
    svdComplexity r s m ≤ s ^ 2 * svdComplexity r 1 m := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · rw [svdComplexity_eq_mul_mul, svdComplexity_eq_mul_mul]
    have hmin : min (r * s) m ≤ s * min r m := by
      rcases le_min_iff.mp (le_rfl : min r m ≤ min r m) with ⟨_, _⟩
      have h1 : min (r * s) m ≤ s * r := (min_le_left _ _).trans (by rw [mul_comm])
      have h2 : min (r * s) m ≤ s * m := by
        calc
          min (r * s) m ≤ m := min_le_right _ _
          _ = 1 * m := (one_mul m).symm
          _ ≤ s * m := Nat.mul_le_mul_right m hs
      rw [mul_min_of_nonneg _ _ (Nat.zero_le s)]
      exact le_min h1 h2
    have hmul : r * s * m = s * (r * 1 * m) := by ring
    calc
      min (r * s) m * (r * s * m) ≤ (s * min r m) * (s * (r * 1 * m)) := by
        rw [hmul]
        exact Nat.mul_le_mul_right _ hmin
      _ = s ^ 2 * (min (r * 1) m * (r * 1 * m)) := by simp [sq]; ring

/-- Exact SVD operation count for the eight-flat-field neutron CT experiment
(`r = 460`, `s = 8`, `m = 339`). -/
theorem svdComplexity_neutron_eight : svdComplexity 460 8 339 = 422909280 := by
  rw [svdComplexity_eq_mul_sq_of_le (by omega)]
  norm_num

/-- Exact SVD operation count for the single-flat-field neutron CT experiment
(`r = 460`, `s = 1`, `m = 339`). -/
theorem svdComplexity_neutron_single : svdComplexity 460 1 339 = 52863660 := by
  rw [svdComplexity_eq_mul_sq_of_le (by omega)]
  norm_num

/-- Eight spectral flat-fields require exactly eight times the SVD operations of one spectral
flat-field in the neutron CT dimension regime. -/
theorem svdComplexity_neutron_ratio :
    svdComplexity 460 8 339 = 8 * svdComplexity 460 1 339 := by
  simpa using svdComplexity_eq_mul_single_of_le (r := 460) (s := 8) (m := 339) (by omega)

/-! ### Section 3.1: Neutron Experimental Dimensions (Table 1) -/

/-- Dimension record for a two-dimensional spectral CT acquisition setup. -/
@[ext]
structure SpectralCTDimensions where
  /-- Number of detector elements `r`. -/
  detectors : ℕ
  /-- Number of projection angles `p`. -/
  projections : ℕ
  /-- Number of energy channels `m`. -/
  energyChannels : ℕ
  /-- Number of acquired spectral flat-fields `s`. -/
  flatFields : ℕ
  deriving DecidableEq

namespace SpectralCTDimensions

/-- Reconstruction pixel count `n = r ^ 2` on a square `r × r` grid. -/
def pixels (dim : SpectralCTDimensions) : ℕ :=
  dim.detectors ^ 2

/-- Definitional expansion of `SpectralCTDimensions.pixels`. -/
theorem pixels_def (dim : SpectralCTDimensions) : dim.pixels = dim.detectors ^ 2 :=
  rfl

/-- Simp lemma for `pixels` on a constructor. -/
@[simp, grind =]
theorem pixels_mk (r p m s : ℕ) : (SpectralCTDimensions.mk r p m s).pixels = r ^ 2 :=
  rfl

/-- Per-channel sinogram dimension `r * p`. -/
def sinogramSize (dim : SpectralCTDimensions) : ℕ :=
  dim.detectors * dim.projections

/-- Definitional expansion of `SpectralCTDimensions.sinogramSize`. -/
theorem sinogramSize_def (dim : SpectralCTDimensions) :
    dim.sinogramSize = dim.detectors * dim.projections :=
  rfl

/-- Simp lemma for `sinogramSize` on a constructor. -/
@[simp, grind =]
theorem sinogramSize_mk (r p m s : ℕ) :
    (SpectralCTDimensions.mk r p m s).sinogramSize = r * p :=
  rfl

/-- Row count `s * r` of the vertically stacked spectral flat-field matrix. -/
def stackedRows (dim : SpectralCTDimensions) : ℕ :=
  dim.flatFields * dim.detectors

/-- Definitional expansion of `SpectralCTDimensions.stackedRows`. -/
theorem stackedRows_def (dim : SpectralCTDimensions) :
    dim.stackedRows = dim.flatFields * dim.detectors :=
  rfl

/-- Simp lemma for `stackedRows` on a constructor. -/
@[simp, grind =]
theorem stackedRows_mk (r p m s : ℕ) :
    (SpectralCTDimensions.mk r p m s).stackedRows = s * r :=
  rfl

/-- Commuted product identity `dim.stackedRows = dim.detectors * dim.flatFields`. -/
theorem stackedRows_eq_detectors_mul_flatFields (dim : SpectralCTDimensions) :
    dim.stackedRows = dim.detectors * dim.flatFields := by
  rw [stackedRows_def, mul_comm]

/-- SVD complexity `svdComplexity dim.detectors dim.flatFields dim.energyChannels`. -/
def svdOps (dim : SpectralCTDimensions) : ℕ :=
  svdComplexity dim.detectors dim.flatFields dim.energyChannels

/-- Definitional expansion of `SpectralCTDimensions.svdOps`. -/
theorem svdOps_def (dim : SpectralCTDimensions) :
    dim.svdOps = svdComplexity dim.detectors dim.flatFields dim.energyChannels :=
  rfl

/-- Simp lemma for `svdOps` on a constructor. -/
@[simp, grind =]
theorem svdOps_mk (r p m s : ℕ) :
    (SpectralCTDimensions.mk r p m s).svdOps = svdComplexity r s m :=
  rfl

/-- In the energy-limited regime `m ≤ s * r`, `dim.svdOps` equals
`dim.stackedRows * dim.energyChannels ^ 2`. -/
theorem svdOps_eq_of_le (dim : SpectralCTDimensions)
    (h : dim.energyChannels ≤ dim.stackedRows) :
    dim.svdOps = dim.stackedRows * dim.energyChannels ^ 2 := by
  rw [svdOps_def, stackedRows_def]
  rw [stackedRows_def] at h
  have h' : dim.energyChannels ≤ dim.detectors * dim.flatFields := by
    simpa [mul_comm] using h
  rw [svdComplexity_eq_mul_sq_of_le h', mul_comm dim.flatFields dim.detectors]

end SpectralCTDimensions

/-- Experimental parameters for the neutron CT dataset: `r = 460`, `p = 120`, `m = 339`,
`s = 8`. -/
def neutronScanDimensions : SpectralCTDimensions :=
  ⟨460, 120, 339, 8⟩

/-- Single-flat-field neutron CT parameters (`s = 1`) used for robustness comparisons. -/
def neutronSingleFlatFieldDimensions : SpectralCTDimensions :=
  ⟨460, 120, 339, 1⟩

/-- Physical pixel size `0.055` mm (`55 / 1000` mm) of the neutron CT scan. -/
def pixelSizeMm : ℚ :=
  55 / 1000

/-- Equidistant angular increment `1.5°` (`3 / 2` degrees) of the neutron CT scan. -/
def angularStepDeg : ℚ :=
  3 / 2

/-- Pixel count `460 ^ 2 = 211600` for the neutron CT scan. -/
theorem neutronScanDimensions_pixels : neutronScanDimensions.pixels = 211600 := by
  norm_num [neutronScanDimensions]

/-- Per-channel sinogram size `460 * 120 = 55200` for the neutron CT scan. -/
theorem neutronScanDimensions_sinogramSize : neutronScanDimensions.sinogramSize = 55200 := by
  norm_num [neutronScanDimensions]

/-- Stacked flat-field row count `8 * 460 = 3680` for the neutron CT scan. -/
theorem neutronScanDimensions_stackedRows : neutronScanDimensions.stackedRows = 3680 := by
  norm_num [neutronScanDimensions]

/-- SVD operation count `422909280` for the eight-flat-field neutron CT scan. -/
theorem neutronScanDimensions_svdOps : neutronScanDimensions.svdOps = 422909280 := by
  simpa [neutronScanDimensions] using svdComplexity_neutron_eight

/-- Stacked flat-field row count `1 * 460 = 460` for the single-flat-field neutron CT scan. -/
theorem neutronSingleFlatFieldDimensions_stackedRows :
    neutronSingleFlatFieldDimensions.stackedRows = 460 := by
  norm_num [neutronSingleFlatFieldDimensions]

/-- SVD operation count `52863660` for the single-flat-field neutron CT scan. -/
theorem neutronSingleFlatFieldDimensions_svdOps :
    neutronSingleFlatFieldDimensions.svdOps = 52863660 := by
  simpa [neutronSingleFlatFieldDimensions] using svdComplexity_neutron_single

/-- The eight-flat-field neutron scan uses eight times the SVD operations of the single-flat-field
scan. -/
theorem neutronScanDimensions_svdOps_eq_eight_mul :
    neutronScanDimensions.svdOps = 8 * neutronSingleFlatFieldDimensions.svdOps := by
  simpa [neutronScanDimensions, neutronSingleFlatFieldDimensions] using svdComplexity_neutron_ratio

/-- Physical field-of-view side length `460 * 0.055 = 25.3` mm (approximately `25` mm). -/
theorem neutron_fieldOfViewMm :
    (neutronScanDimensions.detectors : ℚ) * pixelSizeMm = 253 / 10 := by
  norm_num [neutronScanDimensions, pixelSizeMm]

/-- Total angular span `120 * 1.5° = 180°` across the `120` equidistant projections. -/
theorem neutron_angularCoverageDeg :
    (neutronScanDimensions.projections : ℚ) * angularStepDeg = 180 := by
  norm_num [neutronScanDimensions, angularStepDeg]

/-- Spectral redundancy inequality `s < m` (`8 < 339`): far more energy channels than acquired
flat-fields. -/
theorem neutron_flatFields_lt_energyChannels :
    neutronScanDimensions.flatFields < neutronScanDimensions.energyChannels := by
  norm_num [neutronScanDimensions]

/-- Detector-vs-spectral ordering `m < r` (`339 < 460`). -/
theorem neutron_energyChannels_lt_detectors :
    neutronScanDimensions.energyChannels < neutronScanDimensions.detectors := by
  norm_num [neutronScanDimensions]

/-- Stacked-matrix aspect inequality `m < s * r` (`339 < 3680`). -/
theorem neutron_energyChannels_lt_stackedRows :
    neutronScanDimensions.energyChannels < neutronScanDimensions.stackedRows := by
  norm_num [neutronScanDimensions]

/-- Even with a single spectral flat-field (`s = 1`), `m < r` (`339 < 460`). -/
theorem neutron_single_energyChannels_lt_stackedRows :
    neutronSingleFlatFieldDimensions.energyChannels <
      neutronSingleFlatFieldDimensions.stackedRows := by
  norm_num [neutronSingleFlatFieldDimensions]

/-! ### Section 4.2: Relative Difference Metric RD(k) and Energy Selection -/

/-- Relative Euclidean difference `‖xFBP - xLR‖ / ‖xLR‖` between an FBP reconstruction `xFBP` and
a low-rank flat-field FBP reconstruction `xLR`. Meaningful normalization requires `xLR ≠ 0`; at
`xLR = 0`, real division totalizes to `0`. -/
noncomputable def relativeDifference {n : ℕ} (xFBP xLR : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖xFBP - xLR‖ / ‖xLR‖

/-- Definitional expansion of `relativeDifference`. -/
theorem relativeDifference_def {n : ℕ} (xFBP xLR : EuclideanSpace ℝ (Fin n)) :
    relativeDifference xFBP xLR = ‖xFBP - xLR‖ / ‖xLR‖ :=
  rfl

/-- Energy-channel relative difference `RD(k)` between channel-wise FBP and LR-FBP reconstructions
`xFBP` and `xLR`. -/
noncomputable def channelRelativeDifference {m n : ℕ}
    (xFBP xLR : Fin m → EuclideanSpace ℝ (Fin n)) (k : Fin m) : ℝ :=
  relativeDifference (xFBP k) (xLR k)

/-- Definitional expansion of `channelRelativeDifference`. -/
theorem channelRelativeDifference_def {m n : ℕ}
    (xFBP xLR : Fin m → EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    channelRelativeDifference xFBP xLR k = relativeDifference (xFBP k) (xLR k) :=
  rfl

/-- Exact bridge identifying `relativeDifference xFBP xLR` with
`NumericalAnalysis.relativeL2Error` using `xLR` as the reference profile. -/
theorem relativeDifference_eq_relativeL2Error {n : ℕ}
    (xFBP xLR : EuclideanSpace ℝ (Fin n)) :
    relativeDifference xFBP xLR =
      NumericalAnalysis.relativeL2Error (fun i ↦ xLR i) (fun i ↦ xFBP i) := by
  rw [relativeDifference_def, NumericalAnalysis.relativeL2Error_def,
    NumericalAnalysis.l2GridNorm_eq_norm_euclideanSpace,
    NumericalAnalysis.l2GridNorm_eq_norm_euclideanSpace]
  have hsub :
      (WithLp.toLp 2 ((fun i ↦ xLR i) - (fun i ↦ xFBP i)) :
        EuclideanSpace ℝ (Fin n)) = xLR - xFBP := by
    ext i
    rfl
  have href : (WithLp.toLp 2 (fun i ↦ xLR i) : EuclideanSpace ℝ (Fin n)) = xLR := by
    ext i
    rfl
  rw [hsub, href, norm_sub_rev]

/-- Channel-wise bridge identifying `channelRelativeDifference` with
`NumericalAnalysis.relativeL2Error`. -/
theorem channelRelativeDifference_eq_relativeL2Error {m n : ℕ}
    (xFBP xLR : Fin m → EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    channelRelativeDifference xFBP xLR k =
      NumericalAnalysis.relativeL2Error (fun i ↦ xLR k i) (fun i ↦ xFBP k i) :=
  relativeDifference_eq_relativeL2Error (xFBP k) (xLR k)

/-- `relativeDifference` is always nonnegative. -/
theorem relativeDifference_nonneg {n : ℕ} (xFBP xLR : EuclideanSpace ℝ (Fin n)) :
    0 ≤ relativeDifference xFBP xLR :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- `channelRelativeDifference` is always nonnegative. -/
theorem channelRelativeDifference_nonneg {m n : ℕ}
    (xFBP xLR : Fin m → EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    0 ≤ channelRelativeDifference xFBP xLR k :=
  relativeDifference_nonneg _ _

/-- Reflexivity: the relative difference of a reconstruction against itself vanishes. -/
@[simp, grind =]
theorem relativeDifference_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    relativeDifference x x = 0 := by
  rw [relativeDifference_def, sub_self, norm_zero, zero_div]

/-- Channel-wise reflexivity of `channelRelativeDifference`. -/
@[simp, grind =]
theorem channelRelativeDifference_self {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    channelRelativeDifference x x k = 0 :=
  relativeDifference_self (x k)

/-- Totalized-division guard: when the denominator vector `xLR` is `0`, `relativeDifference`
evaluates to `0` regardless of `xFBP`. -/
@[simp, grind =]
theorem relativeDifference_zero_right {n : ℕ} (xFBP : EuclideanSpace ℝ (Fin n)) :
    relativeDifference xFBP 0 = 0 := by
  rw [relativeDifference_def, norm_zero, div_zero]

/-- Channel-wise totalized-division guard when `xLR = 0`. -/
@[simp, grind =]
theorem channelRelativeDifference_zero_right {m n : ℕ}
    (xFBP : Fin m → EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    channelRelativeDifference xFBP 0 k = 0 :=
  relativeDifference_zero_right (xFBP k)

/-- On a nonzero reference reconstruction `xLR ≠ 0`, `relativeDifference 0 xLR = 1`. -/
theorem relativeDifference_zero_left {n : ℕ} {xLR : EuclideanSpace ℝ (Fin n)} (hxLR : xLR ≠ 0) :
    relativeDifference 0 xLR = 1 := by
  have hpos : 0 < ‖xLR‖ := norm_pos_iff.mpr hxLR
  rw [relativeDifference_def, zero_sub, norm_neg, div_self hpos.ne']

/-- Definiteness: for `xLR ≠ 0`, `relativeDifference xFBP xLR = 0` iff `xFBP = xLR`. -/
theorem relativeDifference_eq_zero_iff {n : ℕ} {xFBP xLR : EuclideanSpace ℝ (Fin n)}
    (hxLR : xLR ≠ 0) :
    relativeDifference xFBP xLR = 0 ↔ xFBP = xLR := by
  have hpos : 0 < ‖xLR‖ := norm_pos_iff.mpr hxLR
  rw [relativeDifference_def, div_eq_zero_iff, or_iff_left hpos.ne', norm_eq_zero, sub_eq_zero]

/-- Strict positivity: for `xLR ≠ 0`, `0 < relativeDifference xFBP xLR` iff `xFBP ≠ xLR`. -/
theorem relativeDifference_pos_iff {n : ℕ} {xFBP xLR : EuclideanSpace ℝ (Fin n)}
    (hxLR : xLR ≠ 0) :
    0 < relativeDifference xFBP xLR ↔ xFBP ≠ xLR := by
  have hpos : 0 < ‖xLR‖ := norm_pos_iff.mpr hxLR
  rw [relativeDifference_def, div_pos_iff_of_pos_right hpos, norm_pos_iff, sub_ne_zero]

/-- Scale invariance of `relativeDifference` under any nonzero scalar factor `c ≠ 0`. -/
theorem relativeDifference_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (xFBP xLR : EuclideanSpace ℝ (Fin n)) :
    relativeDifference (c • xFBP) (c • xLR) = relativeDifference xFBP xLR := by
  rw [relativeDifference_def, ← smul_sub, norm_smul, norm_smul,
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc), ← relativeDifference_def]

/-- Exact recovery of the Euclidean difference norm `‖xFBP - xLR‖` from `relativeDifference`
when `xLR ≠ 0`. -/
theorem norm_sub_eq_relativeDifference_mul {n : ℕ} {xFBP xLR : EuclideanSpace ℝ (Fin n)}
    (hxLR : xLR ≠ 0) :
    ‖xFBP - xLR‖ = relativeDifference xFBP xLR * ‖xLR‖ := by
  have hpos : 0 < ‖xLR‖ := norm_pos_iff.mpr hxLR
  rw [relativeDifference_def, div_mul_cancel₀ _ hpos.ne']

/-- Triangle-type upper bound relative to a fixed nonzero reference reconstruction `xLR ≠ 0`. -/
theorem relativeDifference_triangle_le {n : ℕ} {xLR : EuclideanSpace ℝ (Fin n)} (hxLR : xLR ≠ 0)
    (xMid xFBP : EuclideanSpace ℝ (Fin n)) :
    relativeDifference xFBP xLR ≤
      relativeDifference xMid xLR + ‖xFBP - xMid‖ / ‖xLR‖ := by
  have hpos : 0 < ‖xLR‖ := norm_pos_iff.mpr hxLR
  rw [relativeDifference_def, relativeDifference_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  calc
    ‖xFBP - xLR‖ = ‖(xFBP - xMid) + (xMid - xLR)‖ := by congr 1; abel
    _ ≤ ‖xFBP - xMid‖ + ‖xMid - xLR‖ := norm_add_le _ _
    _ = ‖xMid - xLR‖ + ‖xFBP - xMid‖ := add_comm _ _

/-- Reverse triangle bound for relative norm magnitude distortion. -/
theorem abs_norm_sub_div_le_relativeDifference {n : ℕ}
    (xFBP xLR : EuclideanSpace ℝ (Fin n)) :
    |‖xFBP‖ - ‖xLR‖| / ‖xLR‖ ≤ relativeDifference xFBP xLR := by
  rw [relativeDifference_def]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le xFBP xLR) (norm_nonneg xLR)

/-- Existence of energy channels attaining the minimum and maximum relative difference over any
nonempty finite energy set (`0 < m`). -/
theorem exists_min_max_channelRelativeDifference {m n : ℕ} (hm : 0 < m)
    (xFBP xLR : Fin m → EuclideanSpace ℝ (Fin n)) :
    ∃ kMin kMax : Fin m,
      (∀ k : Fin m,
        channelRelativeDifference xFBP xLR kMin ≤ channelRelativeDifference xFBP xLR k) ∧
      (∀ k : Fin m,
        channelRelativeDifference xFBP xLR k ≤ channelRelativeDifference xFBP xLR kMax) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨kMin, _, hkMin⟩ :=
    Finset.exists_min_image Finset.univ (channelRelativeDifference xFBP xLR) hne
  obtain ⟨kMax, _, hkMax⟩ :=
    Finset.exists_max_image Finset.univ (channelRelativeDifference xFBP xLR) hne
  exact ⟨kMin, kMax, fun k ↦ hkMin k (Finset.mem_univ k), fun k ↦ hkMax k (Finset.mem_univ k)⟩

/-- Existence of an order-statistic median energy channel `kMed` for `channelRelativeDifference`
whenever `0 < m`: at least `m / 2 + 1` channels have `RD(k) ≤ RD(kMed)` and at least
`m - m / 2` channels have `RD(kMed) ≤ RD(k)`. -/
theorem exists_median_channelRelativeDifference {m n : ℕ} (hm : 0 < m)
    (xFBP xLR : Fin m → EuclideanSpace ℝ (Fin n)) :
    ∃ kMed : Fin m,
      m / 2 + 1 ≤
        (Finset.univ.filter fun k ↦
          channelRelativeDifference xFBP xLR k ≤
            channelRelativeDifference xFBP xLR kMed).card ∧
      m - m / 2 ≤
        (Finset.univ.filter fun k ↦
          channelRelativeDifference xFBP xLR kMed ≤
            channelRelativeDifference xFBP xLR k).card := by
  classical
  let vals : Fin m → ℝ := channelRelativeDifference xFBP xLR
  let σ : Equiv.Perm (Fin m) := Tuple.sort vals
  have hmono : Monotone (vals ∘ σ) := Tuple.monotone_sort vals
  let idx : Fin m := ⟨m / 2, Nat.div_lt_self hm (by decide)⟩
  refine ⟨σ idx, ?_, ?_⟩
  · let fLow : Fin (m / 2 + 1) → Fin m := fun j ↦ σ ⟨j.1, by have hj := j.2; omega⟩
    have hfLow_inj : Function.Injective fLow := by
      intro a b hab
      have harg : (⟨a.1, by have ha := a.2; omega⟩ : Fin m) = ⟨b.1, by have hb := b.2; omega⟩ :=
        σ.injective hab
      ext
      exact Fin.mk.inj harg
    have hsub :
        Finset.univ.image fLow ⊆ Finset.univ.filter fun k ↦ vals k ≤ vals (σ idx) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hle : (⟨j.1, by have hj := j.2; omega⟩ : Fin m) ≤ idx := by
        change j.1 ≤ m / 2
        omega
      exact hmono hle
    have hcard : (Finset.univ.image fLow).card = m / 2 + 1 := by
      rw [Finset.card_image_of_injective _ hfLow_inj, Finset.card_fin]
    calc
      m / 2 + 1 = (Finset.univ.image fLow).card := hcard.symm
      _ ≤ (Finset.univ.filter fun k ↦ vals k ≤ vals (σ idx)).card := Finset.card_le_card hsub
  · let fHigh : Fin (m - m / 2) → Fin m := fun j ↦ σ ⟨m / 2 + j.1, by have hj := j.2; omega⟩
    have hfHigh_inj : Function.Injective fHigh := by
      intro a b hab
      have harg :
          (⟨m / 2 + a.1, by have ha := a.2; omega⟩ : Fin m) =
            ⟨m / 2 + b.1, by have hb := b.2; omega⟩ :=
        σ.injective hab
      ext
      have := Fin.mk.inj harg
      omega
    have hsub :
        Finset.univ.image fHigh ⊆ Finset.univ.filter fun k ↦ vals (σ idx) ≤ vals k := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hle : idx ≤ (⟨m / 2 + j.1, by have hj := j.2; omega⟩ : Fin m) := by
        change m / 2 ≤ m / 2 + j.1
        omega
      exact hmono hle
    have hcard : (Finset.univ.image fHigh).card = m - m / 2 := by
      rw [Finset.card_image_of_injective _ hfHigh_inj, Finset.card_fin]
    calc
      m - m / 2 = (Finset.univ.image fHigh).card := hcard.symm
      _ ≤ (Finset.univ.filter fun k ↦ vals (σ idx) ≤ vals k).card := Finset.card_le_card hsub

/-- Odd-channel median specialization (including `m = 339` energy channels): both lower and
upper count thresholds equal `(m + 1) / 2`. -/
theorem exists_median_channelRelativeDifference_odd {m n : ℕ} (hm : Odd m)
    (xFBP xLR : Fin m → EuclideanSpace ℝ (Fin n)) :
    ∃ kMed : Fin m,
      (m + 1) / 2 ≤
        (Finset.univ.filter fun k ↦
          channelRelativeDifference xFBP xLR k ≤
            channelRelativeDifference xFBP xLR kMed).card ∧
      (m + 1) / 2 ≤
        (Finset.univ.filter fun k ↦
          channelRelativeDifference xFBP xLR kMed ≤
            channelRelativeDifference xFBP xLR k).card := by
  rcases hm with ⟨t, rfl⟩
  have hpos : 0 < 2 * t + 1 := by omega
  obtain ⟨kMed, hlow, hhigh⟩ := exists_median_channelRelativeDifference hpos xFBP xLR
  refine ⟨kMed, ?_, ?_⟩
  · have hEq : (2 * t + 1) / 2 + 1 = (2 * t + 1 + 1) / 2 := by omega
    simpa [hEq] using hlow
  · have hEq : 2 * t + 1 - (2 * t + 1) / 2 = (2 * t + 1 + 1) / 2 := by omega
    simpa [hEq] using hhigh

/-! ### Non-Vacuity and Sharpness Witnesses on 339 Energy Channels -/

private noncomputable def witnessLR (_k : Fin 339) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1, 0]

private noncomputable def witnessFBP (k : Fin 339) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 + (k.1 : ℝ) / 338, 0]

private lemma witnessLR_ne_zero (k : Fin 339) : witnessLR k ≠ 0 := by
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  norm_num [witnessLR] at h0

private lemma norm_witnessLR (k : Fin 339) : ‖witnessLR k‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsq : (∑ i : Fin 2, ‖witnessLR k i‖ ^ 2) = 1 := by
    simp [Fin.sum_univ_two, witnessLR]
  rw [hsq, Real.sqrt_one]

private lemma channelRelativeDifference_witness (k : Fin 339) :
    channelRelativeDifference witnessFBP witnessLR k = (k.1 : ℝ) / 338 := by
  have hdiff : ‖witnessFBP k - witnessLR k‖ = (k.1 : ℝ) / 338 := by
    rw [EuclideanSpace.norm_eq]
    have hsq : (∑ i : Fin 2, ‖(witnessFBP k - witnessLR k) i‖ ^ 2) = ((k.1 : ℝ) / 338) ^ 2 := by
      simp [Fin.sum_univ_two, witnessFBP, witnessLR, Real.norm_eq_abs, sq_abs]
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [channelRelativeDifference_def, relativeDifference_def, hdiff, norm_witnessLR, div_one]

/-- Concrete closed-form non-vacuity witness on all `339` energy channels of
`neutronScanDimensions`: `xLR` is uniformly nonzero, `RD(k) = k / 338` strictly increases across
channels, and channels `0`, `169`, and `338` attain the exact minimum `0`, median `1 / 2` (with
exact lower and upper counts `170 = (339 + 1) / 2`), and maximum `1`. -/
theorem exists_neutronChannel_relativeDifference_witness :
    ∃ xFBP xLR : Fin neutronScanDimensions.energyChannels → EuclideanSpace ℝ (Fin 2),
      ∃ kMin kMed kMax : Fin neutronScanDimensions.energyChannels,
        (∀ k, xLR k ≠ 0) ∧
        kMin < kMed ∧ kMed < kMax ∧
        channelRelativeDifference xFBP xLR kMin = 0 ∧
        channelRelativeDifference xFBP xLR kMed = 1 / 2 ∧
        channelRelativeDifference xFBP xLR kMax = 1 ∧
        (∀ k,
          channelRelativeDifference xFBP xLR kMin ≤ channelRelativeDifference xFBP xLR k) ∧
        (∀ k,
          channelRelativeDifference xFBP xLR k ≤ channelRelativeDifference xFBP xLR kMax) ∧
        (Finset.univ.filter fun k ↦
          channelRelativeDifference xFBP xLR k ≤
            channelRelativeDifference xFBP xLR kMed).card = 170 ∧
        (Finset.univ.filter fun k ↦
          channelRelativeDifference xFBP xLR kMed ≤
            channelRelativeDifference xFBP xLR k).card = 170 := by
  classical
  change ∃ xFBP xLR : Fin 339 → EuclideanSpace ℝ (Fin 2),
    ∃ kMin kMed kMax : Fin 339,
      (∀ k, xLR k ≠ 0) ∧
      kMin < kMed ∧ kMed < kMax ∧
      channelRelativeDifference xFBP xLR kMin = 0 ∧
      channelRelativeDifference xFBP xLR kMed = 1 / 2 ∧
      channelRelativeDifference xFBP xLR kMax = 1 ∧
      (∀ k, channelRelativeDifference xFBP xLR kMin ≤ channelRelativeDifference xFBP xLR k) ∧
      (∀ k, channelRelativeDifference xFBP xLR k ≤ channelRelativeDifference xFBP xLR kMax) ∧
      (Finset.univ.filter fun k ↦
        channelRelativeDifference xFBP xLR k ≤
          channelRelativeDifference xFBP xLR kMed).card = 170 ∧
      (Finset.univ.filter fun k ↦
        channelRelativeDifference xFBP xLR kMed ≤
          channelRelativeDifference xFBP xLR k).card = 170
  refine ⟨witnessFBP, witnessLR, (0 : Fin 339), (169 : Fin 339), (338 : Fin 339), ?_⟩
  have hval : ∀ k : Fin 339, channelRelativeDifference witnessFBP witnessLR k = (k.1 : ℝ) / 338 :=
    channelRelativeDifference_witness
  have hmin : channelRelativeDifference witnessFBP witnessLR 0 = 0 := by
    rw [hval]
    norm_num
  have hmed : channelRelativeDifference witnessFBP witnessLR 169 = 1 / 2 := by
    rw [hval]
    norm_num
  have hmax : channelRelativeDifference witnessFBP witnessLR 338 = 1 := by
    rw [hval]
    norm_num
  have hlow_eq :
      (Finset.univ.filter fun k : Fin 339 ↦
        channelRelativeDifference witnessFBP witnessLR k ≤
          channelRelativeDifference witnessFBP witnessLR 169) =
        Finset.univ.image (fun j : Fin 170 ↦ (⟨j.1, by have hj := j.2; omega⟩ : Fin 339)) := by
    ext k
    rw [hmed]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hval]
    constructor
    · intro hk
      have hk1 : k.1 ≤ 169 := by
        have hk' : (k.1 : ℝ) ≤ 169 := by linarith
        exact_mod_cast hk'
      refine ⟨⟨k.1, by omega⟩, ?_⟩
      ext
      rfl
    · rintro ⟨j, rfl⟩
      dsimp
      have hj : (j.1 : ℝ) ≤ 169 := by
        exact_mod_cast (show j.1 ≤ 169 by have := j.2; omega)
      linarith
  have hhigh_eq :
      (Finset.univ.filter fun k : Fin 339 ↦
        channelRelativeDifference witnessFBP witnessLR 169 ≤
          channelRelativeDifference witnessFBP witnessLR k) =
        Finset.univ.image
          (fun j : Fin 170 ↦ (⟨169 + j.1, by have hj := j.2; omega⟩ : Fin 339)) := by
    ext k
    rw [hmed]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hval]
    constructor
    · intro hk
      have hk1 : 169 ≤ k.1 := by
        have hk' : (169 : ℝ) ≤ (k.1 : ℝ) := by linarith
        exact_mod_cast hk'
      refine ⟨⟨k.1 - 169, by have := k.2; omega⟩, ?_⟩
      ext
      dsimp
      omega
    · rintro ⟨j, rfl⟩
      dsimp
      have hj : (169 : ℝ) ≤ ((169 + j.1 : ℕ) : ℝ) := by
        exact_mod_cast (show 169 ≤ 169 + j.1 by omega)
      linarith
  have hinj1 : Function.Injective
      (fun j : Fin 170 ↦ (⟨j.1, by have hj := j.2; omega⟩ : Fin 339)) := by
    intro a b hab
    ext
    exact Fin.mk.inj hab
  have hinj2 : Function.Injective
      (fun j : Fin 170 ↦ (⟨169 + j.1, by have hj := j.2; omega⟩ : Fin 339)) := by
    intro a b hab
    ext
    have := Fin.mk.inj hab
    omega
  refine ⟨witnessLR_ne_zero, by decide, by decide, hmin, hmed, hmax, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [hmin]
    exact channelRelativeDifference_nonneg witnessFBP witnessLR k
  · intro k
    rw [hval, hmax]
    have hk : (k.1 : ℝ) ≤ 338 := by
      exact_mod_cast (show k.1 ≤ 338 by have := k.2; omega)
    linarith
  · rw [hlow_eq, Finset.card_image_of_injective _ hinj1, Finset.card_fin]
  · rw [hhigh_eq, Finset.card_image_of_injective _ hinj2, Finset.card_fin]

/-- Sharpness witness for the `xLR ≠ 0` guard in `relativeDifference_eq_zero_iff`: when
`xLR = 0` and `xFBP ≠ 0`, the absolute difference norm is strictly positive while
`relativeDifference xFBP 0 = 0`. -/
theorem exists_relativeDifference_zero_ref_witness :
    ∃ xFBP : EuclideanSpace ℝ (Fin 2),
      xFBP ≠ 0 ∧ 0 < ‖xFBP - 0‖ ∧ relativeDifference xFBP 0 = 0 := by
  refine ⟨witnessLR 0, witnessLR_ne_zero 0, ?_, relativeDifference_zero_right _⟩
  rw [sub_zero, norm_witnessLR]
  norm_num

end Papers.arxiv_2203_01637
