module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Nazari, Gonzalo Seco-Granados,
   Pontus Johannisson, Henk Wymeersch, "MmWave 6D Radio Localization with a Snapshot Observation
   from a Single BS", arXiv:2204.05189 (v1), https://arxiv.org/abs/2204.05189. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Geometric, Signal, and Channel Model for 6D MmWave Localization

Formalizes Section II (System Model) and the channel-gain / Euler-angle model of Section VI from
Mohammad A. Nazari, Gonzalo Seco-Granados, Pontus Johannisson, and Henk Wymeersch, *MmWave 6D Radio
Localization with a Snapshot Observation from a Single BS* (`arXiv:2204.05189v1`), proved in Lean
with standard Lean axioms.

## Main declarations

* `actSO3`, `actSO3_mul`, `actSO3_inv_actSO3`, `inner_actSO3`, `norm_actSO3`: rigid 3D frame
  actions of `Matrix.specialOrthogonalGroup (Fin 3) ℝ` on `EuclideanSpace ℝ (Fin 3)`.
* `dirVec`, `norm_dirVec`, `vecAz`, `vecEl`, `dirVec_vecAz_vecEl`: unit-norm spherical direction
  map and exact `(azimuth, elevation)` inversion on `EuclideanSpace ℝ (Fin 3)`.
* `arrivalDir`, `departureDir`, `aoaAz`, `aoaEl`, `aodAz`, `aodEl`, `toa`: AoA, AoD, and ToA
  geometric maps for LoS (`m = 0`) and single-bounce NLoS (`m = 1, ..., M`) paths.
* `los_direction_condition`: the LoS opposite-direction identity
  `actSO3 RBS (departureDir ... 0) = -actSO3 RUE (arrivalDir ... 0)`.
* `arrayResponse`, `pathChannelMatrix`, `noiselessSignal`, `receivedSignal`: MIMO-OFDM array
  steering vectors, rank-1 path channels, and received pilot symbol model.
* `eulerRotation`, `channelGainSq`: Euler-angle orientation composition and radiation-pattern
  squared channel gain.

## Source correspondence

* `main.tex` (Section II, Eqs. (1)–(6), (15), Section VI setup).
-/

@[expose] public section

namespace Papers.arxiv_2204_05189

open scoped Real Matrix InnerProductSpace

/-! ### 1. Rigid Frame Action of `SO(3)` on `EuclideanSpace ℝ (Fin 3)` -/

section SO3Action

/-- Action of a rotation matrix `R ∈ SO(3)` on a 3D Euclidean vector `v` in global coordinates. -/
def actSO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp)

/-- Definitional unfolding of `actSO3`. -/
theorem actSO3_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    actSO3 R v = WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) :=
  rfl

/-- Coordinate evaluation of `actSO3`. -/
@[simp, grind =]
theorem actSO3_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    actSO3 R v i = ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) i :=
  rfl

/-- `actSO3 1` is the identity map. -/
@[simp]
theorem actSO3_one (v : EuclideanSpace ℝ (Fin 3)) :
    actSO3 (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) v = v := by
  ext i
  simp [actSO3_apply]

/-- Composition law for `actSO3`. -/
@[simp]
theorem actSO3_mul (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    actSO3 (R₁ * R₂) v = actSO3 R₁ (actSO3 R₂ v) := by
  ext i
  simp [actSO3_def, Matrix.mulVec_mulVec]

/-- Linearity: `actSO3 R` preserves negation. -/
@[simp]
theorem actSO3_neg (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    actSO3 R (-v) = -actSO3 R v := by
  ext i
  simp [actSO3_apply, Matrix.mulVec_neg]

/-- Linearity: `actSO3 R` preserves scalar multiplication. -/
@[simp]
theorem actSO3_smul (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    actSO3 R (c • v) = c • actSO3 R v := by
  ext i
  simp [actSO3_apply, Matrix.mulVec_smul]

/-- Linearity: `actSO3 R` preserves vector subtraction. -/
@[simp]
theorem actSO3_sub (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    actSO3 R (u - v) = actSO3 R u - actSO3 R v := by
  ext i
  simp [actSO3_apply, Matrix.mulVec_sub]

/-- Linearity: `actSO3 R` preserves vector addition. -/
@[simp]
theorem actSO3_add (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    actSO3 R (u + v) = actSO3 R u + actSO3 R v := by
  ext i
  simp [actSO3_apply, Matrix.mulVec_add]

/-- The inverse in `SO(3)` has underlying matrix equal to the transpose. -/
@[simp]
theorem coe_inv_eq_transpose (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ((R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  have h1 :
      ((R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    congrArg Subtype.val (inv_mul_cancel R)
  have h2 : (R : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 := by
    have hu := (Matrix.mem_unitaryGroup_iff (n := Fin 3) (α := ℝ)).mp R.2.1
    simpa [Matrix.star_eq_conjTranspose] using hu
  calc ((R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
      = ((R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          ((R : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) := by
          rw [h2, mul_one]
    _ = (((R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          (R : Matrix (Fin 3) (Fin 3) ℝ)) * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
          rw [mul_assoc]
    _ = (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by rw [h1, one_mul]

/-- Inverse action cancels forward action. -/
@[simp]
theorem actSO3_inv_actSO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    actSO3 R⁻¹ (actSO3 R v) = v := by
  rw [← actSO3_mul, inv_mul_cancel, actSO3_one]

/-- Forward action cancels inverse action. -/
@[simp]
theorem actSO3_actSO3_inv (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    actSO3 R (actSO3 R⁻¹ v) = v := by
  rw [← actSO3_mul, mul_inv_cancel, actSO3_one]

/-- Action of `R⁻¹` expressed directly via transpose multiplication `Rᵀ *ᵥ v`. -/
theorem actSO3_inv_eq_transpose (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    actSO3 R⁻¹ v = WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ v.ofLp) := by
  rw [actSO3_def, coe_inv_eq_transpose]

/-- `actSO3 R` preserves the Euclidean inner product. -/
@[simp]
theorem inner_actSO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪actSO3 R u, actSO3 R v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have hRtR : (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    have hu := (Matrix.mem_unitaryGroup_iff' (n := Fin 3) (α := ℝ)).mp R.2.1
    simpa [Matrix.star_eq_conjTranspose] using hu
  calc ⟪actSO3 R u, actSO3 R v⟫_ℝ
      = ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) ⬝ᵥ
          ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u.ofLp) := by
          simp [PiLp.inner_apply, dotProduct, mul_comm, actSO3_apply]
    _ = (((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) ᵥ*
          (R : Matrix (Fin 3) (Fin 3) ℝ)) ⬝ᵥ u.ofLp := by
          rw [Matrix.dotProduct_mulVec]
    _ = (v.ofLp ᵥ* (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ ᵥ*
          (R : Matrix (Fin 3) (Fin 3) ℝ)) ⬝ᵥ u.ofLp := by
          rw [← Matrix.vecMul_transpose]
    _ = (v.ofLp ᵥ* ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          (R : Matrix (Fin 3) (Fin 3) ℝ))) ⬝ᵥ u.ofLp := by
          rw [Matrix.vecMul_vecMul]
    _ = v.ofLp ⬝ᵥ u.ofLp := by rw [hRtR, Matrix.vecMul_one]
    _ = ⟪u, v⟫_ℝ := by
          simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- `actSO3 R` preserves the Euclidean norm. -/
@[simp]
theorem norm_actSO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖actSO3 R v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_actSO3]

end SO3Action

/-! ### 2. Unit-Norm Direction Vectors and Spherical Angle Extraction -/

section DirectionVectors

/-- Unit-norm 3D direction vector parametrized by azimuth `az` and elevation `el`:
`d(az, el) = [sin el * cos az, sin el * sin az, cos el]ᵀ`. -/
noncomputable def dirVec (az el : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin el * Real.cos az, Real.sin el * Real.sin az, Real.cos el]

/-- Definitional unfolding of `dirVec`. -/
theorem dirVec_def (az el : ℝ) :
    dirVec az el =
      WithLp.toLp 2 ![Real.sin el * Real.cos az, Real.sin el * Real.sin az, Real.cos el] :=
  rfl

/-- Coordinate projection `0` of `dirVec`. -/
@[simp, grind =]
theorem dirVec_apply_zero (az el : ℝ) :
    dirVec az el 0 = Real.sin el * Real.cos az := rfl

/-- Coordinate projection `1` of `dirVec`. -/
@[simp, grind =]
theorem dirVec_apply_one (az el : ℝ) :
    dirVec az el 1 = Real.sin el * Real.sin az := rfl

/-- Coordinate projection `2` of `dirVec`. -/
@[simp, grind =]
theorem dirVec_apply_two (az el : ℝ) :
    dirVec az el 2 = Real.cos el := rfl

/-- Squared Euclidean norm of `dirVec az el` equals `1`. -/
theorem norm_sq_dirVec (az el : ℝ) : ‖dirVec az el‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    dirVec_apply_zero, dirVec_apply_one, dirVec_apply_two]
  calc (Real.sin el * Real.cos az) ^ 2 + (Real.sin el * Real.sin az) ^ 2 + Real.cos el ^ 2
      = Real.sin el ^ 2 * (Real.cos az ^ 2 + Real.sin az ^ 2) + Real.cos el ^ 2 := by ring
    _ = Real.sin el ^ 2 * 1 + Real.cos el ^ 2 := by rw [Real.cos_sq_add_sin_sq]
    _ = 1 := by rw [mul_one, Real.sin_sq_add_cos_sq]

/-- `dirVec az el` has unit Euclidean norm. -/
@[simp]
theorem norm_dirVec (az el : ℝ) : ‖dirVec az el‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_dirVec, one_pow])

/-- Self dot product of `dirVec az el` equals `1`. -/
@[simp]
theorem dotProduct_dirVec_self (az el : ℝ) :
    (dirVec az el).ofLp ⬝ᵥ (dirVec az el).ofLp = 1 := by
  have h := norm_sq_dirVec az el
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa [dotProduct, Fin.sum_univ_three, sq] using h

/-- `dirVec` is `2π`-periodic in azimuth. -/
theorem dirVec_az_add_two_pi (az el : ℝ) :
    dirVec (az + 2 * Real.pi) el = dirVec az el := by
  ext i
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Azimuth angle `atan2(d₁, d₀)` extracted from a 3D direction vector `d`. -/
noncomputable def vecAz (d : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arctan2 (d 1) (d 0)

/-- Definitional unfolding of `vecAz`. -/
theorem vecAz_def (d : EuclideanSpace ℝ (Fin 3)) :
    vecAz d = Real.arctan2 (d 1) (d 0) := rfl

/-- Elevation angle `arccos(d₂)` extracted from a 3D direction vector `d`. -/
noncomputable def vecEl (d : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arccos (d 2)

/-- Definitional unfolding of `vecEl`. -/
theorem vecEl_def (d : EuclideanSpace ℝ (Fin 3)) :
    vecEl d = Real.arccos (d 2) := rfl

/-- Extracted azimuth lies in `(-π, π]`. -/
theorem vecAz_mem_Ioc (d : EuclideanSpace ℝ (Fin 3)) :
    vecAz d ∈ Set.Ioc (-Real.pi) Real.pi :=
  Real.arctan2_mem_Ioc _ _

/-- Extracted elevation lies in `[0, π]`. -/
theorem vecEl_mem_Icc (d : EuclideanSpace ℝ (Fin 3)) :
    vecEl d ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

private lemma norm_sq_eq_coords (d : EuclideanSpace ℝ (Fin 3)) :
    ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

/-- Exact spherical reconstruction: for every unit vector `d` (`‖d‖ = 1`),
`dirVec (vecAz d) (vecEl d) = d` (including at the poles `d₂ = ±1`). -/
theorem dirVec_vecAz_vecEl {d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ = 1) :
    dirVec (vecAz d) (vecEl d) = d := by
  have hsq : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1 := by
    rw [← norm_sq_eq_coords d, hd, one_pow]
  have hxy : Real.sqrt (d 0 ^ 2 + d 1 ^ 2) = Real.sin (vecEl d) := by
    rw [vecEl_def, Real.sin_arccos]
    congr 1
    linarith
  have hd2_le : |d 2| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
  have hd2_bounds := abs_le.mp hd2_le
  ext i
  fin_cases i
  · change Real.sin (vecEl d) * Real.cos (vecAz d) = d 0
    rw [← hxy, vecAz_def, Real.norm_mul_cos_arctan2]
  · change Real.sin (vecEl d) * Real.sin (vecAz d) = d 1
    rw [← hxy, vecAz_def, Real.norm_mul_sin_arctan2]
  · change Real.cos (vecEl d) = d 2
    rw [vecEl_def, Real.cos_arccos hd2_bounds.1 hd2_bounds.2]

/-- Elevation recovery on `dirVec` when `el ∈ [0, π]`. -/
theorem vecEl_dirVec {az el : ℝ} (hel0 : 0 ≤ el) (helpi : el ≤ Real.pi) :
    vecEl (dirVec az el) = el := by
  rw [vecEl_def, dirVec_apply_two, Real.arccos_cos hel0 helpi]

/-- Azimuth recovery on `dirVec` when `el ∈ (0, π)` and `az ∈ (-π, π]`. -/
theorem vecAz_dirVec {az el : ℝ} (hel : el ∈ Set.Ioo 0 Real.pi)
    (haz : az ∈ Set.Ioc (-Real.pi) Real.pi) :
    vecAz (dirVec az el) = az := by
  have hsin : 0 < Real.sin el := Real.sin_pos_of_mem_Ioo hel
  rw [vecAz_def, dirVec_apply_one, dirVec_apply_zero, Real.arctan2_mul_sin_cos hsin haz]

end DirectionVectors

/-! ### 3. Arrival Directions, Departure Directions, Angles, and Time of Arrival -/

section GeometricObservables

/-- Normalized unit vector along `v`, returning `0` if `v = 0`. -/
noncomputable def unitNormalize (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖v‖⁻¹ • v

/-- Definitional unfolding of `unitNormalize`. -/
theorem unitNormalize_def (v : EuclideanSpace ℝ (Fin 3)) :
    unitNormalize v = ‖v‖⁻¹ • v := rfl

/-- If `v ≠ 0`, then `unitNormalize v` has Euclidean norm `1`. -/
theorem norm_unitNormalize {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ‖unitNormalize v‖ = 1 := by
  rw [unitNormalize_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- `unitNormalize (-v) = -unitNormalize v`. -/
@[simp]
theorem unitNormalize_neg (v : EuclideanSpace ℝ (Fin 3)) :
    unitNormalize (-v) = -unitNormalize v := by
  simp [unitNormalize_def, smul_neg]

/-- Endpoint (BS for `m = 0`, `m'`-th IP for `m = m'.succ`) seen by the UE along path `m`. -/
def pathArrivalTarget {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) : EuclideanSpace ℝ (Fin 3) :=
  Fin.cases pBS pIP m

@[simp]
theorem pathArrivalTarget_zero {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) :
    pathArrivalTarget pBS pIP 0 = pBS := rfl

@[simp]
theorem pathArrivalTarget_succ {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin M) :
    pathArrivalTarget pBS pIP m.succ = pIP m := rfl

/-- Endpoint (UE for `m = 0`, `m'`-th IP for `m = m'.succ`) seen by the BS along path `m`. -/
def pathDepartureTarget {M : ℕ} (pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) : EuclideanSpace ℝ (Fin 3) :=
  Fin.cases pUE pIP m

@[simp]
theorem pathDepartureTarget_zero {M : ℕ} (pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) :
    pathDepartureTarget pUE pIP 0 = pUE := rfl

@[simp]
theorem pathDepartureTarget_succ {M : ℕ} (pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin M) :
    pathDepartureTarget pUE pIP m.succ = pIP m := rfl

/-- Arrival direction `d_{A,m}` in the UE local coordinate frame (`RUEᵀ * (q - pUE) / ‖q - pUE‖`).
For `m = 0` (LoS), `q = pBS`; for `m = m'.succ` (NLoS), `q = pIP m'`. -/
noncomputable def arrivalDir {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) : EuclideanSpace ℝ (Fin 3) :=
  actSO3 RUE⁻¹ (unitNormalize (pathArrivalTarget pBS pIP m - pUE))

/-- Definitional unfolding of `arrivalDir`. -/
theorem arrivalDir_def {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) :
    arrivalDir pBS pUE RUE pIP m =
      actSO3 RUE⁻¹ (unitNormalize (pathArrivalTarget pBS pIP m - pUE)) :=
  rfl

/-- LoS (`m = 0`) arrival direction formula. -/
@[simp]
theorem arrivalDir_zero {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) :
    arrivalDir pBS pUE RUE pIP 0 = actSO3 RUE⁻¹ (unitNormalize (pBS - pUE)) := rfl

/-- NLoS (`m = m'.succ`) arrival direction formula. -/
@[simp]
theorem arrivalDir_succ {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin M) :
    arrivalDir pBS pUE RUE pIP m.succ = actSO3 RUE⁻¹ (unitNormalize (pIP m - pUE)) := rfl

/-- Departure direction `d_{D,m}` in the BS local coordinate frame (`RBSᵀ * (q - pBS) / ‖q - pBS‖`).
For `m = 0` (LoS), `q = pUE`; for `m = m'.succ` (NLoS), `q = pIP m'`. -/
noncomputable def departureDir {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) : EuclideanSpace ℝ (Fin 3) :=
  actSO3 RBS⁻¹ (unitNormalize (pathDepartureTarget pUE pIP m - pBS))

/-- Definitional unfolding of `departureDir`. -/
theorem departureDir_def {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) :
    departureDir pBS pUE RBS pIP m =
      actSO3 RBS⁻¹ (unitNormalize (pathDepartureTarget pUE pIP m - pBS)) :=
  rfl

/-- LoS (`m = 0`) departure direction formula. -/
@[simp]
theorem departureDir_zero {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) :
    departureDir pBS pUE RBS pIP 0 = actSO3 RBS⁻¹ (unitNormalize (pUE - pBS)) := rfl

/-- NLoS (`m = m'.succ`) departure direction formula. -/
@[simp]
theorem departureDir_succ {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin M) :
    departureDir pBS pUE RBS pIP m.succ = actSO3 RBS⁻¹ (unitNormalize (pIP m - pBS)) := rfl

/-- `arrivalDir` has unit norm whenever `pathArrivalTarget pBS pIP m ≠ pUE`. -/
theorem norm_arrivalDir {M : ℕ} {pBS pUE : EuclideanSpace ℝ (Fin 3)}
    {RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {pIP : Fin M → EuclideanSpace ℝ (Fin 3)}
    {m : Fin (M + 1)} (hne : pathArrivalTarget pBS pIP m ≠ pUE) :
    ‖arrivalDir pBS pUE RUE pIP m‖ = 1 := by
  rw [arrivalDir_def, norm_actSO3, norm_unitNormalize (sub_ne_zero.mpr hne)]

/-- `departureDir` has unit norm whenever `pathDepartureTarget pUE pIP m ≠ pBS`. -/
theorem norm_departureDir {M : ℕ} {pBS pUE : EuclideanSpace ℝ (Fin 3)}
    {RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {pIP : Fin M → EuclideanSpace ℝ (Fin 3)}
    {m : Fin (M + 1)} (hne : pathDepartureTarget pUE pIP m ≠ pBS) :
    ‖departureDir pBS pUE RBS pIP m‖ = 1 := by
  rw [departureDir_def, norm_actSO3, norm_unitNormalize (sub_ne_zero.mpr hne)]

/-- **LoS opposite-direction condition**: `RBS * d_{D,0} = -RUE * d_{A,0}` whenever `pUE ≠ pBS`. -/
theorem los_direction_condition {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) :
    actSO3 RBS (departureDir pBS pUE RBS pIP 0) =
      -actSO3 RUE (arrivalDir pBS pUE RUE pIP 0) := by
  rw [departureDir_zero, arrivalDir_zero, actSO3_actSO3_inv, actSO3_actSO3_inv,
    ← neg_sub pUE pBS, unitNormalize_neg, neg_neg]

/-- Azimuth angle of arrival `θ_{A,m}^{(az)}`. -/
noncomputable def aoaAz {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) : ℝ :=
  vecAz (arrivalDir pBS pUE RUE pIP m)

/-- Elevation angle of arrival `θ_{A,m}^{(el)}`. -/
noncomputable def aoaEl {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) : ℝ :=
  vecEl (arrivalDir pBS pUE RUE pIP m)

/-- Azimuth angle of departure `θ_{D,m}^{(az)}`. -/
noncomputable def aodAz {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) : ℝ :=
  vecAz (departureDir pBS pUE RBS pIP m)

/-- Elevation angle of departure `θ_{D,m}^{(el)}`. -/
noncomputable def aodEl {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) : ℝ :=
  vecEl (departureDir pBS pUE RBS pIP m)

theorem aoaAz_def {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) :
    aoaAz pBS pUE RUE pIP m = vecAz (arrivalDir pBS pUE RUE pIP m) := rfl

theorem aoaEl_def {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) :
    aoaEl pBS pUE RUE pIP m = vecEl (arrivalDir pBS pUE RUE pIP m) := rfl

theorem aodAz_def {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) :
    aodAz pBS pUE RBS pIP m = vecAz (departureDir pBS pUE RBS pIP m) := rfl

theorem aodEl_def {M : ℕ} (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (m : Fin (M + 1)) :
    aodEl pBS pUE RBS pIP m = vecEl (departureDir pBS pUE RBS pIP m) := rfl

/-- Direction reconstruction for AoA: `dirVec (aoaAz ...) (aoaEl ...) = arrivalDir ...`. -/
theorem dirVec_aoa {M : ℕ} {pBS pUE : EuclideanSpace ℝ (Fin 3)}
    {RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {pIP : Fin M → EuclideanSpace ℝ (Fin 3)}
    {m : Fin (M + 1)} (hne : pathArrivalTarget pBS pIP m ≠ pUE) :
    dirVec (aoaAz pBS pUE RUE pIP m) (aoaEl pBS pUE RUE pIP m) =
      arrivalDir pBS pUE RUE pIP m :=
  dirVec_vecAz_vecEl (norm_arrivalDir hne)

/-- Direction reconstruction for AoD: `dirVec (aodAz ...) (aodEl ...) = departureDir ...`. -/
theorem dirVec_aod {M : ℕ} {pBS pUE : EuclideanSpace ℝ (Fin 3)}
    {RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {pIP : Fin M → EuclideanSpace ℝ (Fin 3)}
    {m : Fin (M + 1)} (hne : pathDepartureTarget pUE pIP m ≠ pBS) :
    dirVec (aodAz pBS pUE RBS pIP m) (aodEl pBS pUE RBS pIP m) =
      departureDir pBS pUE RBS pIP m :=
  dirVec_vecAz_vecEl (norm_departureDir hne)

/-- Time of arrival `τ_m` for LoS (`m = 0`) and single-bounce NLoS (`m = m'.succ`) paths,
with propagation speed `c` and clock bias `b`. -/
noncomputable def toa {M : ℕ} (c : ℝ) (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) (m : Fin (M + 1)) : ℝ :=
  Fin.cases (‖pUE - pBS‖) (fun j ↦ ‖pIP j - pBS‖ + ‖pUE - pIP j‖) m / c + b

/-- Definitional unfolding of `toa`. -/
theorem toa_def {M : ℕ} (c : ℝ) (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) (m : Fin (M + 1)) :
    toa c pBS pUE pIP b m =
      Fin.cases (‖pUE - pBS‖) (fun j ↦ ‖pIP j - pBS‖ + ‖pUE - pIP j‖) m / c + b :=
  rfl

/-- LoS time of arrival `τ₀ = ‖pUE - pBS‖ / c + b`. -/
@[simp]
theorem toa_zero {M : ℕ} (c : ℝ) (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) :
    toa c pBS pUE pIP b 0 = ‖pUE - pBS‖ / c + b := rfl

/-- NLoS time of arrival `τ_m = (‖p_m - pBS‖ + ‖pUE - p_m‖) / c + b`. -/
@[simp]
theorem toa_succ {M : ℕ} (c : ℝ) (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) (m : Fin M) :
    toa c pBS pUE pIP b m.succ = (‖pIP m - pBS‖ + ‖pUE - pIP m‖) / c + b := rfl

/-- Triangle inequality for NLoS vs LoS path times of arrival when `c > 0`. -/
theorem toa_zero_le_toa_succ {M : ℕ} {c : ℝ} (hc : 0 < c)
    (pBS pUE : EuclideanSpace ℝ (Fin 3)) (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ)
    (m : Fin M) :
    toa c pBS pUE pIP b 0 ≤ toa c pBS pUE pIP b m.succ := by
  rw [toa_zero, toa_succ]
  have htri : ‖pUE - pBS‖ ≤ ‖pIP m - pBS‖ + ‖pUE - pIP m‖ := by
    have heq : pUE - pBS = (pUE - pIP m) + (pIP m - pBS) := by abel
    calc ‖pUE - pBS‖
        = ‖(pUE - pIP m) + (pIP m - pBS)‖ := by rw [heq]
      _ ≤ ‖pUE - pIP m‖ + ‖pIP m - pBS‖ := norm_add_le _ _
      _ = ‖pIP m - pBS‖ + ‖pUE - pIP m‖ := add_comm _ _
  gcongr

end GeometricObservables

/-! ### 4. MIMO-OFDM Signal Model, Euler Parametrization, and Path Loss -/

section SignalAndSetup

/-- Array steering vector `a(θ)` at carrier wavelength `wavelength` for element positions
`delta : Matrix (Fin 3) (Fin N) ℝ` and direction `(az, el)`. -/
noncomputable def arrayResponse {N : ℕ} (wavelength : ℝ) (delta : Matrix (Fin 3) (Fin N) ℝ)
    (az el : ℝ) (n : Fin N) : ℂ :=
  Complex.exp
    (Complex.I * (2 * (Real.pi : ℂ) / (wavelength : ℂ)) *
      ((∑ i : Fin 3, delta i n * dirVec az el i : ℝ) : ℂ))

/-- Definitional unfolding of `arrayResponse`. -/
theorem arrayResponse_def {N : ℕ} (wavelength : ℝ) (delta : Matrix (Fin 3) (Fin N) ℝ)
    (az el : ℝ) (n : Fin N) :
    arrayResponse wavelength delta az el n =
      Complex.exp
        (Complex.I * (2 * (Real.pi : ℂ) / (wavelength : ℂ)) *
          ((∑ i : Fin 3, delta i n * dirVec az el i : ℝ) : ℂ)) :=
  rfl

/-- Every entry of the array steering vector has unit complex modulus. -/
@[simp]
theorem norm_arrayResponse {N : ℕ} (wavelength : ℝ) (delta : Matrix (Fin 3) (Fin N) ℝ)
    (az el : ℝ) (n : Fin N) :
    ‖arrayResponse wavelength delta az el n‖ = 1 := by
  rw [arrayResponse_def]
  have hre :
      (Complex.I * (2 * (Real.pi : ℂ) / (wavelength : ℂ)) *
        ((∑ i : Fin 3, delta i n * dirVec az el i : ℝ) : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [Complex.norm_exp, hre, Real.exp_zero]

/-- Rank-1 MIMO channel matrix `H_m = h_m * a_UE(θ_{A,m}) * a_BS(θ_{D,m})ᵀ`. -/
noncomputable def pathChannelMatrix {NUE NBS : ℕ} (wavelength : ℝ)
    (deltaUE : Matrix (Fin 3) (Fin NUE) ℝ) (deltaBS : Matrix (Fin 3) (Fin NBS) ℝ)
    (h : ℂ) (azA elA azD elD : ℝ) : Matrix (Fin NUE) (Fin NBS) ℂ :=
  h • Matrix.vecMulVec (arrayResponse wavelength deltaUE azA elA)
    (arrayResponse wavelength deltaBS azD elD)

/-- Definitional unfolding of `pathChannelMatrix`. -/
theorem pathChannelMatrix_def {NUE NBS : ℕ} (wavelength : ℝ)
    (deltaUE : Matrix (Fin 3) (Fin NUE) ℝ) (deltaBS : Matrix (Fin 3) (Fin NBS) ℝ)
    (h : ℂ) (azA elA azD elD : ℝ) :
    pathChannelMatrix wavelength deltaUE deltaBS h azA elA azD elD =
      h • Matrix.vecMulVec (arrayResponse wavelength deltaUE azA elA)
        (arrayResponse wavelength deltaBS azD elD) :=
  rfl

/-- Noise-free received OFDM symbol `ỹ_{k,n}` over subcarrier `n` and symbol `k`. -/
noncomputable def noiselessSignal {NUE NBS M K Nf : ℕ} (wavelength deltaF : ℝ)
    (deltaUE : Matrix (Fin 3) (Fin NUE) ℝ) (deltaBS : Matrix (Fin 3) (Fin NBS) ℝ)
    (w : Fin K → Fin NUE → ℂ) (f : Fin K → Fin NBS → ℂ) (x : Fin K → Fin Nf → ℂ)
    (h : Fin (M + 1) → ℂ) (thetaA thetaD : Fin (M + 1) → ℝ × ℝ) (tau : Fin (M + 1) → ℝ)
    (k : Fin K) (n : Fin Nf) : ℂ :=
  ∑ m : Fin (M + 1),
    (star (w k) ⬝ᵥ
      ((pathChannelMatrix wavelength deltaUE deltaBS (h m) (thetaA m).1 (thetaA m).2
        (thetaD m).1 (thetaD m).2) *ᵥ f k)) *
      x k n * Complex.exp (-Complex.I * 2 * (Real.pi : ℂ) * ((n : ℝ) : ℂ) *
        (deltaF : ℂ) * (tau m : ℂ))

/-- Definitional unfolding of `noiselessSignal`. -/
theorem noiselessSignal_def {NUE NBS M K Nf : ℕ} (wavelength deltaF : ℝ)
    (deltaUE : Matrix (Fin 3) (Fin NUE) ℝ) (deltaBS : Matrix (Fin 3) (Fin NBS) ℝ)
    (w : Fin K → Fin NUE → ℂ) (f : Fin K → Fin NBS → ℂ) (x : Fin K → Fin Nf → ℂ)
    (h : Fin (M + 1) → ℂ) (thetaA thetaD : Fin (M + 1) → ℝ × ℝ) (tau : Fin (M + 1) → ℝ)
    (k : Fin K) (n : Fin Nf) :
    noiselessSignal wavelength deltaF deltaUE deltaBS w f x h thetaA thetaD tau k n =
      ∑ m : Fin (M + 1),
        (star (w k) ⬝ᵥ
          ((pathChannelMatrix wavelength deltaUE deltaBS (h m) (thetaA m).1 (thetaA m).2
            (thetaD m).1 (thetaD m).2) *ᵥ f k)) *
          x k n * Complex.exp (-Complex.I * 2 * (Real.pi : ℂ) * ((n : ℝ) : ℂ) *
            (deltaF : ℂ) * (tau m : ℂ)) :=
  rfl

/-- Received pilot symbol `y_{k,n} = ỹ_{k,n} + w_kᴴ n_{k,n}` including AWGN term. -/
noncomputable def receivedSignal {NUE NBS M K Nf : ℕ} (wavelength deltaF : ℝ)
    (deltaUE : Matrix (Fin 3) (Fin NUE) ℝ) (deltaBS : Matrix (Fin 3) (Fin NBS) ℝ)
    (w : Fin K → Fin NUE → ℂ) (f : Fin K → Fin NBS → ℂ) (x : Fin K → Fin Nf → ℂ)
    (h : Fin (M + 1) → ℂ) (thetaA thetaD : Fin (M + 1) → ℝ × ℝ) (tau : Fin (M + 1) → ℝ)
    (noise : Fin K → Fin Nf → Fin NUE → ℂ) (k : Fin K) (n : Fin Nf) : ℂ :=
  noiselessSignal wavelength deltaF deltaUE deltaBS w f x h thetaA thetaD tau k n +
    star (w k) ⬝ᵥ noise k n

/-- Factored form of each path contribution `(w_kᴴ a_UE) (a_BSᵀ f_k)`. -/
theorem noiselessSignal_eq_factored {NUE NBS M K Nf : ℕ} (wavelength deltaF : ℝ)
    (deltaUE : Matrix (Fin 3) (Fin NUE) ℝ) (deltaBS : Matrix (Fin 3) (Fin NBS) ℝ)
    (w : Fin K → Fin NUE → ℂ) (f : Fin K → Fin NBS → ℂ) (x : Fin K → Fin Nf → ℂ)
    (h : Fin (M + 1) → ℂ) (thetaA thetaD : Fin (M + 1) → ℝ × ℝ) (tau : Fin (M + 1) → ℝ)
    (k : Fin K) (n : Fin Nf) :
    noiselessSignal wavelength deltaF deltaUE deltaBS w f x h thetaA thetaD tau k n =
      ∑ m : Fin (M + 1),
        h m *
          (star (w k) ⬝ᵥ arrayResponse wavelength deltaUE (thetaA m).1 (thetaA m).2) *
          (arrayResponse wavelength deltaBS (thetaD m).1 (thetaD m).2 ⬝ᵥ f k) *
          x k n * Complex.exp (-Complex.I * 2 * (Real.pi : ℂ) * ((n : ℝ) : ℂ) *
            (deltaF : ℂ) * (tau m : ℂ)) := by
  rw [noiselessSignal_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pathChannelMatrix_def]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hvv :
      star (w k) ⬝ᵥ (Matrix.vecMulVec (arrayResponse wavelength deltaUE (thetaA m).1 (thetaA m).2)
        (arrayResponse wavelength deltaBS (thetaD m).1 (thetaD m).2) *ᵥ f k) =
      (star (w k) ⬝ᵥ arrayResponse wavelength deltaUE (thetaA m).1 (thetaA m).2) *
        (arrayResponse wavelength deltaBS (thetaD m).1 (thetaD m).2 ⬝ᵥ f k) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul,
      mul_assoc, mul_left_comm]
    exact Finset.sum_comm
  rw [hvv]
  ring

/-- `Z`–`Y`–`X` Euler-angle rotation matrix `R_z(α) R_y(β) R_x(γ)` in `SO(3)`. -/
noncomputable def eulerRotation (α β γ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Dynamics.rotMatZ α, Dynamics.rotMatZ_mem_specialOrthogonalGroup α⟩ *
    ⟨Dynamics.rotMatY β, Dynamics.rotMatY_mem_specialOrthogonalGroup β⟩ *
    ⟨Dynamics.rotMatX γ, Dynamics.rotMatX_mem_specialOrthogonalGroup γ⟩

/-- Definitional unfolding of `eulerRotation`. -/
theorem eulerRotation_coe (α β γ : ℝ) :
    (eulerRotation α β γ : Matrix (Fin 3) (Fin 3) ℝ) =
      Dynamics.rotMatZ α * Dynamics.rotMatY β * Dynamics.rotMatX γ :=
  rfl

/-- Free-space path-loss and cosine radiation-pattern channel gain squared `|h_m|²`. -/
noncomputable def channelGainSq {M : ℕ} (wavelength : ℝ) (gammaRef : Fin M → ℝ)
    (pBS pUE : EuclideanSpace ℝ (Fin 3)) (RBS RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) : ℝ :=
  Fin.cases
    (wavelength ^ 2 * Real.cos (aoaEl pBS pUE RUE pIP 0) ^ 2 *
      Real.cos (aodEl pBS pUE RBS pIP 0) ^ 2 /
      ((4 * Real.pi) ^ 2 * ‖pBS - pUE‖ ^ 2))
    (fun j ↦ wavelength ^ 2 * gammaRef j *
      Real.cos (aoaEl pBS pUE RUE pIP j.succ) ^ 2 *
      Real.cos (aodEl pBS pUE RBS pIP j.succ) ^ 2 /
      ((4 * Real.pi) ^ 2 * (‖pBS - pIP j‖ + ‖pUE - pIP j‖) ^ 2))
    m

/-- Non-negativity of `channelGainSq` whenever reflection coefficients `gammaRef j ≥ 0`. -/
theorem channelGainSq_nonneg {M : ℕ} (wavelength : ℝ) {gammaRef : Fin M → ℝ}
    (hγ : ∀ j, 0 ≤ gammaRef j) (pBS pUE : EuclideanSpace ℝ (Fin 3))
    (RBS RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) :
    0 ≤ channelGainSq wavelength gammaRef pBS pUE RBS RUE pIP m := by
  induction m using Fin.cases with
  | zero =>
      dsimp [channelGainSq]
      positivity
  | succ j =>
      dsimp [channelGainSq]
      have hj := hγ j
      positivity

end SignalAndSetup

end Papers.arxiv_2204_05189
