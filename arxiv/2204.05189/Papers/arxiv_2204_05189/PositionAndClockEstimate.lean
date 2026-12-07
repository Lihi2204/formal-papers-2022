module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Nazari, Gonzalo Seco-Granados,
   Pontus Johannisson, Henk Wymeersch, "MmWave 6D Radio Localization with a Snapshot Observation
   from a Single BS", arXiv:2204.05189 (v2), https://arxiv.org/abs/2204.05189. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05189.GeometryModel
public import Papers.arxiv_2204_05189.HalfLineDistance
public import Papers.arxiv_2204_05189.LikelihoodAndManifold
public import Papers.arxiv_2204_05189.RotationEstimate

/-!
# Step 2 Position Scaling, Step 3 Clock Bias, and End-to-End 6D Localization

Formalizes Section IV-B (Step 2 position estimation via skew-line closest points and TDoA
least-squares scaling, Eqs. (20)–(24)), Section IV-C (Step 3 clock bias estimation, Eq. (25)),
and end-to-end exact 6D noiseless reconstruction together with maximum-likelihood global
optimality from Mohammad A. Nazari, Gonzalo Seco-Granados, Pontus Johannisson, and Henk
Wymeersch, *MmWave 6D Radio Localization with a Snapshot Observation from a Single BS*
(`arXiv:2204.05189v2`), proved in Lean with standard Lean axioms.

## Main declarations

* `scaledIPEstimate`, `auxDepartureDist`, `auxDepartureDir`, `scaledIPEstimate_eq_add_smul`:
  skew-line closest-point incidence estimate `p_m(1)`, auxiliary distance `ρ'_m`, and auxiliary
  departure direction `d'_{D,m}` (Eqs. (20)–(21)).
* `scaledUEPos`, `scaledIPPos`, `tdoaDiff`, `modelTdoaDiff`, `betaCoeff`,
  `modelTdoaDiff_eq_mul_betaCoeff`, `betaCoeff_nonneg`, `betaCoeff_pos_of_not_collinear`:
  `ρ₀`-scaled UE/IP positions, TDoA differences `Δ_m` and `Δ̃_m(ρ₀) = ρ₀ β_m`, non-negativity
  of `β_m` via the triangle inequality, and strict positivity off the BS–UE segment (Eqs.
  (22)–(23)).
* `rho0Estimate`, `isLeast_rho0Estimate`, `rho0Estimate_nonneg`, `estUEPos`, `estIPPos`:
  closed-form least-squares LoS range estimator `ρ̂₀ = (βᵀ Δ) / (βᵀ β)`, unique global
  optimality, non-negativity under `0 ≤ βᵀ Δ` (and when all `Δ_m ≥ 0`), and final position
  estimates `p̂_UE, p̂_m` (Eq. (24)).
* `estNoBiasToa`, `estNoBiasToa_zero_eq`, `biasEstimate`, `isLeast_biasEstimate`:
  unbiased ToA prediction `τ̂_m(ρ̂₀)` and closed-form clock bias estimator `b̂`, uniquely
  minimizing `‖τ - τ̂(ρ̂₀) - b' 1_{M+1}‖²` (Eq. (25)).
* `negLogLikelihood_noiseless_isLeast`, `jointMeasurementLikelihood_noiseless_isGreatest`,
  `endToEnd_noiseless_6d_recovery_and_ml_optimal`: exact noiseless 6D recovery of
  `(R_UE, p_UE, p_IP, b)` and global ML / NLL optimality.

## Source correspondence

* `main.tex` (,
  Eqs. (20)–(25)).
-/

@[expose] public section

namespace Papers.arxiv_2204_05189

open scoped Real Matrix InnerProductSpace

noncomputable section

/-! ### 1. Step 2: Skew-Line Incidence Estimates and Scaled Positions (Eqs. 20–22) -/

section Step2AuxiliaryEstimates

/-- Auxiliary scaled incidence point estimate `p_m(1)` in the `r = 1` frame via the
least-squares closest point to the departure and arrival lines (Eq. (20), `main.tex:717`). -/
def scaledIPEstimate {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : Fin M) :
    EuclideanSpace ℝ (Fin 3) :=
  skewLinesClosestPoint pBS (scaledUENormOne pBS RBS dD0)
    (actSO3 RBS (dD m)) (actSO3 RUEHat (dA m))

/-- Definitional unfolding of `scaledIPEstimate`. -/
theorem scaledIPEstimate_def {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : Fin M) :
    scaledIPEstimate pBS RBS dD0 dD dA RUEHat m =
      skewLinesClosestPoint pBS (scaledUENormOne pBS RBS dD0)
        (actSO3 RBS (dD m)) (actSO3 RUEHat (dA m)) :=
  rfl

/-- Auxiliary departure distance `ρ'_m = ‖p_m(1) - p_BS‖` in the `r = 1` frame (Eq. (21b),
`main.tex:728`). -/
def auxDepartureDist {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : Fin M) : ℝ :=
  ‖scaledIPEstimate pBS RBS dD0 dD dA RUEHat m - pBS‖

/-- Definitional unfolding of `auxDepartureDist`. -/
theorem auxDepartureDist_def {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : Fin M) :
    auxDepartureDist pBS RBS dD0 dD dA RUEHat m =
      ‖scaledIPEstimate pBS RBS dD0 dD dA RUEHat m - pBS‖ :=
  rfl

/-- Non-negativity of `auxDepartureDist`. -/
theorem auxDepartureDist_nonneg {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : Fin M) :
    0 ≤ auxDepartureDist pBS RBS dD0 dD dA RUEHat m :=
  norm_nonneg _

/-- Auxiliary departure direction `d'_{D,m}` in the BS local frame towards `p_m(1)`
(Eq. (21a), `main.tex:727`). -/
def auxDepartureDir {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : Fin M) :
    EuclideanSpace ℝ (Fin 3) :=
  actSO3 RBS⁻¹ (unitNormalize (scaledIPEstimate pBS RBS dD0 dD dA RUEHat m - pBS))

/-- Definitional unfolding of `auxDepartureDir`. -/
theorem auxDepartureDir_def {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : Fin M) :
    auxDepartureDir pBS RBS dD0 dD dA RUEHat m =
      actSO3 RBS⁻¹ (unitNormalize (scaledIPEstimate pBS RBS dD0 dD dA RUEHat m - pBS)) :=
  rfl

/-- `auxDepartureDir` has unit norm whenever `scaledIPEstimate ... m ≠ pBS`. -/
theorem norm_auxDepartureDir {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {m : Fin M}
    (hne : scaledIPEstimate pBS RBS dD0 dD dA RUEHat m ≠ pBS) :
    ‖auxDepartureDir pBS RBS dD0 dD dA RUEHat m‖ = 1 := by
  rw [auxDepartureDir_def, norm_actSO3, norm_unitNormalize (sub_ne_zero.mpr hne)]

/-- Fundamental scaling identity: `ρ'_m • d'_{D,m} = R_BS⁻¹ (p_m(1) - p_BS)`, holding even in
the degenerate case `p_m(1) = p_BS`. -/
theorem auxDepartureDist_smul_auxDepartureDir {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : Fin M) :
    auxDepartureDist pBS RBS dD0 dD dA RUEHat m •
        auxDepartureDir pBS RBS dD0 dD dA RUEHat m =
      actSO3 RBS⁻¹ (scaledIPEstimate pBS RBS dD0 dD dA RUEHat m - pBS) := by
  rw [auxDepartureDist_def, auxDepartureDir_def, unitNormalize_def, ← actSO3_smul, smul_smul]
  set v := scaledIPEstimate pBS RBS dD0 dD dA RUEHat m - pBS
  by_cases hv : v = 0
  · simp [hv]
  · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]

/-- Polar decomposition of `p_m(1)` along `d'_{D,m}` (`main.tex:731`):
`p_m(1) = p_BS + ρ'_m • R_BS d'_{D,m}` (valid for all `p_m(1)`, including `p_m(1) = p_BS`). -/
theorem scaledIPEstimate_eq_add_smul {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : Fin M) :
    scaledIPEstimate pBS RBS dD0 dD dA RUEHat m =
      pBS + auxDepartureDist pBS RBS dD0 dD dA RUEHat m •
        actSO3 RBS (auxDepartureDir pBS RBS dD0 dD dA RUEHat m) := by
  rw [← actSO3_smul, auxDepartureDist_smul_auxDepartureDir, actSO3_actSO3_inv, add_sub_cancel]

/-- Scaled UE position `p_UE(ρ₀) = p_BS + ρ₀ R_BS d_{D,0}` (Eq. (22b), `main.tex:739`). -/
def scaledUEPos (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (rho0 : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  pBS + rho0 • actSO3 RBS dD0

/-- Definitional unfolding of `scaledUEPos`. -/
theorem scaledUEPos_def (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (rho0 : ℝ) :
    scaledUEPos pBS RBS dD0 rho0 = pBS + rho0 • actSO3 RBS dD0 :=
  rfl

/-- At `ρ₀ = 1`, `scaledUEPos` coincides with `scaledUENormOne`. -/
@[simp]
theorem scaledUEPos_one (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3)) :
    scaledUEPos pBS RBS dD0 1 = scaledUENormOne pBS RBS dD0 := by
  simp [scaledUEPos_def, scaledUENormOne_def]

/-- Scaled incidence point position `p_m(ρ₀) = p_BS + (ρ₀ ρ'_m) R_BS d'_{D,m}` (Eq. (22a),
`main.tex:738`). -/
def scaledIPPos {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (rho0 : ℝ) (m : Fin M) :
    EuclideanSpace ℝ (Fin 3) :=
  pBS + (rho0 * auxDepartureDist pBS RBS dD0 dD dA RUEHat m) •
    actSO3 RBS (auxDepartureDir pBS RBS dD0 dD dA RUEHat m)

/-- Definitional unfolding of `scaledIPPos`. -/
theorem scaledIPPos_def {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (rho0 : ℝ) (m : Fin M) :
    scaledIPPos pBS RBS dD0 dD dA RUEHat rho0 m =
      pBS + (rho0 * auxDepartureDist pBS RBS dD0 dD dA RUEHat m) •
        actSO3 RBS (auxDepartureDir pBS RBS dD0 dD dA RUEHat m) :=
  rfl

/-- Direct scaling representation `p_m(ρ₀) = p_BS + ρ₀ • (p_m(1) - p_BS)`. -/
theorem scaledIPPos_eq {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (rho0 : ℝ) (m : Fin M) :
    scaledIPPos pBS RBS dD0 dD dA RUEHat rho0 m =
      pBS + rho0 • (scaledIPEstimate pBS RBS dD0 dD dA RUEHat m - pBS) := by
  rw [scaledIPPos_def, mul_smul, ← actSO3_smul, auxDepartureDist_smul_auxDepartureDir,
    actSO3_actSO3_inv]

end Step2AuxiliaryEstimates

/-! ### 2. Step 2: TDoA Least Squares and LoS Distance Estimation (Eqs. 23–24) -/

section Step2RangeEstimation

/-- Observed TDoA range difference `Δ_m = c (τ_m - τ₀)` for NLoS path `m` (`main.tex:773`). -/
def tdoaDiff {M : ℕ} (c : ℝ) (tau : Fin (M + 1) → ℝ) (m : Fin M) : ℝ :=
  c * (tau m.succ - tau 0)

/-- Definitional unfolding of `tdoaDiff`. -/
theorem tdoaDiff_def {M : ℕ} (c : ℝ) (tau : Fin (M + 1) → ℝ) (m : Fin M) :
    tdoaDiff c tau m = c * (tau m.succ - tau 0) :=
  rfl

/-- `tdoaDiff` is non-negative when `0 ≤ c` and `tau 0 ≤ tau m.succ`. -/
theorem tdoaDiff_nonneg {M : ℕ} {c : ℝ} (hc : 0 ≤ c) {tau : Fin (M + 1) → ℝ}
    {m : Fin M} (hle : tau 0 ≤ tau m.succ) :
    0 ≤ tdoaDiff c tau m :=
  mul_nonneg hc (sub_nonneg.mpr hle)

/-- Exact noiseless TDoA range difference
`c (τ_m - τ₀) = ‖p_m - p_BS‖ + ‖p_UE - p_m‖ - ‖p_UE - p_BS‖` for `c ≠ 0`. -/
theorem tdoaDiff_toa {M : ℕ} {c : ℝ} (hc : c ≠ 0)
    (pBS pUE : EuclideanSpace ℝ (Fin 3)) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (b : ℝ) (m : Fin M) :
    tdoaDiff c (toa c pBS pUE pIP b) m =
      ‖pIP m - pBS‖ + ‖pUE - pIP m‖ - ‖pUE - pBS‖ := by
  rw [tdoaDiff_def, toa_succ, toa_zero]
  field_simp [hc]
  ring

/-- Non-negativity of noiseless `tdoaDiff` whenever `0 ≤ c`. -/
theorem tdoaDiff_toa_nonneg {M : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (pBS pUE : EuclideanSpace ℝ (Fin 3)) (pIP : Fin M → EuclideanSpace ℝ (Fin 3))
    (b : ℝ) (m : Fin M) :
    0 ≤ tdoaDiff c (toa c pBS pUE pIP b) m := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [tdoaDiff_def]
  · exact tdoaDiff_nonneg hc_pos.le (toa_zero_le_toa_succ hc_pos pBS pUE pIP b m)

/-- Modeled TDoA range difference `Δ̃_m(ρ₀) = ‖p_m(ρ₀) - p_BS‖ + ‖p_UE(ρ₀) - p_m(ρ₀)‖ - ρ₀`
(Eq. (23a), `main.tex:775`). -/
def modelTdoaDiff {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (rho0 : ℝ) (m : Fin M) : ℝ :=
  ‖scaledIPPos pBS RBS dD0 dD dA RUEHat rho0 m - pBS‖ +
    ‖scaledUEPos pBS RBS dD0 rho0 - scaledIPPos pBS RBS dD0 dD dA RUEHat rho0 m‖ - rho0

/-- Definitional unfolding of `modelTdoaDiff`. -/
theorem modelTdoaDiff_def {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (rho0 : ℝ) (m : Fin M) :
    modelTdoaDiff pBS RBS dD0 dD dA RUEHat rho0 m =
      ‖scaledIPPos pBS RBS dD0 dD dA RUEHat rho0 m - pBS‖ +
        ‖scaledUEPos pBS RBS dD0 rho0 - scaledIPPos pBS RBS dD0 dD dA RUEHat rho0 m‖ -
        rho0 :=
  rfl

/-- Linear TDoA coefficient `β_m = ρ'_m + ‖d_{D,0} - ρ'_m d'_{D,m}‖ - 1` (`main.tex:782`). -/
def betaCoeff {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : Fin M) : ℝ :=
  auxDepartureDist pBS RBS dD0 dD dA RUEHat m +
    ‖dD0 - auxDepartureDist pBS RBS dD0 dD dA RUEHat m •
      auxDepartureDir pBS RBS dD0 dD dA RUEHat m‖ - 1

/-- Definitional unfolding of `betaCoeff`. -/
theorem betaCoeff_def {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : Fin M) :
    betaCoeff pBS RBS dD0 dD dA RUEHat m =
      auxDepartureDist pBS RBS dD0 dD dA RUEHat m +
        ‖dD0 - auxDepartureDist pBS RBS dD0 dD dA RUEHat m •
          auxDepartureDir pBS RBS dD0 dD dA RUEHat m‖ - 1 :=
  rfl

/-- Global-frame norm representation of `betaCoeff`:
`β_m = ‖p_m(1) - p_BS‖ + ‖R_BS d_{D,0} - (p_m(1) - p_BS)‖ - 1`. -/
theorem betaCoeff_eq_norm_sub {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : Fin M) :
    betaCoeff pBS RBS dD0 dD dA RUEHat m =
      ‖scaledIPEstimate pBS RBS dD0 dD dA RUEHat m - pBS‖ +
        ‖actSO3 RBS dD0 - (scaledIPEstimate pBS RBS dD0 dD dA RUEHat m - pBS)‖ - 1 := by
  rw [betaCoeff_def, auxDepartureDist_smul_auxDepartureDir, auxDepartureDist_def]
  have hnorm :
      ‖dD0 - actSO3 RBS⁻¹ (scaledIPEstimate pBS RBS dD0 dD dA RUEHat m - pBS)‖ =
        ‖actSO3 RBS dD0 - (scaledIPEstimate pBS RBS dD0 dD dA RUEHat m - pBS)‖ := by
    rw [← norm_actSO3 RBS, actSO3_sub, actSO3_actSO3_inv]
  rw [hnorm]

/-- Factorization `Δ̃_m(ρ₀) = ρ₀ β_m` for all `0 ≤ ρ₀` (Eq. (23b), `main.tex:776`). -/
theorem modelTdoaDiff_eq_mul_betaCoeff {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {rho0 : ℝ} (hrho : 0 ≤ rho0)
    (m : Fin M) :
    modelTdoaDiff pBS RBS dD0 dD dA RUEHat rho0 m =
      rho0 * betaCoeff pBS RBS dD0 dD dA RUEHat m := by
  rw [modelTdoaDiff_def, betaCoeff_eq_norm_sub, scaledIPPos_eq, scaledUEPos_def,
    add_sub_cancel_left]
  have hdiff :
      (pBS + rho0 • actSO3 RBS dD0) -
          (pBS + rho0 • (scaledIPEstimate pBS RBS dD0 dD dA RUEHat m - pBS)) =
        rho0 • (actSO3 RBS dD0 - (scaledIPEstimate pBS RBS dD0 dD dA RUEHat m - pBS)) := by
    module
  rw [hdiff, norm_smul, norm_smul, Real.norm_of_nonneg hrho]
  ring

/-- **Step 2 triangle inequality (`main.tex:782`)**: `0 ≤ β_m` whenever `‖d_{D,0}‖ = 1`. -/
theorem betaCoeff_nonneg {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {dD0 : EuclideanSpace ℝ (Fin 3)}
    (hdD0 : ‖dD0‖ = 1) (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : Fin M) :
    0 ≤ betaCoeff pBS RBS dD0 dD dA RUEHat m := by
  rw [betaCoeff_eq_norm_sub, sub_nonneg]
  set v := scaledIPEstimate pBS RBS dD0 dD dA RUEHat m - pBS
  set u := actSO3 RBS dD0
  have hu : ‖u‖ = 1 := by simp [u, hdD0]
  calc (1 : ℝ) = ‖u‖ := hu.symm
    _ = ‖v + (u - v)‖ := by simp
    _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le v (u - v)

/-- Exact characterization of `β_m = 0`: for `‖d_{D,0}‖ = 1`, `β_m = 0` iff `p_m(1)` lies on the
closed line segment `{p_BS + t • R_BS d_{D,0} | 0 ≤ t ≤ 1}`. -/
theorem betaCoeff_eq_zero_iff {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {dD0 : EuclideanSpace ℝ (Fin 3)}
    (hdD0 : ‖dD0‖ = 1) (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : Fin M) :
    betaCoeff pBS RBS dD0 dD dA RUEHat m = 0 ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1,
        scaledIPEstimate pBS RBS dD0 dD dA RUEHat m = pBS + t • actSO3 RBS dD0 := by
  set p := scaledIPEstimate pBS RBS dD0 dD dA RUEHat m
  set v := p - pBS
  set u := actSO3 RBS dD0
  have hu : ‖u‖ = 1 := by simp [u, hdD0]
  rw [betaCoeff_eq_norm_sub]
  constructor
  · intro h0
    have hsum : ‖v‖ + ‖u - v‖ = 1 := by linarith
    have hle1 : ‖v‖ ≤ 1 := by linarith [norm_nonneg (u - v)]
    have huv : ‖u - v‖ = 1 - ‖v‖ := by linarith
    have hsq1 : ‖u - v‖ ^ 2 = (1 - ‖v‖) ^ 2 := by rw [huv]
    have hsq2 : ‖u - v‖ ^ 2 = 1 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, hu, one_pow]
    have hinner : ⟪v, u⟫_ℝ = ‖v‖ := by
      rw [real_inner_comm]; linarith
    have hdiff_sq : ‖v - ‖v‖ • u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (norm_nonneg v), hu, mul_one,
        inner_smul_right, hinner]
      ring
    have hv_eq : v = ‖v‖ • u := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    refine ⟨‖v‖, ⟨norm_nonneg v, hle1⟩, ?_⟩
    rw [← hv_eq, add_sub_cancel]
  · rintro ⟨t, ht, hp_eq⟩
    have hv_eq : v = t • u := by simp [v, hp_eq]
    have huv_eq : u - t • u = (1 - t) • u := by module
    change ‖v‖ + ‖u - v‖ - 1 = 0
    rw [hv_eq, huv_eq, norm_smul, norm_smul, hu, mul_one, mul_one,
      Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    ring

/-- Strict positivity of `β_m` whenever `p_m(1)` is not on the closed segment between `p_BS` and
`p_UE(1)`. -/
theorem betaCoeff_pos_of_not_on_segment {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {dD0 : EuclideanSpace ℝ (Fin 3)}
    (hdD0 : ‖dD0‖ = 1) (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {m : Fin M}
    (hnot : ¬∃ t ∈ Set.Icc (0 : ℝ) 1,
      scaledIPEstimate pBS RBS dD0 dD dA RUEHat m = pBS + t • actSO3 RBS dD0) :
    0 < betaCoeff pBS RBS dD0 dD dA RUEHat m :=
  lt_of_le_of_ne (betaCoeff_nonneg pBS RBS hdD0 dD dA RUEHat m)
    (Ne.symm (mt (betaCoeff_eq_zero_iff pBS RBS hdD0 dD dA RUEHat m).mp hnot))

/-- Strict positivity of `β_m` whenever `p_m(1) - p_BS` is not collinear with `R_BS d_{D,0}`. -/
theorem betaCoeff_pos_of_not_collinear {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {dD0 : EuclideanSpace ℝ (Fin 3)}
    (hdD0 : ‖dD0‖ = 1) (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {m : Fin M}
    (hcr : crossVec (actSO3 RBS dD0) (scaledIPEstimate pBS RBS dD0 dD dA RUEHat m - pBS) ≠ 0) :
    0 < betaCoeff pBS RBS dD0 dD dA RUEHat m := by
  refine betaCoeff_pos_of_not_on_segment pBS RBS hdD0 dD dA RUEHat ?_
  rintro ⟨t, _, hseg⟩
  apply hcr
  have hsub : scaledIPEstimate pBS RBS dD0 dD dA RUEHat m - pBS = t • actSO3 RBS dD0 := by
    rw [hseg, add_sub_cancel_left]
  rw [hsub]
  ext i
  change (crossProduct (actSO3 RBS dD0).ofLp (t • (actSO3 RBS dD0).ofLp)) i = 0
  rw [map_smul, Pi.smul_apply, cross_self, Pi.zero_apply, smul_zero]

/-- Closed-form least-squares LoS distance estimate `ρ̂₀ = (βᵀ Δ) / (βᵀ β)` (Eq. (24),
`main.tex:782`). -/
def rho0Estimate {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (c : ℝ) (tau : Fin (M + 1) → ℝ) : ℝ :=
  (∑ m : Fin M, betaCoeff pBS RBS dD0 dD dA RUEHat m * tdoaDiff c tau m) /
    (∑ m : Fin M, betaCoeff pBS RBS dD0 dD dA RUEHat m ^ 2)

/-- Definitional unfolding of `rho0Estimate`. -/
theorem rho0Estimate_def {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (c : ℝ) (tau : Fin (M + 1) → ℝ) :
    rho0Estimate pBS RBS dD0 dD dA RUEHat c tau =
      (∑ m : Fin M, betaCoeff pBS RBS dD0 dD dA RUEHat m * tdoaDiff c tau m) /
        (∑ m : Fin M, betaCoeff pBS RBS dD0 dD dA RUEHat m ^ 2) :=
  rfl

private theorem sum_sq_sub_mul_eq {ι : Type*} [Fintype ι] (b d : ι → ℝ)
    (hb : ∑ i : ι, b i ^ 2 ≠ 0) (x : ℝ) :
    let xHat := (∑ i : ι, b i * d i) / (∑ i : ι, b i ^ 2)
    ∑ i : ι, (d i - x * b i) ^ 2 =
      ∑ i : ι, (d i - xHat * b i) ^ 2 + (∑ i : ι, b i ^ 2) * (x - xHat) ^ 2 := by
  intro xHat
  have horth : ∑ i : ι, (d i - xHat * b i) * b i = 0 := by
    calc ∑ i : ι, (d i - xHat * b i) * b i
        = ∑ i : ι, (b i * d i - xHat * b i ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = (∑ i : ι, b i * d i) - xHat * (∑ i : ι, b i ^ 2) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 0 := by dsimp [xHat]; rw [div_mul_cancel₀ _ hb, sub_self]
  calc ∑ i : ι, (d i - x * b i) ^ 2
      = ∑ i : ι, ((d i - xHat * b i) ^ 2 - 2 * (x - xHat) * ((d i - xHat * b i) * b i) +
          (x - xHat) ^ 2 * b i ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    _ = (∑ i : ι, (d i - xHat * b i) ^ 2) -
          2 * (x - xHat) * (∑ i : ι, (d i - xHat * b i) * b i) +
          (x - xHat) ^ 2 * (∑ i : ι, b i ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ i : ι, (d i - xHat * b i) ^ 2 + (∑ i : ι, b i ^ 2) * (x - xHat) ^ 2 := by
          rw [horth, mul_zero, sub_zero, mul_comm ((x - xHat) ^ 2)]

/-- Completion of squares for the Step 2 TDoA least-squares objective around `ρ̂₀`. -/
theorem sum_sq_tdoaDiff_sub_mul_betaCoeff_eq {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : ℝ) (tau : Fin (M + 1) → ℝ)
    (hbeta : ∑ m : Fin M, betaCoeff pBS RBS dD0 dD dA RUEHat m ^ 2 ≠ 0) (rho : ℝ) :
    ∑ m : Fin M, (tdoaDiff c tau m - rho * betaCoeff pBS RBS dD0 dD dA RUEHat m) ^ 2 =
      ∑ m : Fin M,
        (tdoaDiff c tau m -
          rho0Estimate pBS RBS dD0 dD dA RUEHat c tau *
            betaCoeff pBS RBS dD0 dD dA RUEHat m) ^ 2 +
        (∑ m : Fin M, betaCoeff pBS RBS dD0 dD dA RUEHat m ^ 2) *
          (rho - rho0Estimate pBS RBS dD0 dD dA RUEHat c tau) ^ 2 :=
  sum_sq_sub_mul_eq (betaCoeff pBS RBS dD0 dD dA RUEHat) (tdoaDiff c tau) hbeta rho

/-- **Step 2 global optimality and uniqueness (`main.tex:780–782`)**: whenever `βᵀ β ≠ 0`,
`ρ̂₀` is the unique global minimizer of `ρ ↦ ∑ m, (Δ_m - ρ β_m)²` over `ρ : ℝ`. -/
theorem isLeast_rho0Estimate {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : ℝ) (tau : Fin (M + 1) → ℝ)
    (hbeta : ∑ m : Fin M, betaCoeff pBS RBS dD0 dD dA RUEHat m ^ 2 ≠ 0) :
    IsLeast
        {r : ℝ | ∃ rho : ℝ,
          r = ∑ m : Fin M, (tdoaDiff c tau m - rho * betaCoeff pBS RBS dD0 dD dA RUEHat m) ^ 2}
        (∑ m : Fin M,
          (tdoaDiff c tau m -
            rho0Estimate pBS RBS dD0 dD dA RUEHat c tau *
              betaCoeff pBS RBS dD0 dD dA RUEHat m) ^ 2) ∧
      ∀ rho : ℝ,
        ∑ m : Fin M, (tdoaDiff c tau m - rho * betaCoeff pBS RBS dD0 dD dA RUEHat m) ^ 2 =
          ∑ m : Fin M,
            (tdoaDiff c tau m -
              rho0Estimate pBS RBS dD0 dD dA RUEHat c tau *
                betaCoeff pBS RBS dD0 dD dA RUEHat m) ^ 2 →
          rho = rho0Estimate pBS RBS dD0 dD dA RUEHat c tau := by
  have hsum_pos : 0 < ∑ m : Fin M, betaCoeff pBS RBS dD0 dD dA RUEHat m ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hbeta.symm
  refine ⟨⟨⟨rho0Estimate pBS RBS dD0 dD dA RUEHat c tau, rfl⟩, ?_⟩, ?_⟩
  · rintro r ⟨rho, rfl⟩
    rw [sum_sq_tdoaDiff_sub_mul_betaCoeff_eq pBS RBS dD0 dD dA RUEHat c tau hbeta rho]
    exact le_add_of_nonneg_right (mul_nonneg hsum_pos.le (sq_nonneg _))
  · intro rho heq
    rw [sum_sq_tdoaDiff_sub_mul_betaCoeff_eq pBS RBS dD0 dD dA RUEHat c tau hbeta rho] at heq
    have hmul : (∑ m : Fin M, betaCoeff pBS RBS dD0 dD dA RUEHat m ^ 2) *
        (rho - rho0Estimate pBS RBS dD0 dD dA RUEHat c tau) ^ 2 = 0 := by linarith
    have hsq : (rho - rho0Estimate pBS RBS dD0 dD dA RUEHat c tau) ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hbeta
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Over `{rho : ℝ | 0 ≤ rho}`, when `0 ≤ ρ̂₀` and `βᵀ β ≠ 0`, `ρ̂₀` uniquely minimizes the
physical TDoA residual `∑ m, (Δ_m - Δ̃_m(ρ))²`. -/
theorem isLeast_rho0Estimate_modelTdoaDiff {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : ℝ) (tau : Fin (M + 1) → ℝ)
    (hbeta : ∑ m : Fin M, betaCoeff pBS RBS dD0 dD dA RUEHat m ^ 2 ≠ 0)
    (hrho_nonneg : 0 ≤ rho0Estimate pBS RBS dD0 dD dA RUEHat c tau) :
    IsLeast
        {r : ℝ | ∃ rho : ℝ, 0 ≤ rho ∧
          r = ∑ m : Fin M, (tdoaDiff c tau m - modelTdoaDiff pBS RBS dD0 dD dA RUEHat rho m) ^ 2}
        (∑ m : Fin M,
          (tdoaDiff c tau m -
            modelTdoaDiff pBS RBS dD0 dD dA RUEHat
              (rho0Estimate pBS RBS dD0 dD dA RUEHat c tau) m) ^ 2) ∧
      ∀ rho : ℝ, 0 ≤ rho →
        ∑ m : Fin M, (tdoaDiff c tau m - modelTdoaDiff pBS RBS dD0 dD dA RUEHat rho m) ^ 2 =
          ∑ m : Fin M,
            (tdoaDiff c tau m -
              modelTdoaDiff pBS RBS dD0 dD dA RUEHat
                (rho0Estimate pBS RBS dD0 dD dA RUEHat c tau) m) ^ 2 →
          rho = rho0Estimate pBS RBS dD0 dD dA RUEHat c tau := by
  have hmain := isLeast_rho0Estimate pBS RBS dD0 dD dA RUEHat c tau hbeta
  have hcongr : ∀ {rho : ℝ}, 0 ≤ rho →
      ∑ m : Fin M, (tdoaDiff c tau m - modelTdoaDiff pBS RBS dD0 dD dA RUEHat rho m) ^ 2 =
        ∑ m : Fin M, (tdoaDiff c tau m - rho * betaCoeff pBS RBS dD0 dD dA RUEHat m) ^ 2 :=
    fun h ↦ Finset.sum_congr rfl fun m _ ↦ by
      rw [modelTdoaDiff_eq_mul_betaCoeff pBS RBS dD0 dD dA RUEHat h m]
  rw [hcongr hrho_nonneg]
  refine ⟨⟨⟨rho0Estimate pBS RBS dD0 dD dA RUEHat c tau, hrho_nonneg, (hcongr hrho_nonneg).symm⟩,
    ?_⟩, ?_⟩
  · rintro r ⟨rho, hrho, rfl⟩
    rw [hcongr hrho]
    exact hmain.1.2 ⟨rho, rfl⟩
  · intro rho hrho heq
    rw [hcongr hrho] at heq
    exact hmain.2 rho heq

/-- Non-negativity of `ρ̂₀` whenever `0 ≤ βᵀ Δ`. -/
theorem rho0Estimate_nonneg {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : ℝ) (tau : Fin (M + 1) → ℝ)
    (hnum : 0 ≤ ∑ m : Fin M, betaCoeff pBS RBS dD0 dD dA RUEHat m * tdoaDiff c tau m) :
    0 ≤ rho0Estimate pBS RBS dD0 dD dA RUEHat c tau :=
  div_nonneg hnum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Non-negativity of `ρ̂₀` whenever `‖d_{D,0}‖ = 1` and all observed TDoA differences are
non-negative (`∀ m, 0 ≤ Δ_m`, as holds in the noiseless regime). -/
theorem rho0Estimate_nonneg_of_forall_nonneg {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {dD0 : EuclideanSpace ℝ (Fin 3)}
    (hdD0 : ‖dD0‖ = 1) (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : ℝ) {tau : Fin (M + 1) → ℝ}
    (hΔ : ∀ m : Fin M, 0 ≤ tdoaDiff c tau m) :
    0 ≤ rho0Estimate pBS RBS dD0 dD dA RUEHat c tau :=
  rho0Estimate_nonneg pBS RBS dD0 dD dA RUEHat c tau <|
    Finset.sum_nonneg fun m _ ↦
      mul_nonneg (betaCoeff_nonneg pBS RBS hdD0 dD dA RUEHat m) (hΔ m)

/-- Note on `main.tex:782`: `β_m ≥ 0` alone does not prevent `ρ̂₀ < 0` if noise yields
`βᵀ Δ < 0` with `βᵀ β ≠ 0`. -/
theorem rho0Estimate_neg_of_sum_neg {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : ℝ) (tau : Fin (M + 1) → ℝ)
    (hbeta : ∑ m : Fin M, betaCoeff pBS RBS dD0 dD dA RUEHat m ^ 2 ≠ 0)
    (hnum : ∑ m : Fin M, betaCoeff pBS RBS dD0 dD dA RUEHat m * tdoaDiff c tau m < 0) :
    rho0Estimate pBS RBS dD0 dD dA RUEHat c tau < 0 :=
  div_neg_of_neg_of_pos hnum
    (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hbeta.symm)

/-- Step 2 UE position estimate `p̂_UE = p_UE(ρ̂₀)` (`main.tex:782`). -/
def estUEPos {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : ℝ) (tau : Fin (M + 1) → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  scaledUEPos pBS RBS dD0 (rho0Estimate pBS RBS dD0 dD dA RUEHat c tau)

/-- Definitional unfolding of `estUEPos`. -/
theorem estUEPos_def {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : ℝ) (tau : Fin (M + 1) → ℝ) :
    estUEPos pBS RBS dD0 dD dA RUEHat c tau =
      scaledUEPos pBS RBS dD0 (rho0Estimate pBS RBS dD0 dD dA RUEHat c tau) :=
  rfl

/-- Step 2 NLoS incidence point estimate `p̂_m = p_m(ρ̂₀)` (`main.tex:782`). -/
def estIPPos {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : ℝ) (tau : Fin (M + 1) → ℝ)
    (m : Fin M) : EuclideanSpace ℝ (Fin 3) :=
  scaledIPPos pBS RBS dD0 dD dA RUEHat (rho0Estimate pBS RBS dD0 dD dA RUEHat c tau) m

/-- Definitional unfolding of `estIPPos`. -/
theorem estIPPos_def {M : ℕ} (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (dD0 : EuclideanSpace ℝ (Fin 3))
    (dD dA : Fin M → EuclideanSpace ℝ (Fin 3))
    (RUEHat : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : ℝ) (tau : Fin (M + 1) → ℝ)
    (m : Fin M) :
    estIPPos pBS RBS dD0 dD dA RUEHat c tau m =
      scaledIPPos pBS RBS dD0 dD dA RUEHat (rho0Estimate pBS RBS dD0 dD dA RUEHat c tau) m :=
  rfl

end Step2RangeEstimation

/-! ### 3. Step 3: Clock Bias Estimation (Eq. 25) -/

section Step3ClockBiasEstimation

/-- Bias-free predicted ToA `τ̂_m(ρ̂₀)` from estimated positions (`main.tex:811–815`). -/
def estNoBiasToa {M : ℕ} (c : ℝ) (pBS pUEHat : EuclideanSpace ℝ (Fin 3))
    (pIPHat : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) : ℝ :=
  toa c pBS pUEHat pIPHat 0 m

/-- Definitional unfolding of `estNoBiasToa`. -/
theorem estNoBiasToa_def {M : ℕ} (c : ℝ) (pBS pUEHat : EuclideanSpace ℝ (Fin 3))
    (pIPHat : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin (M + 1)) :
    estNoBiasToa c pBS pUEHat pIPHat m = toa c pBS pUEHat pIPHat 0 m :=
  rfl

/-- LoS formula `τ̂₀(ρ̂₀) = ‖p̂_UE - p_BS‖ / c`. -/
@[simp]
theorem estNoBiasToa_zero {M : ℕ} (c : ℝ) (pBS pUEHat : EuclideanSpace ℝ (Fin 3))
    (pIPHat : Fin M → EuclideanSpace ℝ (Fin 3)) :
    estNoBiasToa c pBS pUEHat pIPHat 0 = ‖pUEHat - pBS‖ / c := by
  simp [estNoBiasToa_def]

/-- NLoS formula `τ̂_m(ρ̂₀) = (‖p̂_m - p_BS‖ + ‖p̂_UE - p̂_m‖) / c`. -/
@[simp]
theorem estNoBiasToa_succ {M : ℕ} (c : ℝ) (pBS pUEHat : EuclideanSpace ℝ (Fin 3))
    (pIPHat : Fin M → EuclideanSpace ℝ (Fin 3)) (m : Fin M) :
    estNoBiasToa c pBS pUEHat pIPHat m.succ =
      (‖pIPHat m - pBS‖ + ‖pUEHat - pIPHat m‖) / c := by
  simp [estNoBiasToa_def]

/-- Exact LoS equality `τ̂₀(ρ₀) = ρ₀ / c` (`main.tex:812`) when `p̂_UE = p_UE(ρ₀)`, `0 ≤ ρ₀`,
and `‖d_{D,0}‖ = 1`. -/
theorem estNoBiasToa_zero_eq {M : ℕ} (c : ℝ) (pBS pUEHat : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {dD0 : EuclideanSpace ℝ (Fin 3)}
    (hdD0 : ‖dD0‖ = 1) {rho0 : ℝ} (hrho : 0 ≤ rho0)
    (hpUE : pUEHat = scaledUEPos pBS RBS dD0 rho0)
    (pIPHat : Fin M → EuclideanSpace ℝ (Fin 3)) :
    estNoBiasToa c pBS pUEHat pIPHat 0 = rho0 / c := by
  rw [estNoBiasToa_zero, hpUE, scaledUEPos_def, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hrho, norm_actSO3, hdD0, mul_one]

/-- Closed-form Step 3 clock bias estimator `b̂ = 1ᵀ(τ - τ̂(ρ̂₀)) / (M + 1)`
(`main.tex:817`). -/
def biasEstimate {M : ℕ} (c : ℝ) (pBS pUEHat : EuclideanSpace ℝ (Fin 3))
    (pIPHat : Fin M → EuclideanSpace ℝ (Fin 3)) (tau : Fin (M + 1) → ℝ) : ℝ :=
  (∑ m : Fin (M + 1), (tau m - estNoBiasToa c pBS pUEHat pIPHat m)) / ((M + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `biasEstimate`. -/
theorem biasEstimate_def {M : ℕ} (c : ℝ) (pBS pUEHat : EuclideanSpace ℝ (Fin 3))
    (pIPHat : Fin M → EuclideanSpace ℝ (Fin 3)) (tau : Fin (M + 1) → ℝ) :
    biasEstimate c pBS pUEHat pIPHat tau =
      (∑ m : Fin (M + 1), (tau m - estNoBiasToa c pBS pUEHat pIPHat m)) / ((M + 1 : ℕ) : ℝ) :=
  rfl

/-- Completion of squares for the Step 3 clock-bias residual `‖τ - τ̂(ρ̂₀) - b' 1_{M+1}‖²` around
`b̂`. -/
theorem sum_sq_sub_bias_eq {M : ℕ} (c : ℝ) (pBS pUEHat : EuclideanSpace ℝ (Fin 3))
    (pIPHat : Fin M → EuclideanSpace ℝ (Fin 3)) (tau : Fin (M + 1) → ℝ) (b' : ℝ) :
    ∑ m : Fin (M + 1), (tau m - estNoBiasToa c pBS pUEHat pIPHat m - b') ^ 2 =
      ∑ m : Fin (M + 1),
          (tau m - estNoBiasToa c pBS pUEHat pIPHat m -
            biasEstimate c pBS pUEHat pIPHat tau) ^ 2 +
        ((M + 1 : ℕ) : ℝ) * (b' - biasEstimate c pBS pUEHat pIPHat tau) ^ 2 := by
  have h1 : (∑ _ : Fin (M + 1), (1 : ℝ) ^ 2) = ((M + 1 : ℕ) : ℝ) := by simp
  have h1_ne : (∑ _ : Fin (M + 1), (1 : ℝ) ^ 2) ≠ 0 := by
    rw [h1]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  have hsum := sum_sq_sub_mul_eq (fun _ : Fin (M + 1) ↦ (1 : ℝ))
    (fun m ↦ tau m - estNoBiasToa c pBS pUEHat pIPHat m) h1_ne b'
  simpa [biasEstimate_def, h1] using hsum

/-- **Step 3 global optimality and uniqueness**: `biasEstimate` is the unique global minimizer of
`b' ↦ ∑ m, (τ_m - τ̂_m(ρ̂₀) - b')²` over `b' : ℝ` (matching `b̂ = 1ᵀ(τ - τ̂)/(M+1)`). -/
theorem isLeast_biasEstimate {M : ℕ} (c : ℝ) (pBS pUEHat : EuclideanSpace ℝ (Fin 3))
    (pIPHat : Fin M → EuclideanSpace ℝ (Fin 3)) (tau : Fin (M + 1) → ℝ) :
    IsLeast
        {r : ℝ | ∃ b' : ℝ,
          r = ∑ m : Fin (M + 1), (tau m - estNoBiasToa c pBS pUEHat pIPHat m - b') ^ 2}
        (∑ m : Fin (M + 1),
          (tau m - estNoBiasToa c pBS pUEHat pIPHat m -
            biasEstimate c pBS pUEHat pIPHat tau) ^ 2) ∧
      ∀ b' : ℝ,
        ∑ m : Fin (M + 1), (tau m - estNoBiasToa c pBS pUEHat pIPHat m - b') ^ 2 =
          ∑ m : Fin (M + 1),
            (tau m - estNoBiasToa c pBS pUEHat pIPHat m -
              biasEstimate c pBS pUEHat pIPHat tau) ^ 2 →
          b' = biasEstimate c pBS pUEHat pIPHat tau := by
  have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
  refine ⟨⟨⟨biasEstimate c pBS pUEHat pIPHat tau, rfl⟩, ?_⟩, ?_⟩
  · rintro r ⟨b', rfl⟩
    rw [sum_sq_sub_bias_eq c pBS pUEHat pIPHat tau b']
    exact le_add_of_nonneg_right (mul_nonneg hpos.le (sq_nonneg _))
  · intro b' heq
    rw [sum_sq_sub_bias_eq c pBS pUEHat pIPHat tau b'] at heq
    have hmul : ((M + 1 : ℕ) : ℝ) * (b' - biasEstimate c pBS pUEHat pIPHat tau) ^ 2 = 0 := by
      linarith
    have hsq : (b' - biasEstimate c pBS pUEHat pIPHat tau) ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hpos.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Note on Eq. (25) (`main.tex:807`): the literal `+ b' 1_{M+1}` sign in
`∑ m, (τ_m - τ̂_m(ρ̂₀) + b')²` is uniquely minimized at `-biasEstimate` rather than
`+biasEstimate`. -/
theorem isLeast_biasEstimate_literal_add {M : ℕ} (c : ℝ) (pBS pUEHat : EuclideanSpace ℝ (Fin 3))
    (pIPHat : Fin M → EuclideanSpace ℝ (Fin 3)) (tau : Fin (M + 1) → ℝ) :
    IsLeast
        {r : ℝ | ∃ b' : ℝ,
          r = ∑ m : Fin (M + 1), (tau m - estNoBiasToa c pBS pUEHat pIPHat m + b') ^ 2}
        (∑ m : Fin (M + 1),
          (tau m - estNoBiasToa c pBS pUEHat pIPHat m +
            (-biasEstimate c pBS pUEHat pIPHat tau)) ^ 2) ∧
      ∀ b' : ℝ,
        ∑ m : Fin (M + 1), (tau m - estNoBiasToa c pBS pUEHat pIPHat m + b') ^ 2 =
          ∑ m : Fin (M + 1),
            (tau m - estNoBiasToa c pBS pUEHat pIPHat m +
              (-biasEstimate c pBS pUEHat pIPHat tau)) ^ 2 →
          b' = -biasEstimate c pBS pUEHat pIPHat tau := by
  have h := isLeast_biasEstimate c pBS pUEHat pIPHat tau
  refine ⟨⟨⟨-biasEstimate c pBS pUEHat pIPHat tau, rfl⟩, ?_⟩, ?_⟩
  · rintro r ⟨b', rfl⟩
    simp_rw [← sub_eq_add_neg, ← sub_neg_eq_add]
    exact h.1.2 ⟨-b', rfl⟩
  · intro b' heq
    simp_rw [← sub_eq_add_neg, ← sub_neg_eq_add] at heq
    have hneg : -b' = biasEstimate c pBS pUEHat pIPHat tau := h.2 (-b') heq
    linarith

end Step3ClockBiasEstimation

/-! ### 4. End-to-End Exact Noiseless 6D Reconstruction and ML Global Optimality -/

section EndToEndNoiselessML

/-- Non-collinearity `crossVec (pUE - pBS) (q - pBS) ≠ 0` implies `pUE ≠ pBS`, `q ≠ pBS`, and
`q ≠ pUE`. -/
theorem ne_of_crossVec_sub_ne_zero {pBS pUE q : EuclideanSpace ℝ (Fin 3)}
    (hcr : crossVec (pUE - pBS) (q - pBS) ≠ 0) :
    pUE ≠ pBS ∧ q ≠ pBS ∧ q ≠ pUE := by
  refine ⟨fun h ↦ hcr ?_, fun h ↦ hcr ?_, fun h ↦ hcr ?_⟩
  · rw [h, sub_self]
    ext i; simp [crossVec_apply]
  · rw [h, sub_self]
    ext i; simp [crossVec_apply]
  · rw [h, crossVec_self]

/-- Exact noiseless Step 2 auxiliary geometry at `R̂_UE = R_UE`: every `scaledIPEstimate`
recovers `scaledPos pBS 1 (pIP m) ‖pUE - pBS‖`, and every `betaCoeff` is strictly positive. -/
theorem noiseless_scaledIPEstimate_eq {M : ℕ}
    {pBS pUE : EuclideanSpace ℝ (Fin 3)} {RBS RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {pIP : Fin M → EuclideanSpace ℝ (Fin 3)} (hUE : pUE ≠ pBS)
    (hnoncoll : ∀ m : Fin M, crossVec (pUE - pBS) (pIP m - pBS) ≠ 0) (m : Fin M) :
    let dD0 := departureDir pBS pUE RBS pIP 0
    let dD := fun j : Fin M ↦ departureDir pBS pUE RBS pIP j.succ
    let dA := fun j : Fin M ↦ arrivalDir pBS pUE RUE pIP j.succ
    scaledIPEstimate pBS RBS dD0 dD dA RUE m = scaledPos pBS 1 (pIP m) ‖pUE - pBS‖ ∧
      0 < betaCoeff pBS RBS dD0 dD dA RUE m := by
  intro dD0 dD dA
  obtain ⟨_, hIP_BS, hIP_UE⟩ := ne_of_crossVec_sub_ne_zero (hnoncoll m)
  have hdD0_norm : ‖dD0‖ = 1 := norm_departureDir hUE
  have hd1_norm : ‖actSO3 RBS (dD m)‖ = 1 := by
    rw [norm_actSO3]
    exact norm_departureDir (pBS := pBS) (pUE := pUE) (RBS := RBS) (pIP := pIP)
      (m := m.succ) (by simpa using hIP_BS)
  have hd2_norm : ‖actSO3 RUE (dA m)‖ = 1 := by
    rw [norm_actSO3]
    exact norm_arrivalDir (pBS := pBS) (pUE := pUE) (RUE := RUE) (pIP := pIP)
      (m := m.succ) (by simpa using hIP_UE)
  have hd1_eq : actSO3 RBS (dD m) = ‖pIP m - pBS‖⁻¹ • (pIP m - pBS) := by
    dsimp only [dD]; rw [departureDir_succ, actSO3_actSO3_inv, unitNormalize_def]
  have hd2_eq : actSO3 RUE (dA m) = ‖pIP m - pUE‖⁻¹ • (pIP m - pUE) := by
    dsimp only [dA]; rw [arrivalDir_succ, actSO3_actSO3_inv, unitNormalize_def]
  have hcr12 : crossVec (actSO3 RBS (dD m)) (actSO3 RUE (dA m)) ≠ 0 := by
    rw [hd1_eq, hd2_eq]
    have hdiff : pIP m - pUE = (pIP m - pBS) - (pUE - pBS) := by abel
    have hcr_raw : crossVec (pIP m - pBS) (pIP m - pUE) =
        crossVec (pUE - pBS) (pIP m - pBS) := by
      rw [hdiff]
      ext i
      change (crossProduct (pIP m - pBS).ofLp ((pIP m - pBS).ofLp - (pUE - pBS).ofLp)) i =
        (crossProduct (pUE - pBS).ofLp (pIP m - pBS).ofLp) i
      rw [map_sub, Pi.sub_apply, cross_self, Pi.zero_apply, zero_sub, ← Pi.neg_apply,
        cross_anticomm]
    have hc : ‖pIP m - pBS‖⁻¹ * ‖pIP m - pUE‖⁻¹ ≠ 0 := mul_ne_zero
      (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hIP_BS)))
      (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hIP_UE)))
    have hscaled : crossVec (‖pIP m - pBS‖⁻¹ • (pIP m - pBS)) (‖pIP m - pUE‖⁻¹ • (pIP m - pUE)) =
        (‖pIP m - pBS‖⁻¹ * ‖pIP m - pUE‖⁻¹) • crossVec (pUE - pBS) (pIP m - pBS) := by
      rw [← hcr_raw]
      ext i
      change (crossProduct (‖pIP m - pBS‖⁻¹ • (pIP m - pBS).ofLp)
          (‖pIP m - pUE‖⁻¹ • (pIP m - pUE).ofLp)) i =
        (‖pIP m - pBS‖⁻¹ * ‖pIP m - pUE‖⁻¹) *
          (crossProduct (pIP m - pBS).ofLp (pIP m - pUE).ofLp) i
      simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hscaled, smul_ne_zero_iff]
    exact ⟨hc, hnoncoll m⟩
  have hrho_pos : 0 < ‖pUE - pBS‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hUE)
  obtain ⟨_, _, hint⟩ := scaledPos_one_intersect_of_intersect hrho_pos (norm_nonneg _)
    (norm_nonneg _) (eq_add_norm_smul_actSO3_departureDir_zero pBS pUE RBS pIP)
    (eq_add_norm_smul_actSO3_departureDir_succ pBS pUE RBS pIP m)
    (eq_add_norm_smul_actSO3_arrivalDir_succ pBS pUE RUE pIP m)
  obtain ⟨hq1, hq2⟩ := scaledPos_ray_invariance (r := 1) (rho0 := ‖pUE - pBS‖)
    (eq_add_norm_smul_actSO3_departureDir_succ pBS pUE RBS pIP m)
    (eq_add_norm_smul_actSO3_arrivalDir_succ pBS pUE RUE pIP m)
  rw [one_mul] at hq1 hq2
  rw [scaledPos_one_of_eq hrho_pos.ne'
    (eq_add_norm_smul_actSO3_departureDir_zero pBS pUE RBS pIP)] at hq2
  have hp_eq : scaledIPEstimate pBS RBS dD0 dD dA RUE m = scaledPos pBS 1 (pIP m) ‖pUE - pBS‖ :=
    skewLinesClosestPoint_eq_of_intersect hd1_norm hd2_norm hcr12 hq1 hq2
  refine ⟨hp_eq, betaCoeff_pos_of_not_collinear pBS RBS hdD0_norm dD dA RUE ?_⟩
  rw [hp_eq, scaledPos_def, add_sub_cancel_left]
  have hdD0_eq : actSO3 RBS dD0 = ‖pUE - pBS‖⁻¹ • (pUE - pBS) := by
    dsimp only [dD0]; rw [departureDir_zero, actSO3_actSO3_inv, unitNormalize_def]
  rw [hdD0_eq]
  have hcr_scaled :
      crossVec (‖pUE - pBS‖⁻¹ • (pUE - pBS)) ((1 / ‖pUE - pBS‖) • (pIP m - pBS)) =
        (‖pUE - pBS‖⁻¹ * (1 / ‖pUE - pBS‖)) • crossVec (pUE - pBS) (pIP m - pBS) := by
    ext i
    change (crossProduct (‖pUE - pBS‖⁻¹ • (pUE - pBS).ofLp)
        ((1 / ‖pUE - pBS‖) • (pIP m - pBS).ofLp)) i =
      (‖pUE - pBS‖⁻¹ * (1 / ‖pUE - pBS‖)) *
        (crossProduct (pUE - pBS).ofLp (pIP m - pBS).ofLp) i
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hcr_scaled, smul_ne_zero_iff]
  exact ⟨mul_ne_zero (inv_ne_zero hrho_pos.ne') (one_div_ne_zero hrho_pos.ne'), hnoncoll m⟩

/-- Exact noiseless Step 2 recovery at `R̂_UE = R_UE`: when `1 ≤ M`, `c > 0`, `pUE ≠ pBS`, and
every NLoS incidence point is non-collinear with `(pBS, pUE)`, Step 2 recovers
`ρ̂₀ = ‖pUE - pBS‖`, `p̂_UE = p_UE`, and `p̂_IP = p_IP`. -/
theorem noiseless_step2_recovery {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c)
    {pBS pUE : EuclideanSpace ℝ (Fin 3)} {RBS RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {pIP : Fin M → EuclideanSpace ℝ (Fin 3)} (b : ℝ) (hUE : pUE ≠ pBS)
    (hnoncoll : ∀ m : Fin M, crossVec (pUE - pBS) (pIP m - pBS) ≠ 0) :
    let dD0 := departureDir pBS pUE RBS pIP 0
    let dD := fun j : Fin M ↦ departureDir pBS pUE RBS pIP j.succ
    let dA := fun j : Fin M ↦ arrivalDir pBS pUE RUE pIP j.succ
    let tau := toa c pBS pUE pIP b
    rho0Estimate pBS RBS dD0 dD dA RUE c tau = ‖pUE - pBS‖ ∧
      estUEPos pBS RBS dD0 dD dA RUE c tau = pUE ∧
      estIPPos pBS RBS dD0 dD dA RUE c tau = pIP := by
  intro dD0 dD dA tau
  set rho0 := ‖pUE - pBS‖
  have hrho_pos : 0 < rho0 := norm_pos_iff.mpr (sub_ne_zero.mpr hUE)
  have hbeta_pos : ∀ m : Fin M, 0 < betaCoeff pBS RBS dD0 dD dA RUE m :=
    fun m ↦ (noiseless_scaledIPEstimate_eq (RBS := RBS) (RUE := RUE) hUE hnoncoll m).2
  have hsum_pos : 0 < ∑ m : Fin M, betaCoeff pBS RBS dD0 dD dA RUE m ^ 2 :=
    Finset.sum_pos (fun m _ ↦ sq_pos_of_pos (hbeta_pos m))
      ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have htdoa_eq : ∀ m : Fin M,
      tdoaDiff c tau m = rho0 * betaCoeff pBS RBS dD0 dD dA RUE m := by
    intro m
    have hp_eq := (noiseless_scaledIPEstimate_eq (RBS := RBS) (RUE := RUE) hUE hnoncoll m).1
    have hpUE_eq : scaledUEPos pBS RBS dD0 rho0 = pUE :=
      (eq_add_norm_smul_actSO3_departureDir_zero pBS pUE RBS pIP).symm
    have hpIP_eq : scaledIPPos pBS RBS dD0 dD dA RUE rho0 m = pIP m := by
      rw [scaledIPPos_eq, hp_eq, scaledPos_def, add_sub_cancel_left, smul_smul,
        mul_one_div_cancel hrho_pos.ne', one_smul, add_sub_cancel]
    calc tdoaDiff c tau m
        = ‖pIP m - pBS‖ + ‖pUE - pIP m‖ - rho0 := tdoaDiff_toa hc.ne' pBS pUE pIP b m
      _ = modelTdoaDiff pBS RBS dD0 dD dA RUE rho0 m := by
            rw [modelTdoaDiff_def, hpUE_eq, hpIP_eq]
      _ = rho0 * betaCoeff pBS RBS dD0 dD dA RUE m :=
            modelTdoaDiff_eq_mul_betaCoeff pBS RBS dD0 dD dA RUE hrho_pos.le m
  have hrho_est : rho0Estimate pBS RBS dD0 dD dA RUE c tau = rho0 := by
    rw [rho0Estimate_def]
    have hnum : (∑ m : Fin M, betaCoeff pBS RBS dD0 dD dA RUE m * tdoaDiff c tau m) =
        rho0 * ∑ m : Fin M, betaCoeff pBS RBS dD0 dD dA RUE m ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [htdoa_eq m]
      ring
    rw [hnum, mul_div_cancel_right₀ _ hsum_pos.ne']
  refine ⟨hrho_est, ?_, ?_⟩
  · rw [estUEPos_def, hrho_est]
    exact (eq_add_norm_smul_actSO3_departureDir_zero pBS pUE RBS pIP).symm
  · ext m i
    have hp_eq := (noiseless_scaledIPEstimate_eq (RBS := RBS) (RUE := RUE) hUE hnoncoll m).1
    have hpIP_eq : estIPPos pBS RBS dD0 dD dA RUE c tau m = pIP m := by
      rw [estIPPos_def, hrho_est, scaledIPPos_eq, hp_eq, scaledPos_def, add_sub_cancel_left,
        smul_smul, mul_one_div_cancel hrho_pos.ne', one_smul, add_sub_cancel]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hpIP_eq

/-- Exact noiseless Step 3 recovery: given the true positions `(p_UE, p_IP)` and true ToA `τ`,
`biasEstimate` recovers `b`. -/
theorem noiseless_step3_recovery {M : ℕ} (c : ℝ)
    (pBS pUE : EuclideanSpace ℝ (Fin 3)) (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) :
    biasEstimate c pBS pUE pIP (toa c pBS pUE pIP b) = b := by
  rw [biasEstimate_def]
  have hterm : ∀ m : Fin (M + 1),
      toa c pBS pUE pIP b m - estNoBiasToa c pBS pUE pIP m = b := by
    intro m
    rw [estNoBiasToa_def, toa_def, toa_def]
    ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  exact mul_div_cancel_left₀ b hne

/-- **Global optimality of the true 6D state for the negative log-likelihood (Eq. (12))**:
under noiseless measurements `(θ̂_A, θ̂_D, τ̂) = (θ_A, θ_D, τ)` and non-negative concentration
and variance weights, `(p_UE, R_UE, p_IP, b)` minimizes `negLogLikelihood` over all
`(p', R', pIP', b')`. -/
theorem negLogLikelihood_noiseless_isLeast {M : ℕ}
    {kappaAaz kappaAel kappaDaz kappaDel sigmaSq : Fin (M + 1) → ℝ}
    (hkAaz : ∀ m, 0 ≤ kappaAaz m) (hkAel : ∀ m, 0 ≤ kappaAel m)
    (hkDaz : ∀ m, 0 ≤ kappaDaz m) (hkDel : ∀ m, 0 ≤ kappaDel m)
    (hσ : ∀ m, 0 ≤ sigmaSq m)
    (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pUE : EuclideanSpace ℝ (Fin 3)) (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) :
    let azAHat := aoaAz pBS pUE RUE pIP
    let elAHat := aoaEl pBS pUE RUE pIP
    let azDHat := aodAz pBS pUE RBS pIP
    let elDHat := aodEl pBS pUE RBS pIP
    let tauHat := toa c pBS pUE pIP b
    negLogLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
        azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE RUE pIP b =
      -∑ m : Fin (M + 1), (kappaAaz m + kappaAel m) -
        ∑ m : Fin (M + 1), (kappaDaz m + kappaDel m) ∧
      IsLeast
        {r : ℝ | ∃ (p' : EuclideanSpace ℝ (Fin 3))
          (R' : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
          (pIP' : Fin M → EuclideanSpace ℝ (Fin 3)) (b' : ℝ),
          r = negLogLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
            azAHat elAHat azDHat elDHat tauHat c pBS RBS p' R' pIP' b'}
        (negLogLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
          azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE RUE pIP b) := by
  intro azAHat elAHat azDHat elDHat tauHat
  have hval :
      negLogLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
          azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE RUE pIP b =
        -∑ m : Fin (M + 1), (kappaAaz m + kappaAel m) -
          ∑ m : Fin (M + 1), (kappaDaz m + kappaDel m) := by
    rw [negLogLikelihood_def]
    simp [azAHat, elAHat, azDHat, elDHat, tauHat]
  refine ⟨hval, ⟨pUE, RUE, pIP, b, rfl⟩, ?_⟩
  rintro r ⟨p', R', pIP', b', rfl⟩
  rw [hval, negLogLikelihood_def]
  have htoa : 0 ≤ (1 / 2 : ℝ) * ∑ m : Fin (M + 1),
      (tauHat m - toa c pBS p' pIP' b' m) ^ 2 / sigmaSq m :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun m _ ↦ div_nonneg (sq_nonneg _) (hσ m))
  have haoa : ∑ m : Fin (M + 1),
      (kappaAaz m * Real.cos (azAHat m - aoaAz pBS p' R' pIP' m) +
        kappaAel m * Real.cos (elAHat m - aoaEl pBS p' R' pIP' m)) ≤
      ∑ m : Fin (M + 1), (kappaAaz m + kappaAel m) :=
    Finset.sum_le_sum fun m _ ↦ add_le_add
      (by simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one _) (hkAaz m))
      (by simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one _) (hkAel m))
  have haod : ∑ m : Fin (M + 1),
      (kappaDaz m * Real.cos (azDHat m - aodAz pBS p' RBS pIP' m) +
        kappaDel m * Real.cos (elDHat m - aodEl pBS p' RBS pIP' m)) ≤
      ∑ m : Fin (M + 1), (kappaDaz m + kappaDel m) :=
    Finset.sum_le_sum fun m _ ↦ add_le_add
      (by simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one _) (hkDaz m))
      (by simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one _) (hkDel m))
  linarith

/-- **Global ML optimality of the true 6D state (Eqs. (10), (12))**: under positive ToA
variances and non-negative Von Mises concentrations, `(p_UE, R_UE, p_IP, b)` maximizes
`jointMeasurementLikelihood` globally over all `(p', R', pIP', b')`. -/
theorem jointMeasurementLikelihood_noiseless_isGreatest {M : ℕ}
    {kappaAaz kappaAel kappaDaz kappaDel sigmaSq : Fin (M + 1) → ℝ}
    (hkAaz : ∀ m, 0 ≤ kappaAaz m) (hkAel : ∀ m, 0 ≤ kappaAel m)
    (hkDaz : ∀ m, 0 ≤ kappaDaz m) (hkDel : ∀ m, 0 ≤ kappaDel m)
    (hσ : ∀ m, 0 < sigmaSq m)
    (c : ℝ) (pBS : EuclideanSpace ℝ (Fin 3))
    (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pUE : EuclideanSpace ℝ (Fin 3)) (RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (pIP : Fin M → EuclideanSpace ℝ (Fin 3)) (b : ℝ) :
    let azAHat := aoaAz pBS pUE RUE pIP
    let elAHat := aoaEl pBS pUE RUE pIP
    let azDHat := aodAz pBS pUE RBS pIP
    let elDHat := aodEl pBS pUE RBS pIP
    let tauHat := toa c pBS pUE pIP b
    IsGreatest
      {r : ℝ | ∃ (p' : EuclideanSpace ℝ (Fin 3))
        (R' : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (pIP' : Fin M → EuclideanSpace ℝ (Fin 3)) (b' : ℝ),
        r = jointMeasurementLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
          azAHat elAHat azDHat elDHat tauHat c pBS RBS p' R' pIP' b'}
      (jointMeasurementLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
        azAHat elAHat azDHat elDHat tauHat c pBS RBS pUE RUE pIP b) := by
  intro azAHat elAHat azDHat elDHat tauHat
  have hnll := (negLogLikelihood_noiseless_isLeast hkAaz hkAel hkDaz hkDel
    (fun m ↦ (hσ m).le) c pBS RBS pUE RUE pIP b).2
  refine ⟨⟨pUE, RUE, pIP, b, rfl⟩, ?_⟩
  rintro r ⟨p', R', pIP', b', rfl⟩
  rw [jointMeasurementLikelihood_le_iff_negLogLikelihood_le _ _ _ _ hσ]
  exact hnll.2 ⟨p', R', pIP', b', rfl⟩

/-- **End-to-End 6D Noiseless Reconstruction & ML Global Optimality (Algorithm 1 / Sec. IV)**:
under noiseless observables `(d_A, d_D, τ)` with `c > 0`, `p_UE ≠ p_BS`, `d_{A,0} ≠ R_BS d_{D,0}`,
`M ≥ 1`, and all NLoS incidence points non-collinear with the BS–UE line:
1. There exists a unique Step 1 minimizer `ψ₀ ∈ [0, 2π)` achieving `rotationSearchObjective = 0`;
2. Any `ψ ∈ [0, 2π)` minimizing `rotationSearchObjective` (equivalently achieving `0`) yields
   `R̂_UE = R_UE`;
3. Step 2 recovers `p_m(1) = scaledPos p_BS 1 (p_m) ‖p_UE - p_BS‖` with `β_m > 0` for all `m`,
   `ρ̂₀ = ‖p_UE - p_BS‖`, `p̂_UE = p_UE`, and `p̂_IP = p_IP`;
4. Step 3 recovers `b̂ = b`;
5. The reconstructed 6D state `(p̂_UE, R̂_UE, p̂_IP, b̂)` globally minimizes `negLogLikelihood`
   and globally maximizes `jointMeasurementLikelihood` over all `(p', R', pIP', b')`. -/
theorem endToEnd_noiseless_6d_recovery_and_ml_optimal {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c)
    {pBS pUE : EuclideanSpace ℝ (Fin 3)} {RBS RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {pIP : Fin M → EuclideanSpace ℝ (Fin 3)} (b : ℝ) (hUE : pUE ≠ pBS)
    (hne : arrivalDir pBS pUE RUE pIP 0 ≠
      actSO3 RBS (departureDir pBS pUE RBS pIP 0))
    (hnoncoll : ∀ m : Fin M, crossVec (pUE - pBS) (pIP m - pBS) ≠ 0)
    {kappaAaz kappaAel kappaDaz kappaDel sigmaSq : Fin (M + 1) → ℝ}
    (hkAaz : ∀ m, 0 ≤ kappaAaz m) (hkAel : ∀ m, 0 ≤ kappaAel m)
    (hkDaz : ∀ m, 0 ≤ kappaDaz m) (hkDel : ∀ m, 0 ≤ kappaDel m)
    (hσ : ∀ m, 0 < sigmaSq m) :
    let dA0 := arrivalDir pBS pUE RUE pIP 0
    let dD0 := departureDir pBS pUE RBS pIP 0
    let hA : ‖dA0‖ = 1 := norm_arrivalDir hUE.symm
    let hD : ‖dD0‖ = 1 := norm_departureDir hUE
    let dA := fun m : Fin M ↦ arrivalDir pBS pUE RUE pIP m.succ
    let dD := fun m : Fin M ↦ departureDir pBS pUE RBS pIP m.succ
    let tau := toa c pBS pUE pIP b
    let azAHat := aoaAz pBS pUE RUE pIP
    let elAHat := aoaEl pBS pUE RUE pIP
    let azDHat := aodAz pBS pUE RBS pIP
    let elDHat := aodEl pBS pUE RBS pIP
    (∃! ψ₀ : ℝ, ψ₀ ∈ Set.Ico 0 (2 * Real.pi) ∧
      IsLeast {r : ℝ | ∃ ψ ∈ Set.Ico 0 (2 * Real.pi),
        r = rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ}
        (rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ₀)) ∧
    ∀ ψ ∈ Set.Ico 0 (2 * Real.pi),
      rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ = 0 →
        let RUEHat := losCompatibleRotation RBS dA0 dD0 hA hD hne ψ
        let rho0Hat := rho0Estimate pBS RBS dD0 dD dA RUEHat c tau
        let pUEHat := estUEPos pBS RBS dD0 dD dA RUEHat c tau
        let pIPHat := estIPPos pBS RBS dD0 dD dA RUEHat c tau
        let bHat := biasEstimate c pBS pUEHat pIPHat tau
        RUEHat = RUE ∧
          (∀ m : Fin M,
            scaledIPEstimate pBS RBS dD0 dD dA RUEHat m = scaledPos pBS 1 (pIP m) ‖pUE - pBS‖ ∧
              0 < betaCoeff pBS RBS dD0 dD dA RUEHat m) ∧
          rho0Hat = ‖pUE - pBS‖ ∧
          pUEHat = pUE ∧
          pIPHat = pIP ∧
          bHat = b ∧
          IsLeast
            {r : ℝ | ∃ (p' : EuclideanSpace ℝ (Fin 3))
              (R' : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
              (pIP' : Fin M → EuclideanSpace ℝ (Fin 3)) (b' : ℝ),
              r = negLogLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
                azAHat elAHat azDHat elDHat tau c pBS RBS p' R' pIP' b'}
            (negLogLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
              azAHat elAHat azDHat elDHat tau c pBS RBS pUEHat RUEHat pIPHat bHat) ∧
          IsGreatest
            {r : ℝ | ∃ (p' : EuclideanSpace ℝ (Fin 3))
              (R' : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
              (pIP' : Fin M → EuclideanSpace ℝ (Fin 3)) (b' : ℝ),
              r = jointMeasurementLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
                azAHat elAHat azDHat elDHat tau c pBS RBS p' R' pIP' b'}
            (jointMeasurementLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
              azAHat elAHat azDHat elDHat tau c pBS RBS pUEHat RUEHat pIPHat bHat) := by
  intro dA0 dD0 hA hD dA dD tau azAHat elAHat azDHat elDHat
  let m₀ : Fin M := ⟨0, hM⟩
  have hIP_BS : ∀ m : Fin M, pIP m ≠ pBS :=
    fun m ↦ (ne_of_crossVec_sub_ne_zero (hnoncoll m)).2.1
  have hIP_UE : ∀ m : Fin M, pIP m ≠ pUE :=
    fun m ↦ (ne_of_crossVec_sub_ne_zero (hnoncoll m)).2.2
  obtain ⟨ψ₀, ⟨hψ₀_mem, hψ₀_rot, hψ₀_zero, hψ₀_least, hψ₀_uniq_zero⟩, _⟩ :=
    noiseless_rotation_recovery_unique hUE hIP_BS hIP_UE hne (hnoncoll m₀)
  have huniq_min : ∃! ψ₀ : ℝ, ψ₀ ∈ Set.Ico 0 (2 * Real.pi) ∧
      IsLeast {r : ℝ | ∃ ψ ∈ Set.Ico 0 (2 * Real.pi),
        r = rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ}
        (rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ₀) := by
    refine ⟨ψ₀, ⟨hψ₀_mem, ?_⟩, ?_⟩
    · change IsLeast {r : ℝ | ∃ ψ ∈ Set.Ico 0 (2 * Real.pi),
          r = rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ} 0 at hψ₀_least
      change rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ₀ = 0 at hψ₀_zero
      rwa [hψ₀_zero]
    · rintro ψ ⟨hψ_mem, hψ_least⟩
      have hψ_le : rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ ≤ 0 := by
        rw [← hψ₀_zero]
        exact hψ_least.2 ⟨ψ₀, hψ₀_mem, rfl⟩
      have hψ_ge : 0 ≤ rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ :=
        rotationSearchObjective_nonneg _ _ _ _ _ _ _ _ _ _
      exact hψ₀_uniq_zero ψ hψ_mem (le_antisymm hψ_le hψ_ge)
  refine ⟨huniq_min, fun ψ hψ_mem hψ_zero ↦ ?_⟩
  have hψ_eq : ψ = ψ₀ := hψ₀_uniq_zero ψ hψ_mem hψ_zero
  have hR_eq : losCompatibleRotation RBS dA0 dD0 hA hD hne ψ = RUE := by
    rw [hψ_eq, hψ₀_rot]
  have hstep2 := noiseless_step2_recovery (RBS := RBS) (RUE := RUE) hM hc b hUE hnoncoll
  have hstep3 := noiseless_step3_recovery c pBS pUE pIP b
  have hnll := (negLogLikelihood_noiseless_isLeast hkAaz hkAel hkDaz hkDel
    (fun m ↦ (hσ m).le) c pBS RBS pUE RUE pIP b).2
  have hjml := jointMeasurementLikelihood_noiseless_isGreatest hkAaz hkAel hkDaz hkDel
    hσ c pBS RBS pUE RUE pIP b
  refine ⟨hR_eq, fun m ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR_eq]
    exact noiseless_scaledIPEstimate_eq (RBS := RBS) (RUE := RUE) hUE hnoncoll m
  · rw [hR_eq]
    exact hstep2.1
  · rw [hR_eq]
    exact hstep2.2.1
  · rw [hR_eq]
    exact hstep2.2.2
  · rw [hR_eq, hstep2.2.1, hstep2.2.2]
    exact hstep3
  · rw [hR_eq, hstep2.2.1, hstep2.2.2, hstep3]
    exact hnll
  · rw [hR_eq, hstep2.2.1, hstep2.2.2, hstep3]
    exact hjml

private theorem losCompatibleRotation_congr
    {RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {dA0 dA0' dD0 dD0' : EuclideanSpace ℝ (Fin 3)}
    (hA0 : dA0 = dA0') (hD0 : dD0 = dD0')
    {hA : ‖dA0‖ = 1} {hD : ‖dD0‖ = 1} {hne : dA0 ≠ actSO3 RBS dD0}
    {hA' : ‖dA0'‖ = 1} {hD' : ‖dD0'‖ = 1} {hne' : dA0' ≠ actSO3 RBS dD0'}
    (ψ : ℝ) :
    losCompatibleRotation RBS dA0 dD0 hA hD hne ψ =
      losCompatibleRotation RBS dA0' dD0' hA' hD' hne' ψ := by
  subst hA0 hD0; rfl

private theorem rotationSearchObjective_congr {M : ℕ}
    (pBS : EuclideanSpace ℝ (Fin 3)) (RBS : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {dA0 dA0' dD0 dD0' : EuclideanSpace ℝ (Fin 3)}
    (hA0 : dA0 = dA0') (hD0 : dD0 = dD0')
    {hA : ‖dA0‖ = 1} {hD : ‖dD0‖ = 1} {hne : dA0 ≠ actSO3 RBS dD0}
    {hA' : ‖dA0'‖ = 1} {hD' : ‖dD0'‖ = 1} {hne' : dA0' ≠ actSO3 RBS dD0'}
    {dA dA' dD dD' : Fin M → EuclideanSpace ℝ (Fin 3)}
    (hdA : dA = dA') (hdD : dD = dD') (ψ : ℝ) :
    rotationSearchObjective pBS RBS dA0 dD0 hA hD hne dA dD ψ =
      rotationSearchObjective pBS RBS dA0' dD0' hA' hD' hne' dA' dD' ψ := by
  subst hA0 hD0 hdA hdD; rfl

/-- Angle-measurement bridge: starting directly from exact spherical measurements
`(azAHat, elAHat, azDHat, elDHat, tau)` via `dirVec`, the 3-step pipeline reconstructs
`(R_UE, p_UE, p_IP, b)` and attains the global ML / NLL optimum. -/
theorem endToEnd_noiseless_6d_from_angles {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c)
    {pBS pUE : EuclideanSpace ℝ (Fin 3)} {RBS RUE : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    {pIP : Fin M → EuclideanSpace ℝ (Fin 3)} (b : ℝ) (hUE : pUE ≠ pBS)
    (hnoncoll : ∀ m : Fin M, crossVec (pUE - pBS) (pIP m - pBS) ≠ 0)
    (hne : arrivalDir pBS pUE RUE pIP 0 ≠
      actSO3 RBS (departureDir pBS pUE RBS pIP 0))
    {kappaAaz kappaAel kappaDaz kappaDel sigmaSq : Fin (M + 1) → ℝ}
    (hkAaz : ∀ m, 0 ≤ kappaAaz m) (hkAel : ∀ m, 0 ≤ kappaAel m)
    (hkDaz : ∀ m, 0 ≤ kappaDaz m) (hkDel : ∀ m, 0 ≤ kappaDel m)
    (hσ : ∀ m, 0 < sigmaSq m) :
    let azAHat := aoaAz pBS pUE RUE pIP
    let elAHat := aoaEl pBS pUE RUE pIP
    let azDHat := aodAz pBS pUE RBS pIP
    let elDHat := aodEl pBS pUE RBS pIP
    let tau := toa c pBS pUE pIP b
    let dA0 := dirVec (azAHat 0) (elAHat 0)
    let dD0 := dirVec (azDHat 0) (elDHat 0)
    let dA := fun m : Fin M ↦ dirVec (azAHat m.succ) (elAHat m.succ)
    let dD := fun m : Fin M ↦ dirVec (azDHat m.succ) (elDHat m.succ)
    have hA : ‖dA0‖ = 1 := norm_dirVec _ _
    have hD : ‖dD0‖ = 1 := norm_dirVec _ _
    have hne' : dA0 ≠ actSO3 RBS dD0 := by
      dsimp only [dA0, dD0, azAHat, elAHat, azDHat, elDHat]
      rw [dirVec_aoa (m := (0 : Fin (M + 1))) hUE.symm,
        dirVec_aod (m := (0 : Fin (M + 1))) hUE]
      exact hne
    ∀ ψ ∈ Set.Ico 0 (2 * Real.pi),
      rotationSearchObjective pBS RBS dA0 dD0 hA hD hne' dA dD ψ = 0 →
        let RUEHat := losCompatibleRotation RBS dA0 dD0 hA hD hne' ψ
        let pUEHat := estUEPos pBS RBS dD0 dD dA RUEHat c tau
        let pIPHat := estIPPos pBS RBS dD0 dD dA RUEHat c tau
        let bHat := biasEstimate c pBS pUEHat pIPHat tau
        RUEHat = RUE ∧ pUEHat = pUE ∧ pIPHat = pIP ∧ bHat = b ∧
          IsLeast
            {r : ℝ | ∃ (p' : EuclideanSpace ℝ (Fin 3))
              (R' : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
              (pIP' : Fin M → EuclideanSpace ℝ (Fin 3)) (b' : ℝ),
              r = negLogLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
                azAHat elAHat azDHat elDHat tau c pBS RBS p' R' pIP' b'}
            (negLogLikelihood kappaAaz kappaAel kappaDaz kappaDel sigmaSq
              azAHat elAHat azDHat elDHat tau c pBS RBS pUEHat RUEHat pIPHat bHat) := by
  intro azAHat elAHat azDHat elDHat tau dA0 dD0 dA dD hA hD hne' ψ hψ_mem hψ_zero
  have hdA0_eq : dA0 = arrivalDir pBS pUE RUE pIP 0 :=
    dirVec_aoa (m := (0 : Fin (M + 1))) hUE.symm
  have hdD0_eq : dD0 = departureDir pBS pUE RBS pIP 0 :=
    dirVec_aod (m := (0 : Fin (M + 1))) hUE
  have hdA_eq : dA = fun m : Fin M ↦ arrivalDir pBS pUE RUE pIP m.succ := funext fun m ↦
    dirVec_aoa (m := m.succ) (ne_of_crossVec_sub_ne_zero (hnoncoll m)).2.2
  have hdD_eq : dD = fun m : Fin M ↦ departureDir pBS pUE RBS pIP m.succ := funext fun m ↦
    dirVec_aod (m := m.succ) (ne_of_crossVec_sub_ne_zero (hnoncoll m)).2.1
  have hobj_congr := rotationSearchObjective_congr pBS RBS hdA0_eq hdD0_eq hdA_eq hdD_eq
    (hA := hA) (hD := hD) (hne := hne')
    (hA' := norm_arrivalDir hUE.symm) (hD' := norm_departureDir hUE) (hne' := hne) ψ
  have hR_congr := losCompatibleRotation_congr hdA0_eq hdD0_eq
    (hA := hA) (hD := hD) (hne := hne')
    (hA' := norm_arrivalDir hUE.symm) (hD' := norm_departureDir hUE) (hne' := hne) ψ
  have hmain := (endToEnd_noiseless_6d_recovery_and_ml_optimal hM hc b hUE hne hnoncoll
    hkAaz hkAel hkDaz hkDel hσ).2 ψ hψ_mem (hobj_congr.symm.trans hψ_zero)
  have hR' : losCompatibleRotation RBS dA0 dD0 hA hD hne' ψ = RUE := hR_congr.trans hmain.1
  have hstep2 := noiseless_step2_recovery (RBS := RBS) (RUE := RUE) hM hc b hUE hnoncoll
  have hpUE' : estUEPos pBS RBS dD0 dD dA (losCompatibleRotation RBS dA0 dD0 hA hD hne' ψ) c tau =
      pUE := by
    dsimp only [tau]
    rw [hR', hdD0_eq, hdD_eq, hdA_eq]
    exact hstep2.2.1
  have hpIP' : estIPPos pBS RBS dD0 dD dA (losCompatibleRotation RBS dA0 dD0 hA hD hne' ψ) c tau =
      pIP := by
    dsimp only [tau]
    rw [hR', hdD0_eq, hdD_eq, hdA_eq]
    exact hstep2.2.2
  have hb' : biasEstimate c pBS
      (estUEPos pBS RBS dD0 dD dA (losCompatibleRotation RBS dA0 dD0 hA hD hne' ψ) c tau)
      (estIPPos pBS RBS dD0 dD dA (losCompatibleRotation RBS dA0 dD0 hA hD hne' ψ) c tau)
      tau = b := by
    rw [hpUE', hpIP']
    exact noiseless_step3_recovery c pBS pUE pIP b
  refine ⟨hR', hpUE', hpIP', hb', ?_⟩
  rw [hb', hpUE', hpIP', hR']
  exact (negLogLikelihood_noiseless_isLeast hkAaz hkAel hkDaz hkDel (fun m ↦ (hσ m).le)
    c pBS RBS pUE RUE pIP b).2

end EndToEndNoiselessML

end

end Papers.arxiv_2204_05189
