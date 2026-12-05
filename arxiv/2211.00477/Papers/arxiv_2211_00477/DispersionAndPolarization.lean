module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Bittencourt, Elliton O. S. Brandão,
   Érico Goulart, "Light propagation in (2+1)-dimensional electrodynamics: the case of nonlinear
   constitutive laws", arXiv:2211.00477 (v1), https://arxiv.org/abs/2211.00477, DOI:
   https://doi.org/10.1088/1751-8121/acd48a. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2211_00477.MinkowskiFields
import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hadamard Discontinuities, Generalized Fresnel Matrix, Phase Velocities, and Polarization

Formalizes Sections II.B, III, and IV (`sec:level2`–`sec:level4`) of Bittencourt, Brandão, and
Goulart (`arXiv:2211.00477v1`).

## Main declarations

- `waveFrequency`, `spatialWaveCovector`, `unitWaveDir`, `orthWaveDir`, `waveCovector`,
  `spatialProj_eq_waveBasis`, `spatial_basis_expansion`: wavefront decomposition and orthonormal
  spatial wave basis $\{\hat{q}^a, \hat{p}^a\}$.
- `hadamard_faraday_jump`, `hadamard_gauss_eq`, `hadamard_pre_fresnel`, `gauss_of_fresnel`:
  Hadamard discontinuity jump conditions across a characteristic wavefront $\Sigma$.
- `IsSpatialTensor`, `IsSpatialCovec`, `IsSpatialTetrad`, `magnetoElectricMixed`, `fresnelMatrix`,
  `fresnelSecondInvariant`, `rank_le_one_iff_secondInvariant_eq_zero`: generalized Fresnel matrix
  $Z^a{}_b$, $\mathrm{rank}(Z) \le 2$, and equivalence of spatial nullity with
  $\mathrm{rank}(Z) \le 1$.
- `dispAlpha`, `dispBeta`, `dispGamma`, `fresnel_quartic_factorization`, `phaseSpeedPlus`,
  `phaseSpeedMinus`, `oneWayCondition`, `oneWayCondition_iff_same_strict_sign`: dispersion
  factorization, quadratic roots, spatial inversion symmetry, and one-way propagation.
- `polarizationVec`, `polar_coef_relat`, `transverse_wave_iff`, `pol_lin_iso_diel`,
  `longitudinal_wave_cond`, `non_degenerate_magneto_electric_witness`: polarization amplitude
  ratio, transversality/longitudinality criteria, and a non-degenerate one-way medium witness.

## Source correspondence

- `main.tex` (`arXiv:2211.00477v1`), Sections II.B–IV (lines
  174–284): equations `eq:Gauss`, `pre_fresnel`, `fm`, `eq:13`, `adj`, `ph_vel`, `eq:18`–`eq:20`,
  `eq_v_ph`, `bir_cond`, `eq:26`, `polar_coef_relat`, and `pol_lin_iso_diel`.
-/

public section

namespace Papers.arxiv_2211_00477

open Matrix

private lemma minkowskiBilin_comm (u v : Fin 3 → ℝ) :
    minkowskiBilin u v = minkowskiBilin v u := by
  simp only [minkowskiBilin_apply]; ring

private lemma observer_norm_coords {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t) :
    -(t 0) ^ 2 + (t 1) ^ 2 + (t 2) ^ 2 = -1 := by
  have h := ((isTimelikeObserver_iff t).mp ht).1
  simp only [minkowskiBilin_apply] at h; linarith

private lemma spatial_orth_coords {t v : Fin 3 → ℝ} (hv : IsSpatialVec t v) :
    -t 0 * v 0 + t 1 * v 1 + t 2 * v 2 = 0 := by
  simpa [isSpatialVec_iff] using hv

private lemma leviCivitaDown_eval (a b c : Fin 3) :
    leviCivitaDown a b c =
      if (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) then 1
      else if (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 2) then -1
      else 0 := by
  have h012 : leviCivitaDown 0 1 2 = 1 := leviCivitaDown_012
  have h021 : leviCivitaDown 0 2 1 = -1 := by rw [leviCivitaDown_swap_bc, h012]
  have h102 : leviCivitaDown 1 0 2 = -1 := by rw [leviCivitaDown_swap_ab, h012]
  have h120 : leviCivitaDown 1 2 0 = 1 := by rw [leviCivitaDown_swap_bc, h102]; ring
  have h201 : leviCivitaDown 2 0 1 = 1 := by rw [leviCivitaDown_swap_ab, h021]; ring
  have h210 : leviCivitaDown 2 1 0 = -1 := by rw [leviCivitaDown_swap_ac, h012]
  have hab : ∀ x y : Fin 3, leviCivitaDown x x y = 0 := fun x y ↦ by
    have h := leviCivitaDown_swap_ab x x y; linarith
  have hbc : ∀ x y : Fin 3, leviCivitaDown x y y = 0 := fun x y ↦ by
    have h := leviCivitaDown_swap_bc x y y; linarith
  have hac : ∀ x y : Fin 3, leviCivitaDown x y x = 0 := fun x y ↦ by
    have h := leviCivitaDown_swap_ac x y x; linarith
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [h012, h021, h102, h120, h201, h210, hab, hbc, hac]

private lemma leviCivitaUp_eval (a b c : Fin 3) :
    leviCivitaUp a b c = -leviCivitaDown a b c := by
  have h012 : leviCivitaUp 0 1 2 = -1 := leviCivitaUp_012
  have h021 : leviCivitaUp 0 2 1 = 1 := by rw [leviCivitaUp_swap_bc, h012]; ring
  have h102 : leviCivitaUp 1 0 2 = 1 := by rw [leviCivitaUp_swap_ab, h012]; ring
  have h120 : leviCivitaUp 1 2 0 = -1 := by rw [leviCivitaUp_swap_bc, h102]
  have h201 : leviCivitaUp 2 0 1 = -1 := by rw [leviCivitaUp_swap_ab, h021]
  have h210 : leviCivitaUp 2 1 0 = 1 := by
    rw [leviCivitaUp_swap_ab, leviCivitaUp_swap_bc, h102]; ring
  have hab : ∀ x y : Fin 3, leviCivitaUp x x y = 0 := fun x y ↦ by
    have h := leviCivitaUp_swap_ab x x y; linarith
  have hbc : ∀ x y : Fin 3, leviCivitaUp x y y = 0 := fun x y ↦ by
    have h := leviCivitaUp_swap_bc x y y; linarith
  have hac : ∀ x y : Fin 3, leviCivitaUp x y x = 0 := fun x y ↦ by
    rw [leviCivitaUp_swap_ab, hbc, neg_zero]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [leviCivitaDown_eval, h012, h021, h102, h120, h201, h210, hab, hbc, hac]

/-! ### Section II.B: Wavefront Basis and Hadamard Discontinuities -/

/-- Observer-measured wave frequency $\omega = k_a t^a$ (Eq. 184). -/
def waveFrequency (t k : Fin 3 → ℝ) : ℝ := ∑ a : Fin 3, k a * t a

@[simp]
theorem waveFrequency_apply (t k : Fin 3 → ℝ) :
    waveFrequency t k = k 0 * t 0 + k 1 * t 1 + k 2 * t 2 := by
  simp [waveFrequency, Fin.sum_univ_three]

/-- Spatial wave covector $q_a = h_a{}^b k_b$ orthogonal to the observer $t^a$ (Eq. 184). -/
def spatialWaveCovector (t k : Fin 3 → ℝ) : Fin 3 → ℝ :=
  lowerIndex (spatialProj t *ᵥ raiseIndex k)

@[simp]
theorem spatialWaveCovector_apply (t k : Fin 3 → ℝ) (a : Fin 3) :
    spatialWaveCovector t k a =
      (![-1, 1, 1] : Fin 3 → ℝ) a *
        ∑ b : Fin 3,
          ((if a = b then (1 : ℝ) else 0) + t a * lowerIndex t b) *
            ((![-1, 1, 1] : Fin 3 → ℝ) b * k b) := by
  simp [spatialWaveCovector, Matrix.mulVec, dotProduct]

theorem spatialWaveCovector_eq_add_frequency {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (k : Fin 3 → ℝ) :
    spatialWaveCovector t k = fun a ↦ k a + waveFrequency t k * lowerIndex t a := by
  ext a; have hnorm := observer_norm_coords ht
  fin_cases a <;> simp [Fin.sum_univ_three] <;> ring

theorem spatialWaveCovector_dot_observer {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (k : Fin 3 → ℝ) : ∑ a : Fin 3, spatialWaveCovector t k a * t a = 0 := by
  have hnorm := observer_norm_coords ht
  rw [spatialWaveCovector_eq_add_frequency ht k]
  simp [Fin.sum_univ_three]
  linear_combination (k 0 * t 0 + k 1 * t 1 + k 2 * t 2) * hnorm

/-- Reconstructed wavefront covector $k_a = \|q\| (-v_\varphi t_a + \hat{q}_a)$ (Eq. 192). -/
def waveCovector (t : Fin 3 → ℝ) (qNorm v_ph : ℝ) (qhat : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a ↦ qNorm * (-v_ph * lowerIndex t a + lowerIndex qhat a)

@[simp]
theorem waveCovector_apply (t : Fin 3 → ℝ) (qNorm v_ph : ℝ) (qhat : Fin 3 → ℝ) (a : Fin 3) :
    waveCovector t qNorm v_ph qhat a = qNorm * (-v_ph * lowerIndex t a + lowerIndex qhat a) := by
  unfold waveCovector; rfl

theorem waveCovector_restFrame (qNorm v_ph q1 q2 : ℝ) :
    waveCovector stdObserver qNorm v_ph ![0, q1, q2] = ![qNorm * v_ph, qNorm * q1, qNorm * q2] := by
  ext a; fin_cases a <;> simp

theorem waveFrequency_waveCovector {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (qNorm v_ph : ℝ) (qhat : Fin 3 → ℝ) :
    waveFrequency t (waveCovector t qNorm v_ph qhat) = qNorm * (v_ph + minkowskiBilin qhat t) := by
  have htn := observer_norm_coords ht
  simp; linear_combination -(qNorm * v_ph) * htn

/-- Predicate that $\hat{q}^a$ is a spatial unit wave-propagation direction:
$t_a \hat{q}^a = 0$ and $\eta_{ab} \hat{q}^a \hat{q}^b = 1$ (Eq. 188). -/
def IsWaveDir (t qhat : Fin 3 → ℝ) : Prop :=
  IsSpatialVec t qhat ∧ minkowskiBilin qhat qhat = 1

theorem isWaveDir_iff (t qhat : Fin 3 → ℝ) :
    IsWaveDir t qhat ↔ IsSpatialVec t qhat ∧ minkowskiBilin qhat qhat = 1 := by
  unfold IsWaveDir; rfl

private lemma waveDir_norm_coords {t qhat : Fin 3 → ℝ} (hq : IsWaveDir t qhat) :
    -(qhat 0) ^ 2 + (qhat 1) ^ 2 + (qhat 2) ^ 2 = 1 := by
  have h := ((isWaveDir_iff t qhat).mp hq).2
  simp only [minkowskiBilin_apply] at h; linarith

theorem isWaveDir_neg {t qhat : Fin 3 → ℝ} (hq : IsWaveDir t qhat) : IsWaveDir t (-qhat) := by
  have hq' := (isWaveDir_iff t qhat).mp hq
  rw [isWaveDir_iff]
  refine ⟨?_, ?_⟩
  · have h0 := hq'.1; simp [isSpatialVec_iff] at h0 ⊢; linarith
  · have h1 := hq'.2; simp at h1 ⊢; linarith

/-- Unit spatial wave-propagation direction $\hat{q}^a = q^a / \|q\|$ (Eq. 188). -/
noncomputable def unitWaveDir (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (minkowskiBilin q q))⁻¹ • q

@[simp]
theorem unitWaveDir_apply (q : Fin 3 → ℝ) (a : Fin 3) :
    unitWaveDir q a = (Real.sqrt (minkowskiBilin q q))⁻¹ * q a := by
  unfold unitWaveDir; rfl

theorem isSpatialVec_unitWaveDir {t q : Fin 3 → ℝ} (hq : IsSpatialVec t q) :
    IsSpatialVec t (unitWaveDir q) := by
  rw [isSpatialVec_iff] at hq ⊢; simp [unitWaveDir, hq]

theorem unitWaveDir_norm {q : Fin 3 → ℝ} (hq : 0 < minkowskiBilin q q) :
    minkowskiBilin (unitWaveDir q) (unitWaveDir q) = 1 := by
  simp only [unitWaveDir, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']

theorem isWaveDir_unitWaveDir {t q : Fin 3 → ℝ} (hqs : IsSpatialVec t q)
    (hq : 0 < minkowskiBilin q q) : IsWaveDir t (unitWaveDir q) :=
  (isWaveDir_iff t _).mpr ⟨isSpatialVec_unitWaveDir hqs, unitWaveDir_norm hq⟩

theorem isWaveDir_restFrame (φ : ℝ) :
    IsWaveDir stdObserver ![0, Real.cos φ, Real.sin φ] := by
  rw [isWaveDir_iff]
  refine ⟨by simp [isSpatialVec_iff], ?_⟩
  simp; nlinarith [Real.cos_sq_add_sin_sq φ]

theorem unitWaveDir_restFrame {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    unitWaveDir ![0, r * Real.cos φ, r * Real.sin φ] = ![0, Real.cos φ, Real.sin φ] := by
  have hnorm : minkowskiBilin ![0, r * Real.cos φ, r * Real.sin φ]
      ![0, r * Real.cos φ, r * Real.sin φ] = r ^ 2 := by
    simp only [minkowskiBilin_apply, Fin.isValue, Matrix.cons_val_zero, neg_zero, mul_zero,
      Matrix.cons_val_one, zero_add, Matrix.cons_val]
    calc
      r * Real.cos φ * (r * Real.cos φ) + r * Real.sin φ * (r * Real.sin φ)
        = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq φ, mul_one]
  ext a; fin_cases a
  · simp
  · simp [hnorm, Real.sqrt_sq hr.le, hr.ne']
  · simp [hnorm, Real.sqrt_sq hr.le, hr.ne']

/-- Transverse spatial unit vector $\hat{p}^a = \epsilon^{abc} \hat{q}_b t_c$ (Eq. 188). -/
def orthWaveDir (t qhat : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a ↦ ∑ b : Fin 3, ∑ c : Fin 3, leviCivitaUp a b c * lowerIndex qhat b * lowerIndex t c

theorem orthWaveDir_def (t qhat : Fin 3 → ℝ) :
    orthWaveDir t qhat =
      fun a ↦
        ∑ b : Fin 3, ∑ c : Fin 3, leviCivitaUp a b c * lowerIndex qhat b * lowerIndex t c := by
  unfold orthWaveDir; rfl

theorem orthWaveDir_zero (t qhat : Fin 3 → ℝ) :
    orthWaveDir t qhat 0 = qhat 2 * t 1 - qhat 1 * t 2 := by
  simp [orthWaveDir, leviCivitaUp_eval, leviCivitaDown_eval, Fin.sum_univ_three]; ring

theorem orthWaveDir_one (t qhat : Fin 3 → ℝ) :
    orthWaveDir t qhat 1 = qhat 2 * t 0 - qhat 0 * t 2 := by
  simp [orthWaveDir, leviCivitaUp_eval, leviCivitaDown_eval, Fin.sum_univ_three]; ring

theorem orthWaveDir_two (t qhat : Fin 3 → ℝ) :
    orthWaveDir t qhat 2 = qhat 0 * t 1 - qhat 1 * t 0 := by
  simp [orthWaveDir, leviCivitaUp_eval, leviCivitaDown_eval, Fin.sum_univ_three]; ring

theorem orthWaveDir_neg (t qhat : Fin 3 → ℝ) :
    orthWaveDir t (-qhat) = -orthWaveDir t qhat := by
  ext a; fin_cases a <;> simp [orthWaveDir_zero, orthWaveDir_one, orthWaveDir_two] <;> ring

theorem isSpatialVec_orthWaveDir (t qhat : Fin 3 → ℝ) :
    IsSpatialVec t (orthWaveDir t qhat) := by
  simp [isSpatialVec_iff, orthWaveDir_zero, orthWaveDir_one, orthWaveDir_two]; ring

theorem orthWaveDir_dot_waveDir (t qhat : Fin 3 → ℝ) :
    minkowskiBilin (orthWaveDir t qhat) qhat = 0 := by
  simp [orthWaveDir_zero, orthWaveDir_one, orthWaveDir_two]; ring

theorem orthWaveDir_norm {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) :
    minkowskiBilin (orthWaveDir t qhat) (orthWaveDir t qhat) = 1 := by
  have htn := observer_norm_coords ht
  have hqn := waveDir_norm_coords hq
  have horth := spatial_orth_coords ((isWaveDir_iff t qhat).mp hq).1
  simp [orthWaveDir_zero, orthWaveDir_one, orthWaveDir_two]
  linear_combination
    -(-(qhat 0) ^ 2 + (qhat 1) ^ 2 + (qhat 2) ^ 2) * htn + hqn +
      (-t 0 * qhat 0 + t 1 * qhat 1 + t 2 * qhat 2) * horth

theorem isWaveDir_orthWaveDir {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) : IsWaveDir t (orthWaveDir t qhat) :=
  (isWaveDir_iff t _).mpr ⟨isSpatialVec_orthWaveDir t qhat, orthWaveDir_norm ht hq⟩

private lemma orthWaveDir_norm_coords {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) :
    -(orthWaveDir t qhat 0) ^ 2 + (orthWaveDir t qhat 1) ^ 2 + (orthWaveDir t qhat 2) ^ 2 = 1 := by
  have h := orthWaveDir_norm ht hq; simp only [minkowskiBilin_apply] at h; linarith

private lemma orthWaveDir_dot_coords (t qhat : Fin 3 → ℝ) :
    -orthWaveDir t qhat 0 * qhat 0 + orthWaveDir t qhat 1 * qhat 1 +
      orthWaveDir t qhat 2 * qhat 2 = 0 := by
  have h := orthWaveDir_dot_waveDir t qhat; simp only [minkowskiBilin_apply] at h; linarith

theorem orthWaveDir_restFrame (φ : ℝ) :
    orthWaveDir stdObserver ![0, Real.cos φ, Real.sin φ] = ![0, Real.sin φ, -Real.cos φ] := by
  ext a; fin_cases a <;> simp [orthWaveDir_zero, orthWaveDir_one, orthWaveDir_two]

/-- Orthonormal spatial completeness: $h^a{}_b = \hat{q}^a \hat{q}_b + \hat{p}^a \hat{p}_b$. -/
theorem spatialProj_eq_waveBasis {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) :
    spatialProj t = Matrix.vecMulVec qhat (lowerIndex qhat) +
      Matrix.vecMulVec (orthWaveDir t qhat) (lowerIndex (orthWaveDir t qhat)) := by
  let phat := orthWaveDir t qhat
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a i ↦ (![t, qhat, phat] i : Fin 3 → ℝ) a
  have ht1 : minkowskiBilin t t = -1 := ((isTimelikeObserver_iff t).mp ht).1
  have hq1 : minkowskiBilin qhat qhat = 1 := ((isWaveDir_iff t qhat).mp hq).2
  have hp1 : minkowskiBilin phat phat = 1 := orthWaveDir_norm ht hq
  have htq : minkowskiBilin t qhat = 0 := (isSpatialVec_iff t qhat).mp
    ((isWaveDir_iff t qhat).mp hq).1
  have htp : minkowskiBilin t phat = 0 := (isSpatialVec_iff t phat).mp
    (isSpatialVec_orthWaveDir t qhat)
  have hpq : minkowskiBilin phat qhat = 0 := orthWaveDir_dot_waveDir t qhat
  have hqt : minkowskiBilin qhat t = 0 := by rw [minkowskiBilin_comm, htq]
  have hpt : minkowskiBilin phat t = 0 := by rw [minkowskiBilin_comm, htp]
  have hqp : minkowskiBilin qhat phat = 0 := by rw [minkowskiBilin_comm, hpq]
  have hGram : Mᵀ * minkowskiMetric * M = minkowskiMetric := by
    ext i j
    have hbij : (Mᵀ * minkowskiMetric * M) i j =
        minkowskiBilin (![t, qhat, phat] i) (![t, qhat, phat] j) := by
      simp [M, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hbij]; fin_cases i <;> fin_cases j <;> simp [ht1, hq1, hp1, htq, htp, hpq, hqt, hpt, hqp]
  have hleft : (minkowskiMetric * Mᵀ * minkowskiMetric) * M = 1 := by
    calc
      (minkowskiMetric * Mᵀ * minkowskiMetric) * M
        = minkowskiMetric * (Mᵀ * minkowskiMetric * M) := by simp only [Matrix.mul_assoc]
      _ = minkowskiMetric * minkowskiMetric := by rw [hGram]
      _ = 1 := minkowskiMetric_mul_self
  have hright := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp hleft
  ext a b
  have hab := congrFun (congrFun hright a) b
  have hEntry : (M * (minkowskiMetric * Mᵀ * minkowskiMetric)) a b =
      -t a * lowerIndex t b + qhat a * lowerIndex qhat b + phat a * lowerIndex phat b := by
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
      minkowskiMetric_apply, lowerIndex_apply]
    fin_cases b <;> norm_num
  rw [hEntry, Matrix.one_apply] at hab
  simp only [spatialProj_apply, Matrix.add_apply, Matrix.vecMulVec_apply]; linarith [hab]

/-- Expansion of any spatial vector $e^a$ in the observer rest-space orthonormal basis
$\{\hat{q}^a, \hat{p}^a\}$. -/
theorem spatial_basis_expansion {t qhat e : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) (he : IsSpatialVec t e) :
    e = minkowskiBilin qhat e • qhat +
      minkowskiBilin (orthWaveDir t qhat) e • orthWaveDir t qhat := by
  have hsp : spatialProj t *ᵥ e = e := spatialProj_mulVec_of_isSpatial he
  conv_lhs => rw [← hsp, spatialProj_eq_waveBasis ht hq]
  ext a
  simp only [Matrix.add_mulVec, Pi.add_apply, Matrix.vecMulVec_mulVec, Pi.smul_apply,
    op_smul_eq_smul, smul_eq_mul, dotProduct, lowerIndex_dot, minkowskiBilin_comm]

/-- Auxiliary magneto-electric mixed tensor
$A^a{}_b = \tilde{\mathfrak{B}}^a \hat{p}_b - \tilde{\mathfrak{C}}_b \hat{p}^a$ (Eq. 203). -/
def magnetoElectricMixed (Btilde Ctilde phat : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec Btilde (lowerIndex phat) - Matrix.vecMulVec phat Ctilde

@[simp]
theorem magnetoElectricMixed_apply (Btilde Ctilde phat : Fin 3 → ℝ) (a b : Fin 3) :
    magnetoElectricMixed Btilde Ctilde phat a b =
      Btilde a * lowerIndex phat b - phat a * Ctilde b := by
  unfold magnetoElectricMixed; rfl

/-- Generalized Fresnel matrix
$Z^a{}_b = v_\varphi^2 \tilde{\mathfrak{A}}^a{}_b + v_\varphi A^a{}_b -
\tilde{\mathfrak{D}} \hat{p}^a \hat{p}_b$ (`fm`, Eq. 207). -/
def fresnelMatrix (Atilde : Matrix (Fin 3) (Fin 3) ℝ) (Btilde Ctilde : Fin 3 → ℝ)
    (Dtilde : ℝ) (phat : Fin 3 → ℝ) (v_ph : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (v_ph ^ 2) • Atilde + v_ph • magnetoElectricMixed Btilde Ctilde phat -
    Dtilde • Matrix.vecMulVec phat (lowerIndex phat)

@[simp]
theorem fresnelMatrix_apply (Atilde : Matrix (Fin 3) (Fin 3) ℝ) (Btilde Ctilde : Fin 3 → ℝ)
    (Dtilde : ℝ) (phat : Fin 3 → ℝ) (v_ph : ℝ) (a b : Fin 3) :
    fresnelMatrix Atilde Btilde Ctilde Dtilde phat v_ph a b =
      v_ph ^ 2 * Atilde a b + v_ph * (Btilde a * lowerIndex phat b - phat a * Ctilde b) -
        Dtilde * (phat a * lowerIndex phat b) := by
  unfold fresnelMatrix
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    magnetoElectricMixed_apply, Matrix.vecMulVec_apply]

/-- Hadamard jump of Faraday's equation $[\dot{B}] + \epsilon^a{}_{bc} t^c [E^b{}_{,a}] = 0$
yields $v_\varphi b = \hat{p}_c e^c$ (Eq. 196). -/
theorem hadamard_faraday_jump {t qhat e : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsSpatialVec t qhat) (qNorm v_ph b : ℝ) :
    let k := waveCovector t qNorm v_ph qhat
    let phat := orthWaveDir t qhat
    (b * ∑ a : Fin 3, k a * t a) +
      (∑ a : Fin 3, ∑ b' : Fin 3, ∑ c : Fin 3,
        (∑ d : Fin 3, minkowskiMetric a d * leviCivitaDown d b' c) * t c * (e b' * k a)) =
      qNorm * (v_ph * b - minkowskiBilin phat e) := by
  have htn := observer_norm_coords ht; have htq := spatial_orth_coords hq
  simp [leviCivitaDown_eval, orthWaveDir_zero, orthWaveDir_one, orthWaveDir_two, Fin.sum_univ_three]
  linear_combination -(qNorm * v_ph * b) * htn + (qNorm * b) * htq

/-- Hadamard jump of Gauss's law $[D^a{}_{,a}] = 0$ yields Eq. `eq:Gauss` (Eq. 200). -/
theorem hadamard_gauss_eq {t qhat e : Fin 3 → ℝ}
    {Atilde : Matrix (Fin 3) (Fin 3) ℝ} {Btilde Ctilde : Fin 3 → ℝ}
    (hAt : ∀ b : Fin 3, ∑ a : Fin 3, lowerIndex t a * Atilde a b = 0)
    (hBt : IsSpatialVec t Btilde) {qNorm v_ph b : ℝ}
    (hb : v_ph * b = minkowskiBilin (orthWaveDir t qhat) e) :
    let k := waveCovector t qNorm v_ph qhat
    let phat := orthWaveDir t qhat
    let dJump : Fin 3 → ℝ := fun a ↦ (∑ c : Fin 3, Atilde a c * e c) + Btilde a * b
    v_ph * (∑ a : Fin 3, dJump a * k a) =
      qNorm * ∑ a : Fin 3, ∑ c : Fin 3,
        (v_ph * Atilde a c + magnetoElectricMixed Btilde Ctilde phat a c) *
          lowerIndex qhat a * e c := by
  intro k phat dJump
  have htB : ∑ a : Fin 3, lowerIndex t a * Btilde a = 0 := by
    rw [lowerIndex_dot]; exact (isSpatialVec_iff t Btilde).mp hBt
  have hd_orth : ∑ a : Fin 3, dJump a * lowerIndex t a = 0 := by
    simp only [dJump, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∑ c : Fin 3, ∑ a : Fin 3, Atilde a c * e c * lowerIndex t a = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by
        have h : ∑ a : Fin 3, Atilde a c * e c * lowerIndex t a =
            e c * ∑ a : Fin 3, lowerIndex t a * Atilde a c := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
        rw [h, hAt c, mul_zero]
    have h2 : ∑ a : Fin 3, Btilde a * b * lowerIndex t a = 0 := by
      have h : ∑ a : Fin 3, Btilde a * b * lowerIndex t a =
          b * ∑ a : Fin 3, lowerIndex t a * Btilde a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [h, htB, mul_zero]
    rw [h1, h2, add_zero]
  have hqp : ∑ a : Fin 3, lowerIndex qhat a * phat a = 0 := by
    rw [lowerIndex_dot, minkowskiBilin_comm]; exact orthWaveDir_dot_waveDir t qhat
  have hb' : v_ph * b = ∑ c : Fin 3, lowerIndex phat c * e c := by rw [hb, lowerIndex_dot]
  have hk_sum : ∑ a : Fin 3, dJump a * k a =
      qNorm * ∑ a : Fin 3, dJump a * lowerIndex qhat a := by
    have h : ∀ a : Fin 3, dJump a * k a =
        -(qNorm * v_ph) * (dJump a * lowerIndex t a) + qNorm * (dJump a * lowerIndex qhat a) :=
      fun a ↦ by simp only [k, waveCovector_apply]; ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hd_orth, mul_zero, zero_add]
  rw [hk_sum, ← mul_assoc, mul_comm v_ph qNorm, mul_assoc]
  congr 1
  simp only [Fin.sum_univ_three, dJump, magnetoElectricMixed_apply] at hb' hqp ⊢
  linear_combination (Btilde 0 * lowerIndex qhat 0 + Btilde 1 * lowerIndex qhat 1 +
    Btilde 2 * lowerIndex qhat 2) * hb' + (Ctilde 0 * e 0 + Ctilde 1 * e 1 + Ctilde 2 * e 2) * hqp

/-- Hadamard jump of the Ampère–Maxwell equation
$h^a{}_b [\dot{D}^b] - \epsilon^{ab}{}_c t^c [H_{,b}] = 0$ yields Eq. `pre_fresnel` (Eq. 201). -/
theorem hadamard_pre_fresnel {t qhat e : Fin 3 → ℝ}
    {Atilde : Matrix (Fin 3) (Fin 3) ℝ} {Btilde Ctilde : Fin 3 → ℝ}
    (ht : IsTimelikeObserver t) (hq : IsSpatialVec t qhat)
    (hAt : ∀ b : Fin 3, ∑ a : Fin 3, lowerIndex t a * Atilde a b = 0)
    (hBt : IsSpatialVec t Btilde) (Dtilde : ℝ) {qNorm v_ph b : ℝ}
    (hb : v_ph * b = minkowskiBilin (orthWaveDir t qhat) e) (a : Fin 3) :
    let k := waveCovector t qNorm v_ph qhat
    let phat := orthWaveDir t qhat
    let dJump : Fin 3 → ℝ := fun c ↦ (∑ d : Fin 3, Atilde c d * e d) + Btilde c * b
    let hJump : ℝ := (∑ c : Fin 3, Ctilde c * e c) + Dtilde * b
    v_ph * ((∑ d : Fin 3, spatialProj t a d * (dJump d * ∑ m : Fin 3, k m * t m)) -
      (∑ d : Fin 3, ∑ c : Fin 3,
        (∑ m : Fin 3, leviCivitaUp a d m * minkowskiMetric m c) * t c * (hJump * k d))) =
      qNorm * (fresnelMatrix Atilde Btilde Ctilde Dtilde phat v_ph *ᵥ e) a := by
  intro k phat dJump hJump
  have hk : (∑ m : Fin 3, k m * t m) = qNorm * v_ph := by
    change waveFrequency t (waveCovector t qNorm v_ph qhat) = qNorm * v_ph
    rw [waveFrequency_waveCovector ht, minkowskiBilin_comm qhat t,
      (isSpatialVec_iff t qhat).mp hq, add_zero]
  have hd_orth : ∑ c : Fin 3, lowerIndex t c * dJump c = 0 := by
    have htB : ∑ c : Fin 3, lowerIndex t c * Btilde c = 0 := by
      rw [lowerIndex_dot]; exact (isSpatialVec_iff t Btilde).mp hBt
    simp only [dJump, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∑ d : Fin 3, ∑ c : Fin 3, lowerIndex t c * (Atilde c d * e d) = 0 :=
      Finset.sum_eq_zero fun d _ ↦ by
        rw [show ∑ c : Fin 3, lowerIndex t c * (Atilde c d * e d) =
            (∑ c : Fin 3, lowerIndex t c * Atilde c d) * e d by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ ↦ by ring]
        rw [hAt d, zero_mul]
    have h2 : ∑ c : Fin 3, lowerIndex t c * (Btilde c * b) = 0 := by
      rw [show ∑ c : Fin 3, lowerIndex t c * (Btilde c * b) =
          b * ∑ c : Fin 3, lowerIndex t c * Btilde c by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring]
      rw [htB, mul_zero]
    rw [h1, h2, add_zero]
  have hd_spat : IsSpatialVec t dJump := by rwa [isSpatialVec_iff, ← lowerIndex_dot]
  have hterm1 : (∑ d : Fin 3, spatialProj t a d * (dJump d * ∑ m : Fin 3, k m * t m)) =
      qNorm * v_ph * dJump a := by
    have hproj := congrFun (spatialProj_mulVec_of_isSpatial hd_spat) a
    simp only [Matrix.mulVec, dotProduct] at hproj
    rw [hk, show ∑ d : Fin 3, spatialProj t a d * (dJump d * (qNorm * v_ph)) =
        (qNorm * v_ph) * ∑ d : Fin 3, spatialProj t a d * dJump d by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring, hproj]
  have hanti : ∑ d : Fin 3, ∑ m : Fin 3,
      leviCivitaUp a d m * lowerIndex t m * lowerIndex t d = 0 := by
    simp only [Fin.sum_univ_three, leviCivitaUp_eval, leviCivitaDown_eval]
    fin_cases a <;> norm_num <;> ring
  have hlt_eq : ∀ m : Fin 3, ∑ c : Fin 3, minkowskiMetric m c * t c = lowerIndex t m := fun m ↦ by
    fin_cases m <;> simp
  have hterm2 : (∑ d : Fin 3, ∑ c : Fin 3,
      (∑ m : Fin 3, leviCivitaUp a d m * minkowskiMetric m c) * t c * (hJump * k d)) =
      qNorm * hJump * phat a := by
    have hstep1 : ∀ d : Fin 3, ∑ c : Fin 3,
        (∑ m : Fin 3, leviCivitaUp a d m * minkowskiMetric m c) * t c * (hJump * k d) =
        (hJump * k d) * ∑ m : Fin 3, leviCivitaUp a d m * lowerIndex t m := fun d ↦ by
      have h1 : ∀ c : Fin 3, (∑ m : Fin 3, leviCivitaUp a d m * minkowskiMetric m c) * t c *
          (hJump * k d) =
          ∑ m : Fin 3, (hJump * k d) * (leviCivitaUp a d m * (minkowskiMetric m c * t c)) := by
        intro c; simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      simp only [h1]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hlt_eq m]
    simp only [hstep1]
    have hstep2 : ∑ d : Fin 3, (hJump * k d) * ∑ m : Fin 3, leviCivitaUp a d m * lowerIndex t m =
        qNorm * hJump * (∑ d : Fin 3, ∑ m : Fin 3,
          leviCivitaUp a d m * lowerIndex qhat d * lowerIndex t m) -
        qNorm * v_ph * hJump * (∑ d : Fin 3, ∑ m : Fin 3,
          leviCivitaUp a d m * lowerIndex t m * lowerIndex t d) := by
      simp only [k, waveCovector_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hstep2, hanti, mul_zero, sub_zero]; rfl
  rw [hterm1, hterm2]
  have hb' : v_ph * b = ∑ d : Fin 3, lowerIndex phat d * e d := by rw [hb, lowerIndex_dot]
  have hrhs : (fresnelMatrix Atilde Btilde Ctilde Dtilde phat v_ph *ᵥ e) a =
      v_ph ^ 2 * (∑ d : Fin 3, Atilde a d * e d) + v_ph * Btilde a * (v_ph * b) -
        v_ph * phat a * (∑ c : Fin 3, Ctilde c * e c) - Dtilde * phat a * (v_ph * b) := by
    simp only [Matrix.mulVec, dotProduct, fresnelMatrix_apply, hb', Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hrhs]; simp only [dJump, hJump]; ring

/-! ### Generalized Fresnel Matrix and Rank-One Condition -/

/-- Gauss's law (`eq:Gauss`) follows from the generalized Fresnel equation $Z^a{}_b e^b = 0$
(`pre_fresnel`) when $v_\varphi \neq 0$ because $\hat{q}_a \hat{p}^a = 0$ (Eq. 205). -/
theorem gauss_of_fresnel {t qhat e : Fin 3 → ℝ}
    {Atilde : Matrix (Fin 3) (Fin 3) ℝ} {Btilde Ctilde : Fin 3 → ℝ}
    (Dtilde v_ph : ℝ) :
    let phat := orthWaveDir t qhat
    (∑ a : Fin 3, lowerIndex qhat a *
      (fresnelMatrix Atilde Btilde Ctilde Dtilde phat v_ph *ᵥ e) a) =
      v_ph * ∑ a : Fin 3, ∑ b : Fin 3,
        (v_ph * Atilde a b + magnetoElectricMixed Btilde Ctilde phat a b) *
          lowerIndex qhat a * e b := by
  intro phat
  have hqp : ∑ a : Fin 3, lowerIndex qhat a * phat a = 0 := by
    rw [lowerIndex_dot, minkowskiBilin_comm]; exact orthWaveDir_dot_waveDir t qhat
  simp only [Fin.sum_univ_three, Matrix.mulVec, dotProduct, fresnelMatrix_apply,
    magnetoElectricMixed_apply] at hqp ⊢
  linear_combination -Dtilde * (lowerIndex phat 0 * e 0 + lowerIndex phat 1 * e 1 +
    lowerIndex phat 2 * e 2) * hqp

/-- Spatiality predicate for a mixed rank-$(1,1)$ constitutive tensor $\tilde{\mathfrak{A}}^a{}_b$:
$t_a \tilde{\mathfrak{A}}^a{}_b = 0$ and $\tilde{\mathfrak{A}}^a{}_b t^b = 0$. -/
def IsSpatialTensor (t : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  lowerIndex t ᵥ* A = 0 ∧ A *ᵥ t = 0

theorem isSpatialTensor_iff (t : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    IsSpatialTensor t A ↔ lowerIndex t ᵥ* A = 0 ∧ A *ᵥ t = 0 := by
  unfold IsSpatialTensor; rfl

/-- Spatiality predicate for a constitutive covector $\tilde{\mathfrak{C}}_a$:
$\tilde{\mathfrak{C}}_a t^a = 0$. -/
def IsSpatialCovec (t Ccov : Fin 3 → ℝ) : Prop := ∑ a : Fin 3, Ccov a * t a = 0

theorem isSpatialCovec_iff (t Ccov : Fin 3 → ℝ) :
    IsSpatialCovec t Ccov ↔ ∑ a : Fin 3, Ccov a * t a = 0 := by
  unfold IsSpatialCovec; rfl

/-- Combined spatiality condition for the effective constitutive tetrad
$\{\tilde{\mathfrak{A}}^a{}_b, \tilde{\mathfrak{B}}^a, \tilde{\mathfrak{C}}_a,
\tilde{\mathfrak{D}}\}$ relative to observer $t^a$. -/
def IsSpatialTetrad (t : Fin 3 → ℝ) (Atilde : Matrix (Fin 3) (Fin 3) ℝ)
    (Btilde Ctilde : Fin 3 → ℝ) : Prop :=
  IsSpatialTensor t Atilde ∧ IsSpatialVec t Btilde ∧ IsSpatialCovec t Ctilde

theorem isSpatialTetrad_iff (t : Fin 3 → ℝ) (Atilde : Matrix (Fin 3) (Fin 3) ℝ)
    (Btilde Ctilde : Fin 3 → ℝ) :
    IsSpatialTetrad t Atilde Btilde Ctilde ↔
      IsSpatialTensor t Atilde ∧ IsSpatialVec t Btilde ∧ IsSpatialCovec t Ctilde := by
  unfold IsSpatialTetrad; rfl

theorem fresnelMatrix_mulVec_observer {t : Fin 3 → ℝ}
    {Atilde : Matrix (Fin 3) (Fin 3) ℝ} {Btilde Ctilde : Fin 3 → ℝ}
    (htet : IsSpatialTetrad t Atilde Btilde Ctilde) (Dtilde : ℝ) {phat : Fin 3 → ℝ}
    (hp : IsSpatialVec t phat) (v_ph : ℝ) :
    fresnelMatrix Atilde Btilde Ctilde Dtilde phat v_ph *ᵥ t = 0 := by
  have htet' := (isSpatialTetrad_iff t Atilde Btilde Ctilde).mp htet
  have hAt : Atilde *ᵥ t = 0 := ((isSpatialTensor_iff t Atilde).mp htet'.1).2
  have hpt : lowerIndex phat ⬝ᵥ t = 0 := by
    rw [dotProduct, lowerIndex_dot, minkowskiBilin_comm]; exact (isSpatialVec_iff t phat).mp hp
  have hCt : Ctilde ⬝ᵥ t = 0 := (isSpatialCovec_iff t Ctilde).mp htet'.2.2
  simp only [fresnelMatrix, magnetoElectricMixed, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hAt, hpt, hCt, MulOpposite.op_zero, zero_smul,
    sub_zero, smul_zero, add_zero]

theorem observer_vecMul_fresnelMatrix {t : Fin 3 → ℝ}
    {Atilde : Matrix (Fin 3) (Fin 3) ℝ} {Btilde Ctilde : Fin 3 → ℝ}
    (htet : IsSpatialTetrad t Atilde Btilde Ctilde) (Dtilde : ℝ) {phat : Fin 3 → ℝ}
    (hp : IsSpatialVec t phat) (v_ph : ℝ) :
    lowerIndex t ᵥ* fresnelMatrix Atilde Btilde Ctilde Dtilde phat v_ph = 0 := by
  have htet' := (isSpatialTetrad_iff t Atilde Btilde Ctilde).mp htet
  have htA : lowerIndex t ᵥ* Atilde = 0 := ((isSpatialTensor_iff t Atilde).mp htet'.1).1
  have htB : lowerIndex t ⬝ᵥ Btilde = 0 := by
    rw [dotProduct, lowerIndex_dot]; exact (isSpatialVec_iff t Btilde).mp htet'.2.1
  have htp : lowerIndex t ⬝ᵥ phat = 0 := by
    rw [dotProduct, lowerIndex_dot]; exact (isSpatialVec_iff t phat).mp hp
  simp only [fresnelMatrix, magnetoElectricMixed, Matrix.vecMul_sub, Matrix.vecMul_add,
    Matrix.vecMul_smul, Matrix.vecMul_vecMulVec, htA, htB, htp, zero_smul, sub_zero, smul_zero,
    add_zero]

/-- Because the observer $t^a \neq 0$ lies in $\ker Z$, the generalized Fresnel matrix always
satisfies $\mathrm{rank}(Z) \le 2$ (Eq. 213). -/
theorem fresnelMatrix_rank_le_two {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    {Z : Matrix (Fin 3) (Fin 3) ℝ} (hZt : Z *ᵥ t = 0) :
    Z.rank ≤ 2 := by
  have ht_ne : t ≠ 0 := fun h0 ↦ by
    have hpos := ((isTimelikeObserver_iff t).mp ht).2; simp [h0] at hpos
  have hker : 1 ≤ Module.finrank ℝ (LinearMap.ker Z.mulVecLin) := by
    rw [Nat.one_le_iff_ne_zero]; intro h0; rw [Submodule.finrank_eq_zero] at h0
    have hmem : t ∈ LinearMap.ker Z.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hZt]
    rw [h0, Submodule.mem_bot] at hmem; exact ht_ne hmem
  have hrk := LinearMap.finrank_range_add_finrank_ker Z.mulVecLin
  rw [Module.finrank_pi] at hrk
  change Z.rank + Module.finrank ℝ (LinearMap.ker Z.mulVecLin) = 3 at hrk; omega

/-- A nontrivial spatial wave-polarization vector $e^a \neq 0$ ($t_a e^a = 0$) in $\ker Z$ exists
if and only if $\mathrm{rank}(Z) \le 1$ (Eq. 214). -/
theorem fresnelMatrix_nontrivial_sol_iff_rank_le_one {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    {Z : Matrix (Fin 3) (Fin 3) ℝ} (hZt : Z *ᵥ t = 0) :
    (∃ e : Fin 3 → ℝ, IsSpatialVec t e ∧ e ≠ 0 ∧ Z *ᵥ e = 0) ↔ Z.rank ≤ 1 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker Z.mulVecLin
  rw [Module.finrank_pi] at hrk
  change Z.rank + Module.finrank ℝ (LinearMap.ker Z.mulVecLin) = 3 at hrk
  have ht_mem : t ∈ LinearMap.ker Z.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hZt]
  constructor
  · rintro ⟨e, he_spat, he_ne, hZe⟩
    have he_mem : e ∈ LinearMap.ker Z.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hZe]
    have hli : LinearIndependent ℝ ![t, e] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h0 := congrArg (fun v ↦ minkowskiBilin t v) hg
      have hte0 : minkowskiBilin t e = 0 := (isSpatialVec_iff t e).mp he_spat
      have htt : minkowskiBilin t t = -1 := ((isTimelikeObserver_iff t).mp ht).1
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
        map_smul, map_zero, smul_eq_mul, htt, hte0, mul_zero, add_zero] at h0
      have hg0 : g 0 = 0 := by linarith
      have hg1 : g 1 = 0 := by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hg0, zero_smul,
          zero_add, smul_eq_zero] at hg
        exact hg.resolve_right he_ne
      intro i; fin_cases i <;> assumption
    have hle : 2 ≤ Module.finrank ℝ (LinearMap.ker Z.mulVecLin) := by
      have hmap : LinearIndependent ℝ (fun i : Fin 2 ↦ (⟨![t, e] i, by
          fin_cases i <;> assumption⟩ : LinearMap.ker Z.mulVecLin)) := by
        rw [Fintype.linearIndependent_iff] at hli ⊢
        intro g hg; exact hli g (congrArg Subtype.val hg)
      simpa using hmap.fintype_card_le_finrank
    omega
  · intro hrank
    have hspan_lt : Submodule.span ℝ ({t} : Set (Fin 3 → ℝ)) < LinearMap.ker Z.mulVecLin := by
      refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ht_mem)) ?_
      intro heq
      have h1 : Module.finrank ℝ (Submodule.span ℝ ({t} : Set (Fin 3 → ℝ))) ≤ 1 :=
        finrank_span_le_card ({t} : Set (Fin 3 → ℝ)) |>.trans (by norm_num)
      rw [heq] at h1; omega
    obtain ⟨v, hv_ker, hv_not_span⟩ := IsConcreteLE.exists_of_lt hspan_lt
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv_ker
    have hproj_eq : spatialProj t *ᵥ v = v + minkowskiBilin t v • t := by
      ext a; fin_cases a <;>
        simp [spatialProj_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          lowerIndex_apply, minkowskiBilin_apply] <;> ring
    refine ⟨spatialProj t *ᵥ v, isSpatialVec_spatialProj_mulVec ht v, ?_, ?_⟩
    · intro hzero; apply hv_not_span; rw [Submodule.mem_span_singleton]
      refine ⟨-(minkowskiBilin t v), ?_⟩
      rw [hproj_eq] at hzero
      rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left hzero).symm
    · rw [hproj_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hv_ker, hZt, smul_zero, add_zero]

/-- Second characteristic invariant $\frac{1}{2}(Z^a{}_a Z^b{}_b - Z^a{}_b Z^b{}_a)$ of a
$3\times 3$ matrix $Z$ (`adj`, Eq. 220). -/
noncomputable def fresnelSecondInvariant (Z : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (Z.trace ^ 2 - (Z * Z).trace) / 2

theorem fresnelSecondInvariant_def (Z : Matrix (Fin 3) (Fin 3) ℝ) :
    fresnelSecondInvariant Z = (Z.trace ^ 2 - (Z * Z).trace) / 2 := by
  unfold fresnelSecondInvariant; rfl

@[simp]
theorem fresnelSecondInvariant_apply (Z : Matrix (Fin 3) (Fin 3) ℝ) :
    fresnelSecondInvariant Z =
      Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0 + (Z 0 0 * Z 2 2 - Z 0 2 * Z 2 0) +
        (Z 1 1 * Z 2 2 - Z 1 2 * Z 2 1) := by
  simp [fresnelSecondInvariant, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- For any $3\times 3$ matrix $Z$ annihilating $t^a$ on both sides, its adjugate is proportional
to $t^a t_b$ with factor $-\frac{1}{2}(Z^a{}_a Z^b{}_b - Z^a{}_b Z^b{}_a)$. -/
theorem adjugate_eq_neg_secondInvariant_smul_observer {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    {Z : Matrix (Fin 3) (Fin 3) ℝ} (hZt : Z *ᵥ t = 0) (htZ : lowerIndex t ᵥ* Z = 0) :
    Z.adjugate = -fresnelSecondInvariant Z • Matrix.vecMulVec t (lowerIndex t) := by
  have ht0 : t 0 ≠ 0 := ne_of_gt ((isTimelikeObserver_iff t).mp ht).2
  have hnorm := observer_norm_coords ht
  have hr1 : Z 1 0 * t 0 + Z 1 1 * t 1 + Z 1 2 * t 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hZt 1
  have hr2 : Z 2 0 * t 0 + Z 2 1 * t 1 + Z 2 2 * t 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hZt 2
  have hc0 : -t 0 * Z 0 0 + t 1 * Z 1 0 + t 2 * Z 2 0 = 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun htZ 0
  have hc1 : -t 0 * Z 0 1 + t 1 * Z 1 1 + t 2 * Z 2 1 = 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun htZ 1
  have hc2 : -t 0 * Z 0 2 + t 1 * Z 1 2 + t 2 * Z 2 2 = 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun htZ 2
  have hZ01 : Z 0 1 = (t 1 * Z 1 1 + t 2 * Z 2 1) / t 0 := by field_simp [ht0]; linarith
  have hZ02 : Z 0 2 = (t 1 * Z 1 2 + t 2 * Z 2 2) / t 0 := by field_simp [ht0]; linarith
  have hZ10 : Z 1 0 = -(t 1 * Z 1 1 + t 2 * Z 1 2) / t 0 := by field_simp [ht0]; linarith
  have hZ20 : Z 2 0 = -(t 1 * Z 2 1 + t 2 * Z 2 2) / t 0 := by field_simp [ht0]; linarith
  have hZ00 : Z 0 0 = (t 1 * Z 1 0 + t 2 * Z 2 0) / t 0 := by field_simp [ht0]; linarith
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.smul_apply,
      fresnelSecondInvariant_apply, Matrix.vecMulVec_apply, lowerIndex_apply, smul_eq_mul] <;>
    norm_num <;> rw [hZ00, hZ01, hZ02, hZ10, hZ20] <;> field_simp [ht0]
  · linear_combination (Z 1 1 * Z 2 2 - Z 1 2 * Z 2 1) * hnorm
  · linear_combination -((Z 1 1 * Z 2 2 - Z 1 2 * Z 2 1) * t 1) * hnorm
  · linear_combination -((Z 1 1 * Z 2 2 - Z 1 2 * Z 2 1) * t 2) * hnorm
  · linear_combination ((Z 1 1 * Z 2 2 - Z 1 2 * Z 2 1) * t 1) * hnorm
  · linear_combination -((Z 1 1 * Z 2 2 - Z 1 2 * Z 2 1) * t 1 ^ 2) * hnorm
  · linear_combination -((Z 1 1 * Z 2 2 - Z 1 2 * Z 2 1) * t 1 * t 2) * hnorm
  · linear_combination ((Z 1 1 * Z 2 2 - Z 1 2 * Z 2 1) * t 2) * hnorm
  · linear_combination -((Z 1 1 * Z 2 2 - Z 1 2 * Z 2 1) * t 1 * t 2) * hnorm
  · linear_combination -((Z 1 1 * Z 2 2 - Z 1 2 * Z 2 1) * t 2 ^ 2) * hnorm

/-- Equivalence $\mathrm{rank}(Z) \le 1 \iff \frac{1}{2}(Z^a{}_a Z^b{}_b - Z^a{}_b Z^b{}_a) = 0$
for the generalized Fresnel matrix (`adj`, Eq. 220). -/
theorem rank_le_one_iff_secondInvariant_eq_zero {t : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    {Z : Matrix (Fin 3) (Fin 3) ℝ} (hZt : Z *ᵥ t = 0) (htZ : lowerIndex t ᵥ* Z = 0) :
    Z.rank ≤ 1 ↔ fresnelSecondInvariant Z = 0 := by
  have hadj_iff : Z.adjugate = 0 ↔ Z.rank ≤ 1 := by
    rw [Matrix.adjugate_eq_zero_iff]; simp only [Fintype.card_fin]; omega
  rw [← hadj_iff, adjugate_eq_neg_secondInvariant_smul_observer ht hZt htZ]
  have houter_ne : Matrix.vecMulVec t (lowerIndex t) ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    have ht0 : t 0 ≠ 0 := ne_of_gt ((isTimelikeObserver_iff t).mp ht).2
    simp only [Matrix.vecMulVec_apply, Matrix.zero_apply, lowerIndex_apply,
      Matrix.cons_val_zero, neg_mul] at h00
    exact ht0 (by nlinarith)
  rw [neg_smul, neg_eq_zero, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_right houter_ne, fun h ↦ Or.inl h⟩

/-! ### Section III: Phase Velocities and One-Way Propagation -/

/-- Dispersion coefficient $\alpha = \frac{1}{2}(\tilde{\mathfrak{A}}^a{}_a
\tilde{\mathfrak{A}}^b{}_b - \tilde{\mathfrak{A}}^a{}_b \tilde{\mathfrak{A}}^b{}_a)$
(Eq. 229). -/
noncomputable def dispAlpha (Atilde : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  fresnelSecondInvariant Atilde

theorem dispAlpha_def (Atilde : Matrix (Fin 3) (Fin 3) ℝ) :
    dispAlpha Atilde = fresnelSecondInvariant Atilde := by
  unfold dispAlpha; rfl

/-- Dispersion coefficient $\beta = \tilde{\mathfrak{A}}^a{}_b A^b{}_a -
\tilde{\mathfrak{A}}^a{}_a A^b{}_b$ (Eq. 230). -/
def dispBeta (Atilde : Matrix (Fin 3) (Fin 3) ℝ) (Btilde Ctilde phat : Fin 3 → ℝ) : ℝ :=
  let A := magnetoElectricMixed Btilde Ctilde phat
  (Atilde * A).trace - Atilde.trace * A.trace

theorem dispBeta_def (Atilde : Matrix (Fin 3) (Fin 3) ℝ) (Btilde Ctilde phat : Fin 3 → ℝ) :
    dispBeta Atilde Btilde Ctilde phat =
      (Atilde * magnetoElectricMixed Btilde Ctilde phat).trace -
        Atilde.trace * (magnetoElectricMixed Btilde Ctilde phat).trace := by
  unfold dispBeta; rfl

/-- Dispersion coefficient
$\gamma = \tilde{\mathfrak{D}}\,\tilde{\mathfrak{A}}_{ab}\hat{q}^a\hat{q}^b -
\frac{1}{2}(A^a{}_a A^b{}_b - A^a{}_b A^b{}_a)$ (Eq. 231). -/
noncomputable def dispGamma (Atilde : Matrix (Fin 3) (Fin 3) ℝ) (Btilde Ctilde : Fin 3 → ℝ)
    (Dtilde : ℝ) (qhat phat : Fin 3 → ℝ) : ℝ :=
  Dtilde * (∑ a : Fin 3, ∑ b : Fin 3, lowerIndex qhat a * Atilde a b * qhat b) -
    fresnelSecondInvariant (magnetoElectricMixed Btilde Ctilde phat)

theorem dispGamma_def (Atilde : Matrix (Fin 3) (Fin 3) ℝ) (Btilde Ctilde : Fin 3 → ℝ)
    (Dtilde : ℝ) (qhat phat : Fin 3 → ℝ) :
    dispGamma Atilde Btilde Ctilde Dtilde qhat phat =
      Dtilde * (∑ a : Fin 3, ∑ b : Fin 3, lowerIndex qhat a * Atilde a b * qhat b) -
        fresnelSecondInvariant (magnetoElectricMixed Btilde Ctilde phat) := by
  unfold dispGamma; rfl

private lemma spatial_trace_eq_dir_sum {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) {Atilde : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsSpatialTensor t Atilde) :
    Atilde.trace =
      (∑ a : Fin 3, ∑ b : Fin 3, lowerIndex qhat a * Atilde a b * qhat b) +
        (∑ a : Fin 3, ∑ b : Fin 3,
          lowerIndex (orthWaveDir t qhat) a * Atilde a b * orthWaveDir t qhat b) := by
  have hmul : spatialProj t * Atilde = Atilde := by
    ext a b
    have h0 := congrFun ((isSpatialTensor_iff t Atilde).mp hA).1 b
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h0
    simp only [Matrix.mul_apply, spatialProj_apply, add_mul, Finset.sum_add_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc,
      ← Finset.mul_sum, h0, mul_zero, add_zero]
  conv_lhs => rw [← hmul, spatialProj_eq_waveBasis ht hq, Matrix.add_mul, Matrix.trace_add]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
  congr 1 <;> rw [Finset.sum_comm] <;> refine Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ by ring

private noncomputable def secondInvBilin (X Y : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (X.trace * Y.trace - (X * Y).trace) / 2

private lemma secondInvBilin_symm (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    secondInvBilin X Y = secondInvBilin Y X := by
  unfold secondInvBilin; rw [mul_comm X.trace Y.trace, Matrix.trace_mul_comm]

private lemma secondInvBilin_add_left (X₁ X₂ Y : Matrix (Fin 3) (Fin 3) ℝ) :
    secondInvBilin (X₁ + X₂) Y = secondInvBilin X₁ Y + secondInvBilin X₂ Y := by
  unfold secondInvBilin; rw [Matrix.trace_add, Matrix.add_mul, Matrix.trace_add]; ring

private lemma secondInvBilin_sub_left (X₁ X₂ Y : Matrix (Fin 3) (Fin 3) ℝ) :
    secondInvBilin (X₁ - X₂) Y = secondInvBilin X₁ Y - secondInvBilin X₂ Y := by
  unfold secondInvBilin; rw [Matrix.trace_sub, Matrix.sub_mul, Matrix.trace_sub]; ring

private lemma secondInvBilin_smul_left (c : ℝ) (X Y : Matrix (Fin 3) (Fin 3) ℝ) :
    secondInvBilin (c • X) Y = c * secondInvBilin X Y := by
  unfold secondInvBilin
  rw [Matrix.trace_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; ring

private lemma secondInvBilin_bilinear (c₁ c₂ c₃ : ℝ) (X₁ X₂ X₃ : Matrix (Fin 3) (Fin 3) ℝ) :
    secondInvBilin (c₁ • X₁ + c₂ • X₂ - c₃ • X₃) (c₁ • X₁ + c₂ • X₂ - c₃ • X₃) =
      c₁ ^ 2 * secondInvBilin X₁ X₁ + 2 * c₁ * c₂ * secondInvBilin X₁ X₂ +
        c₂ ^ 2 * secondInvBilin X₂ X₂ - 2 * c₁ * c₃ * secondInvBilin X₁ X₃ -
        2 * c₂ * c₃ * secondInvBilin X₂ X₃ + c₃ ^ 2 * secondInvBilin X₃ X₃ := by
  have expandL : ∀ Y, secondInvBilin (c₁ • X₁ + c₂ • X₂ - c₃ • X₃) Y =
      c₁ * secondInvBilin X₁ Y + c₂ * secondInvBilin X₂ Y - c₃ * secondInvBilin X₃ Y := fun Y ↦ by
    rw [secondInvBilin_sub_left, secondInvBilin_add_left, secondInvBilin_smul_left,
      secondInvBilin_smul_left, secondInvBilin_smul_left]
  have expandR : ∀ X, secondInvBilin X (c₁ • X₁ + c₂ • X₂ - c₃ • X₃) =
      c₁ * secondInvBilin X X₁ + c₂ * secondInvBilin X X₂ - c₃ * secondInvBilin X X₃ := fun X ↦ by
    rw [secondInvBilin_symm, expandL, secondInvBilin_symm X₁, secondInvBilin_symm X₂,
      secondInvBilin_symm X₃]
  rw [expandL, expandR X₁, expandR X₂, expandR X₃, secondInvBilin_symm X₂ X₁,
    secondInvBilin_symm X₃ X₁, secondInvBilin_symm X₃ X₂]; ring

/-- Exact quartic-to-quadratic factorization of the generalized Fresnel second invariant:
$\frac{1}{2}(Z^a{}_a Z^b{}_b - Z^a{}_b Z^b{}_a) =
v_\varphi^2(\alpha v_\varphi^2 - \beta v_\varphi - \gamma)$ (`ph_vel`, Eq. 225). -/
theorem fresnel_quartic_factorization {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) {Atilde : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsSpatialTensor t Atilde)
    (Btilde Ctilde : Fin 3 → ℝ) (Dtilde v_ph : ℝ) :
    let phat := orthWaveDir t qhat
    let Z := fresnelMatrix Atilde Btilde Ctilde Dtilde phat v_ph
    let alpha := dispAlpha Atilde
    let beta := dispBeta Atilde Btilde Ctilde phat
    let gamma := dispGamma Atilde Btilde Ctilde Dtilde qhat phat
    fresnelSecondInvariant Z = v_ph ^ 2 * (alpha * v_ph ^ 2 - beta * v_ph - gamma) := by
  intro phat Z alpha beta gamma
  let M : Matrix (Fin 3) (Fin 3) ℝ := magnetoElectricMixed Btilde Ctilde phat
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vecMulVec phat (lowerIndex phat)
  have hp_norm : ∑ a : Fin 3, lowerIndex phat a * phat a = 1 := by
    rw [lowerIndex_dot]; exact orthWaveDir_norm ht hq
  have hP_tr : P.trace = 1 := by
    simpa [P, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, mul_comm] using hp_norm
  have hinvPP : secondInvBilin P P = 0 := by
    have hPP : P * P = P := by
      ext a b
      simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three] at hp_norm ⊢
      linear_combination (phat a * lowerIndex phat b) * hp_norm
    unfold secondInvBilin; rw [hPP, hP_tr]; ring
  have hinvMP : secondInvBilin M P = 0 := by
    have hMP_tr : (M * P).trace = M.trace := by
      simp only [M, P, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        magnetoElectricMixed_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three] at hp_norm ⊢
      linear_combination (Btilde 0 * lowerIndex phat 0 + Btilde 1 * lowerIndex phat 1 +
        Btilde 2 * lowerIndex phat 2 - (phat 0 * Ctilde 0 + phat 1 * Ctilde 1 +
        phat 2 * Ctilde 2)) * hp_norm
    unfold secondInvBilin; rw [hP_tr, hMP_tr]; ring
  have h2AP : 2 * secondInvBilin Atilde P =
      ∑ a : Fin 3, ∑ b : Fin 3, lowerIndex qhat a * Atilde a b * qhat b := by
    have hAP_tr : (Atilde * P).trace =
        ∑ a : Fin 3, ∑ b : Fin 3, lowerIndex phat a * Atilde a b * phat b := by
      simp only [P, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    unfold secondInvBilin
    rw [hP_tr, mul_one, hAP_tr, spatial_trace_eq_dir_sum ht hq hA]; ring
  have hAM : secondInvBilin Atilde M = -beta / 2 := by
    unfold secondInvBilin; simp only [beta, dispBeta, M]; ring
  have hAP : secondInvBilin Atilde P =
      (∑ a : Fin 3, ∑ b : Fin 3, lowerIndex qhat a * Atilde a b * qhat b) / 2 := by linarith [h2AP]
  have hself : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, secondInvBilin X X = fresnelSecondInvariant X :=
    fun X ↦ by simp [secondInvBilin, fresnelSecondInvariant, sq]
  have hZ_eq : fresnelSecondInvariant Z =
      secondInvBilin ((v_ph ^ 2) • Atilde + v_ph • M - Dtilde • P)
        ((v_ph ^ 2) • Atilde + v_ph • M - Dtilde • P) := by
    rw [hself]; rfl
  rw [hZ_eq, secondInvBilin_bilinear, hinvPP, hinvMP, hself Atilde, hself M, hAM, hAP]
  simp only [alpha, dispAlpha, gamma, dispGamma]; ring

/-- Upper phase velocity root $v_\varphi^+ = \frac{\beta + \sqrt{\beta^2 + 4\alpha\gamma}}{2\alpha}$
(Eq. 238). -/
noncomputable def phaseSpeedPlus (alpha beta gamma : ℝ) : ℝ :=
  (beta + Real.sqrt (beta ^ 2 + 4 * alpha * gamma)) / (2 * alpha)

theorem phaseSpeedPlus_def (alpha beta gamma : ℝ) :
    phaseSpeedPlus alpha beta gamma =
      (beta + Real.sqrt (beta ^ 2 + 4 * alpha * gamma)) / (2 * alpha) := by
  unfold phaseSpeedPlus; rfl

/-- Lower phase velocity root $v_\varphi^- = \frac{\beta - \sqrt{\beta^2 + 4\alpha\gamma}}{2\alpha}$
(Eq. 238). -/
noncomputable def phaseSpeedMinus (alpha beta gamma : ℝ) : ℝ :=
  (beta - Real.sqrt (beta ^ 2 + 4 * alpha * gamma)) / (2 * alpha)

theorem phaseSpeedMinus_def (alpha beta gamma : ℝ) :
    phaseSpeedMinus alpha beta gamma =
      (beta - Real.sqrt (beta ^ 2 + 4 * alpha * gamma)) / (2 * alpha) := by
  unfold phaseSpeedMinus; rfl

/-- Quadratic roots characterization for $\alpha v_\varphi^2 - \beta v_\varphi - \gamma = 0$
(`eq_v_ph`, Eq. 238). -/
theorem phaseSpeed_roots_iff {alpha beta gamma : ℝ} (halpha : alpha ≠ 0)
    (hdisc : 0 ≤ beta ^ 2 + 4 * alpha * gamma) (v : ℝ) :
    alpha * v ^ 2 - beta * v - gamma = 0 ↔
      v = phaseSpeedPlus alpha beta gamma ∨ v = phaseSpeedMinus alpha beta gamma := by
  have hd : discrim alpha (-beta) (-gamma) = beta ^ 2 + 4 * alpha * gamma := by simp [discrim]
  have hs : discrim alpha (-beta) (-gamma) =
      Real.sqrt (discrim alpha (-beta) (-gamma)) *
        Real.sqrt (discrim alpha (-beta) (-gamma)) := by
    rw [hd, ← sq, Real.sq_sqrt hdisc]
  have hq := quadratic_eq_zero_iff halpha hs v
  rw [hd] at hq
  have hpoly : alpha * (v * v) + -beta * v + -gamma = alpha * v ^ 2 - beta * v - gamma := by ring
  rw [← hpoly, hq]; simp only [phaseSpeedPlus, phaseSpeedMinus, neg_neg]

theorem phaseSpeedPlus_add_phaseSpeedMinus {alpha beta gamma : ℝ} (halpha : alpha ≠ 0) :
    phaseSpeedPlus alpha beta gamma + phaseSpeedMinus alpha beta gamma = beta / alpha := by
  simp only [phaseSpeedPlus, phaseSpeedMinus]; field_simp [halpha]; ring

theorem phaseSpeedPlus_mul_phaseSpeedMinus {alpha beta gamma : ℝ} (halpha : alpha ≠ 0)
    (hdisc : 0 ≤ beta ^ 2 + 4 * alpha * gamma) :
    phaseSpeedPlus alpha beta gamma * phaseSpeedMinus alpha beta gamma = -gamma / alpha := by
  simp only [phaseSpeedPlus, phaseSpeedMinus]
  have hsq : Real.sqrt (beta ^ 2 + 4 * alpha * gamma) ^ 2 = beta ^ 2 + 4 * alpha * gamma :=
    Real.sq_sqrt hdisc
  field_simp [halpha]; linear_combination -hsq

/-- Under spatial inversion $\hat{q}^a \mapsto -\hat{q}^a$, $\beta \mapsto -\beta$ while
$\alpha, \gamma$ are invariant, hence $v_\varphi^\pm \mapsto -v_\varphi^\mp$ (Eq. 246). -/
theorem dispBeta_spatialInversion (Atilde : Matrix (Fin 3) (Fin 3) ℝ)
    (Btilde Ctilde : Fin 3 → ℝ) (t qhat : Fin 3 → ℝ) :
    dispBeta Atilde Btilde Ctilde (orthWaveDir t (-qhat)) =
      -dispBeta Atilde Btilde Ctilde (orthWaveDir t qhat) := by
  rw [orthWaveDir_neg]
  simp [dispBeta, magnetoElectricMixed_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three,
    lowerIndex_apply]; ring

theorem dispGamma_spatialInversion (Atilde : Matrix (Fin 3) (Fin 3) ℝ)
    (Btilde Ctilde : Fin 3 → ℝ) (Dtilde : ℝ) (t qhat : Fin 3 → ℝ) :
    dispGamma Atilde Btilde Ctilde Dtilde (-qhat) (orthWaveDir t (-qhat)) =
      dispGamma Atilde Btilde Ctilde Dtilde qhat (orthWaveDir t qhat) := by
  rw [orthWaveDir_neg]
  simp [dispGamma, fresnelSecondInvariant_apply, magnetoElectricMixed_apply, Fin.sum_univ_three,
    lowerIndex_apply]; ring

theorem phaseSpeed_spatialInversion (alpha beta gamma : ℝ) :
    phaseSpeedPlus alpha (-beta) gamma = -phaseSpeedMinus alpha beta gamma ∧
      phaseSpeedMinus alpha (-beta) gamma = -phaseSpeedPlus alpha beta gamma := by
  simp only [phaseSpeedPlus, phaseSpeedMinus, neg_sq]; constructor <;> ring

/-- When magneto-electric cross terms vanish ($\tilde{\mathfrak{B}}^a = 0$ and
$\tilde{\mathfrak{C}}_a = 0$), $\beta = 0$ and the phase velocities are reflection-symmetric
$v_\varphi^+ = -v_\varphi^-$ (Section III, line 248). -/
theorem dispBeta_eq_zero_of_no_magnetoelectric (Atilde : Matrix (Fin 3) (Fin 3) ℝ)
    (phat : Fin 3 → ℝ) :
    dispBeta Atilde 0 0 phat = 0 := by
  simp [dispBeta, magnetoElectricMixed_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]

theorem phaseSpeed_symm_of_beta_eq_zero (alpha gamma : ℝ) :
    phaseSpeedPlus alpha 0 gamma = -phaseSpeedMinus alpha 0 gamma := by
  simp only [phaseSpeedPlus, phaseSpeedMinus]; ring

/-- Linear isotropic dielectric specialization:
$\mathfrak{A}^a{}_b = \varepsilon h^a{}_b$, $\mathfrak{B}^a = 0$, $\mathfrak{C}_a = 0$,
$\mathfrak{D} = 1/\mu$ yields $v_\varphi^2 = (\mu \varepsilon)^{-1}$ (Section III, line 248). -/
theorem linearIsotropic_dispersion_iff {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) {eps mu : ℝ} (heps : eps ≠ 0) (hmu : mu ≠ 0) (v_ph : ℝ) :
    let phat := orthWaveDir t qhat
    let Atilde := eps • spatialProj t
    let alpha := dispAlpha Atilde
    let beta := dispBeta Atilde 0 0 phat
    let gamma := dispGamma Atilde 0 0 (1 / mu) qhat phat
    alpha * v_ph ^ 2 - beta * v_ph - gamma = 0 ↔ v_ph ^ 2 = (mu * eps)⁻¹ := by
  have htr_h : (spatialProj t).trace = 2 := by
    have htn := observer_norm_coords ht
    simp [Matrix.trace, spatialProj_apply, lowerIndex_apply, Fin.sum_univ_three]; linarith
  have htr_h2 : (spatialProj t * spatialProj t).trace = 2 := by
    rw [spatialProj_mul_self ht, htr_h]
  have halpha : dispAlpha (eps • spatialProj t) = eps ^ 2 := by
    simp only [dispAlpha, fresnelSecondInvariant, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, htr_h, htr_h2]; ring
  have hbeta := dispBeta_eq_zero_of_no_magnetoelectric (eps • spatialProj t) (orthWaveDir t qhat)
  have hAqq : (∑ a : Fin 3, ∑ b : Fin 3,
      lowerIndex qhat a * (eps • spatialProj t) a b * qhat b) = eps := by
    have hqn := waveDir_norm_coords hq
    have htq := spatial_orth_coords ((isWaveDir_iff t qhat).mp hq).1
    simp [Fin.sum_univ_three]
    linear_combination eps * hqn + (eps * (-t 0 * qhat 0 + t 1 * qhat 1 + t 2 * qhat 2)) * htq
  have hgamma : dispGamma (eps • spatialProj t) 0 0 (1 / mu) qhat (orthWaveDir t qhat) =
      eps / mu := by
    have hME0 : magnetoElectricMixed 0 0 (orthWaveDir t qhat) = 0 := by ext a b; simp
    simp only [dispGamma, hAqq, hME0, one_div, fresnelSecondInvariant, Matrix.trace_zero,
      mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    ring
  dsimp only; rw [halpha, hbeta, hgamma]
  constructor
  · intro h
    have h2 := (mul_eq_zero.mp (show eps * (eps * v_ph ^ 2 - 1 / mu) = 0 by
      linear_combination h)).resolve_left heps
    field_simp [heps, hmu] at h2 ⊢; linarith
  · intro h
    have h2 : eps * v_ph ^ 2 - 1 / mu = 0 := by rw [h]; field_simp [heps, hmu]; ring
    linear_combination eps * h2

/-- One-way propagation condition $-\beta^2 < 4\alpha\gamma < 0$ (`bir_cond`, Eq. 253). -/
def oneWayCondition (alpha beta gamma : ℝ) : Prop :=
  -beta ^ 2 < 4 * alpha * gamma ∧ 4 * alpha * gamma < 0

theorem oneWayCondition_iff (alpha beta gamma : ℝ) :
    oneWayCondition alpha beta gamma ↔ -beta ^ 2 < 4 * alpha * gamma ∧ 4 * alpha * gamma < 0 := by
  unfold oneWayCondition; rfl

/-- Equivalence between $-\beta^2 < 4\alpha\gamma < 0$ (`bir_cond`) and having two distinct real
roots $v_\varphi^+ \neq v_\varphi^-$ of the same strict sign ($v_\varphi^+ v_\varphi^- > 0$). -/
theorem oneWayCondition_iff_same_strict_sign {alpha beta gamma : ℝ} (halpha : alpha ≠ 0) :
    oneWayCondition alpha beta gamma ↔
      0 < beta ^ 2 + 4 * alpha * gamma ∧
        phaseSpeedPlus alpha beta gamma ≠ phaseSpeedMinus alpha beta gamma ∧
        0 < phaseSpeedPlus alpha beta gamma * phaseSpeedMinus alpha beta gamma := by
  constructor
  · rintro ⟨h1, h2⟩
    have hdisc : 0 < beta ^ 2 + 4 * alpha * gamma := by linarith
    refine ⟨hdisc, ?_, ?_⟩
    · simp only [phaseSpeedPlus, phaseSpeedMinus, ne_eq,
        div_eq_div_iff (mul_ne_zero two_ne_zero halpha) (mul_ne_zero two_ne_zero halpha)]
      intro heq
      have h' : 4 * alpha * Real.sqrt (beta ^ 2 + 4 * alpha * gamma) = 0 := by
        linear_combination heq
      rcases mul_eq_zero.mp h' with h4a | hs
      · exact absurd h4a (mul_ne_zero (by norm_num) halpha)
      · linarith [Real.sqrt_pos.mpr hdisc]
    · rw [phaseSpeedPlus_mul_phaseSpeedMinus halpha hdisc.le,
        show -gamma / alpha = (-4 * alpha * gamma) / (4 * alpha ^ 2) by field_simp [halpha]]
      exact div_pos (by linarith) (by positivity)
  · rintro ⟨hdisc, _, hprod⟩
    rw [phaseSpeedPlus_mul_phaseSpeedMinus halpha hdisc.le,
      show -gamma / alpha = (-4 * alpha * gamma) / (4 * alpha ^ 2) by field_simp [halpha],
      div_pos_iff] at hprod
    rcases hprod with ⟨hnum, _⟩ | ⟨_, hden⟩
    · exact ⟨by linarith, by linarith⟩
    · exact absurd hden (not_lt.mpr (by positivity))

/-! ### Section IV: Polarization -/

/-- Wave-polarization vector $e^a = a_1 \hat{q}^a + a_2 \hat{p}^a$ expanded in the spatial
orthonormal wave basis (Eq. 261). -/
def polarizationVec (a1 a2 : ℝ) (qhat phat : Fin 3 → ℝ) : Fin 3 → ℝ :=
  a1 • qhat + a2 • phat

@[simp]
theorem polarizationVec_apply (a1 a2 : ℝ) (qhat phat : Fin 3 → ℝ) (i : Fin 3) :
    polarizationVec a1 a2 qhat phat i = a1 * qhat i + a2 * phat i := by
  simp [polarizationVec]

theorem isSpatialVec_polarizationVec {t qhat phat : Fin 3 → ℝ}
    (hq : IsSpatialVec t qhat) (hp : IsSpatialVec t phat) (a1 a2 : ℝ) :
    IsSpatialVec t (polarizationVec a1 a2 qhat phat) := by
  have hq' := spatial_orth_coords hq; have hp' := spatial_orth_coords hp
  simp only [isSpatialVec_iff, minkowskiBilin_apply, polarizationVec_apply]
  linear_combination a1 * hq' + a2 * hp'

/-- Gauss's law contraction $(v_\varphi \tilde{\mathfrak{A}}^a{}_b + A^a{}_b)\hat{q}_a e^b$
for $e^b = a_1 \hat{q}^b + a_2 \hat{p}^b$ (Section IV, lines 263–267). -/
theorem gauss_polarization_linear_rel {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) (Atilde : Matrix (Fin 3) (Fin 3) ℝ) (Btilde Ctilde : Fin 3 → ℝ)
    (v_ph a1 a2 : ℝ) :
    let phat := orthWaveDir t qhat
    let e := polarizationVec a1 a2 qhat phat
    (∑ a : Fin 3, ∑ b : Fin 3,
      (v_ph * Atilde a b + magnetoElectricMixed Btilde Ctilde phat a b) *
        lowerIndex qhat a * e b) =
      a1 * (v_ph * ∑ a : Fin 3, ∑ b : Fin 3, lowerIndex qhat a * Atilde a b * qhat b) +
        a2 * (v_ph * (∑ a : Fin 3, ∑ b : Fin 3, lowerIndex qhat a * Atilde a b * phat b) +
          minkowskiBilin Btilde qhat) := by
  intro phat e
  have hp_norm : ∑ b : Fin 3, lowerIndex phat b * phat b = 1 := by
    rw [lowerIndex_dot]; exact orthWaveDir_norm ht hq
  have hpq : ∑ b : Fin 3, lowerIndex phat b * qhat b = 0 := by
    rw [lowerIndex_dot]; exact orthWaveDir_dot_waveDir t qhat
  have hqp : ∑ a : Fin 3, lowerIndex qhat a * phat a = 0 := by
    rw [lowerIndex_dot, minkowskiBilin_comm]; exact orthWaveDir_dot_waveDir t qhat
  simp only [Fin.sum_univ_three, e, polarizationVec_apply, magnetoElectricMixed_apply,
    minkowskiBilin_apply] at hp_norm hpq hqp ⊢
  simp only [lowerIndex_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hp_norm hpq hqp ⊢
  norm_num at hp_norm hpq hqp ⊢
  linear_combination
    a1 * (-Btilde 0 * qhat 0 + Btilde 1 * qhat 1 + Btilde 2 * qhat 2) * hpq +
    a2 * (-Btilde 0 * qhat 0 + Btilde 1 * qhat 1 + Btilde 2 * qhat 2) * hp_norm -
    (Ctilde 0 * (a1 * qhat 0 + a2 * phat 0) + Ctilde 1 * (a1 * qhat 1 + a2 * phat 1) +
      Ctilde 2 * (a1 * qhat 2 + a2 * phat 2)) * hqp

/-- Polarization amplitude ratio from Gauss's law (`polar_coef_relat`, Eq. 266):
$a_1 = -\frac{v_\varphi \tilde{\mathfrak{A}}_{ab}\hat{q}^a\hat{p}^b +
\tilde{\mathfrak{B}}_a\hat{q}^a}
{v_\varphi \tilde{\mathfrak{A}}_{ab}\hat{q}^a\hat{q}^b}\,a_2$
for $v_\varphi \neq 0$ and $\tilde{\mathfrak{A}}_{ab}\hat{q}^a\hat{q}^b \neq 0$. -/
theorem polar_coef_relat {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t) (hq : IsWaveDir t qhat)
    {Atilde : Matrix (Fin 3) (Fin 3) ℝ} {Btilde Ctilde : Fin 3 → ℝ} {v_ph a1 a2 : ℝ}
    (hv : v_ph ≠ 0)
    (hAqq : (∑ a : Fin 3, ∑ b : Fin 3, lowerIndex qhat a * Atilde a b * qhat b) ≠ 0) :
    let phat := orthWaveDir t qhat
    let e := polarizationVec a1 a2 qhat phat
    (∑ a : Fin 3, ∑ b : Fin 3,
      (v_ph * Atilde a b + magnetoElectricMixed Btilde Ctilde phat a b) *
        lowerIndex qhat a * e b) = 0 ↔
      a1 = -((v_ph * (∑ a : Fin 3, ∑ b : Fin 3, lowerIndex qhat a * Atilde a b * phat b) +
        minkowskiBilin Btilde qhat) /
        (v_ph * ∑ a : Fin 3, ∑ b : Fin 3, lowerIndex qhat a * Atilde a b * qhat b)) * a2 := by
  dsimp only; rw [gauss_polarization_linear_rel ht hq]
  have hden := mul_ne_zero hv hAqq
  constructor
  · intro h; field_simp [hden]; linarith
  · intro h; rw [h]; field_simp [hden]; ring

/-- Transversality predicate $e^a \perp \hat{q}^a$, i.e. $\eta_{ab} \hat{q}^a e^b = 0$
(`pol_lin_iso_diel`, Eq. 273). -/
def IsTransverseWave (qhat e : Fin 3 → ℝ) : Prop := minkowskiBilin qhat e = 0

theorem isTransverseWave_iff (qhat e : Fin 3 → ℝ) :
    IsTransverseWave qhat e ↔ minkowskiBilin qhat e = 0 := by
  unfold IsTransverseWave; rfl

theorem isTransverseWave_iff_a1_eq_zero {t qhat : Fin 3 → ℝ} (hq : IsWaveDir t qhat)
    (a1 a2 : ℝ) :
    IsTransverseWave qhat (polarizationVec a1 a2 qhat (orthWaveDir t qhat)) ↔ a1 = 0 := by
  have hqn := waveDir_norm_coords hq; have hpq := orthWaveDir_dot_coords t qhat
  have hid : minkowskiBilin qhat (polarizationVec a1 a2 qhat (orthWaveDir t qhat)) = a1 := by
    simp [minkowskiBilin_apply]; linear_combination a1 * hqn + a2 * hpq
  simp [isTransverseWave_iff, hid]

/-- Equivalent algebraic condition for a wave with $a_2 \neq 0$ to be transversal (Eq. 277). -/
theorem transverse_wave_iff {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) {Atilde : Matrix (Fin 3) (Fin 3) ℝ} {Btilde Ctilde : Fin 3 → ℝ}
    {v_ph a1 a2 : ℝ} (hv : v_ph ≠ 0)
    (hAqq : (∑ a : Fin 3, ∑ b : Fin 3, lowerIndex qhat a * Atilde a b * qhat b) ≠ 0)
    (ha2 : a2 ≠ 0)
    (hgauss : (∑ a : Fin 3, ∑ b : Fin 3,
      (v_ph * Atilde a b + magnetoElectricMixed Btilde Ctilde (orthWaveDir t qhat) a b) *
        lowerIndex qhat a * polarizationVec a1 a2 qhat (orthWaveDir t qhat) b) = 0) :
    IsTransverseWave qhat (polarizationVec a1 a2 qhat (orthWaveDir t qhat)) ↔
      v_ph * (∑ a : Fin 3, ∑ b : Fin 3,
        lowerIndex qhat a * Atilde a b * orthWaveDir t qhat b) +
        minkowskiBilin Btilde qhat = 0 := by
  rw [isTransverseWave_iff_a1_eq_zero hq, (polar_coef_relat ht hq hv hAqq).mp hgauss]
  have hden := mul_ne_zero hv hAqq
  simp only [neg_eq_zero, mul_eq_zero, div_eq_zero_iff, ha2, hden, or_false]

/-- Waves in a linear isotropic dielectric ($\tilde{\mathfrak{A}}^a{}_b = \varepsilon h^a{}_b$,
$\tilde{\mathfrak{B}}^a = 0$) are always transversal (`pol_lin_iso_diel`, line 279). -/
theorem pol_lin_iso_diel {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) {eps v_ph a1 a2 : ℝ} (heps : eps ≠ 0) (hv : v_ph ≠ 0)
    (Ctilde : Fin 3 → ℝ)
    (hgauss : (∑ a : Fin 3, ∑ b : Fin 3,
      (v_ph * (eps • spatialProj t) a b +
        magnetoElectricMixed 0 Ctilde (orthWaveDir t qhat) a b) *
        lowerIndex qhat a * polarizationVec a1 a2 qhat (orthWaveDir t qhat) b) = 0) :
    IsTransverseWave qhat (polarizationVec a1 a2 qhat (orthWaveDir t qhat)) := by
  have hqn := waveDir_norm_coords hq
  have htq := spatial_orth_coords ((isWaveDir_iff t qhat).mp hq).1
  have hpq := orthWaveDir_dot_coords t qhat
  have hAqq : (∑ a : Fin 3, ∑ b : Fin 3, lowerIndex qhat a * (eps • spatialProj t) a b * qhat b) =
      eps := by
    simp [Fin.sum_univ_three]
    linear_combination eps * hqn + (eps * (-t 0 * qhat 0 + t 1 * qhat 1 + t 2 * qhat 2)) * htq
  have hAqp : (∑ a : Fin 3, ∑ b : Fin 3,
      lowerIndex qhat a * (eps • spatialProj t) a b * orthWaveDir t qhat b) = 0 := by
    simp [Fin.sum_univ_three]
    linear_combination eps * hpq +
      (eps * (-t 0 * orthWaveDir t qhat 0 + t 1 * orthWaveDir t qhat 1 +
        t 2 * orthWaveDir t qhat 2)) * htq
  rw [isTransverseWave_iff_a1_eq_zero hq,
    (polar_coef_relat ht hq hv (by rw [hAqq]; exact heps)).mp hgauss, hAqp]
  simp

/-- Longitudinality predicate $e^a \parallel \hat{q}^a$, i.e. $\eta_{ab} \hat{p}^a e^b = 0$
(Section IV, line 279). -/
def IsLongitudinalWave (phat e : Fin 3 → ℝ) : Prop := minkowskiBilin phat e = 0

theorem isLongitudinalWave_iff (phat e : Fin 3 → ℝ) :
    IsLongitudinalWave phat e ↔ minkowskiBilin phat e = 0 := by
  unfold IsLongitudinalWave; rfl

theorem isLongitudinalWave_iff_a2_eq_zero {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) (a1 a2 : ℝ) :
    IsLongitudinalWave (orthWaveDir t qhat) (polarizationVec a1 a2 qhat (orthWaveDir t qhat)) ↔
      a2 = 0 := by
  have hpn := orthWaveDir_norm_coords ht hq; have hpq := orthWaveDir_dot_coords t qhat
  have hid : minkowskiBilin (orthWaveDir t qhat)
      (polarizationVec a1 a2 qhat (orthWaveDir t qhat)) = a2 := by
    simp [minkowskiBilin_apply]; linear_combination a1 * hpq + a2 * hpn
  simp [isLongitudinalWave_iff, hid]

/-- Longitudinal propagation ($a_2 = 0$ with $a_1 \neq 0$ and $v_\varphi \neq 0$) forces
$\tilde{\mathfrak{A}}_{ab} \hat{q}^a \hat{q}^b = 0$ (Eq. 281). -/
theorem longitudinal_wave_cond {t qhat : Fin 3 → ℝ} (ht : IsTimelikeObserver t)
    (hq : IsWaveDir t qhat) {Atilde : Matrix (Fin 3) (Fin 3) ℝ} {Btilde Ctilde : Fin 3 → ℝ}
    {v_ph a1 a2 : ℝ} (hv : v_ph ≠ 0) (ha1 : a1 ≠ 0)
    (hlong : IsLongitudinalWave (orthWaveDir t qhat)
      (polarizationVec a1 a2 qhat (orthWaveDir t qhat)))
    (hgauss : (∑ a : Fin 3, ∑ b : Fin 3,
      (v_ph * Atilde a b + magnetoElectricMixed Btilde Ctilde (orthWaveDir t qhat) a b) *
        lowerIndex qhat a * polarizationVec a1 a2 qhat (orthWaveDir t qhat) b) = 0) :
    (∑ a : Fin 3, ∑ b : Fin 3, lowerIndex qhat a * Atilde a b * qhat b) = 0 := by
  have ha2 := (isLongitudinalWave_iff_a2_eq_zero ht hq a1 a2).mp hlong
  rw [gauss_polarization_linear_rel ht hq, ha2] at hgauss
  simp only [zero_mul, add_zero, mul_eq_zero, ha1, hv, false_or] at hgauss
  exact hgauss

/-- Non-degenerate intended-domain witness: an anisotropic magneto-electric medium in the rest
frame exhibiting one-way propagation ($-\beta^2 < 4\alpha\gamma < 0$), two distinct negative phase
velocities, rank-one Fresnel matrix with vanishing second invariant, and a transverse spatial
polarization eigenvector. -/
theorem non_degenerate_magneto_electric_witness :
    let t := stdObserver
    let qhat : Fin 3 → ℝ := ![0, 1, 0]
    let phat := orthWaveDir t qhat
    let Atilde : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, 4]
    let Btilde : Fin 3 → ℝ := ![0, 0, -2]
    let Ctilde : Fin 3 → ℝ := ![0, 0, 2]
    let Dtilde : ℝ := -1 / 8
    let alpha := dispAlpha Atilde
    let beta := dispBeta Atilde Btilde Ctilde phat
    let gamma := dispGamma Atilde Btilde Ctilde Dtilde qhat phat
    let v := phaseSpeedPlus alpha beta gamma
    let Z := fresnelMatrix Atilde Btilde Ctilde Dtilde phat v
    IsTimelikeObserver t ∧ IsWaveDir t qhat ∧ IsSpatialTetrad t Atilde Btilde Ctilde ∧
      oneWayCondition alpha beta gamma ∧
      v < 0 ∧ phaseSpeedMinus alpha beta gamma < v ∧
      Z.rank ≤ 1 ∧ fresnelSecondInvariant Z = 0 ∧
      IsSpatialVec t phat ∧ phat ≠ 0 ∧ Z *ᵥ phat = 0 := by
  dsimp only
  have hphat : orthWaveDir stdObserver ![0, 1, 0] = ![0, 0, -1] := by
    ext a; fin_cases a <;> simp [orthWaveDir_zero, orthWaveDir_one, orthWaveDir_two]
  have hq_dir : IsWaveDir stdObserver ![0, 1, 0] :=
    (isWaveDir_iff _ _).mpr ⟨by simp [isSpatialVec_iff], by simp⟩
  have htet : IsSpatialTetrad stdObserver (Matrix.diagonal ![0, 1, 4]) ![0, 0, -2] ![0, 0, 2] := by
    rw [isSpatialTetrad_iff, isSpatialTensor_iff, isSpatialVec_iff, isSpatialCovec_iff]
    refine ⟨⟨?_, ?_⟩, by simp, by simp [Fin.sum_univ_three]⟩
    · ext b; fin_cases b <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · ext a; fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have halpha : dispAlpha (Matrix.diagonal ![0, 1, 4]) = 4 := by
    simp [dispAlpha, fresnelSecondInvariant_apply]
  have hbeta : dispBeta (Matrix.diagonal ![0, 1, 4]) ![0, 0, -2] ![0, 0, 2]
      (orthWaveDir stdObserver ![0, 1, 0]) = -4 := by
    rw [hphat]
    simp [dispBeta, magnetoElectricMixed_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hgamma : dispGamma (Matrix.diagonal ![0, 1, 4]) ![0, 0, -2] ![0, 0, 2] (-1 / 8)
      ![0, 1, 0] (orthWaveDir stdObserver ![0, 1, 0]) = -1 / 8 := by
    rw [hphat]
    simp [dispGamma, fresnelSecondInvariant_apply, magnetoElectricMixed_apply, Fin.sum_univ_three]
  have hdisc : (dispBeta (Matrix.diagonal ![0, 1, 4]) ![0, 0, -2] ![0, 0, 2]
      (orthWaveDir stdObserver ![0, 1, 0])) ^ 2 +
      4 * dispAlpha (Matrix.diagonal ![0, 1, 4]) *
        dispGamma (Matrix.diagonal ![0, 1, 4]) ![0, 0, -2] ![0, 0, 2] (-1 / 8)
          ![0, 1, 0] (orthWaveDir stdObserver ![0, 1, 0]) = 14 := by
    rw [halpha, hbeta, hgamma]; norm_num
  have hsqrt_pos : 0 < Real.sqrt 14 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 14 < 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set v := phaseSpeedPlus (dispAlpha (Matrix.diagonal ![0, 1, 4]))
    (dispBeta (Matrix.diagonal ![0, 1, 4]) ![0, 0, -2] ![0, 0, 2]
      (orthWaveDir stdObserver ![0, 1, 0]))
    (dispGamma (Matrix.diagonal ![0, 1, 4]) ![0, 0, -2] ![0, 0, 2] (-1 / 8)
      ![0, 1, 0] (orthWaveDir stdObserver ![0, 1, 0]))
  have hv_eq : v = (-4 + Real.sqrt 14) / 8 := by
    simp only [v, phaseSpeedPlus, hdisc]; rw [halpha, hbeta]; norm_num
  have hv_quad : 4 * v ^ 2 + 4 * v + 1 / 8 = 0 := by
    rw [hv_eq]; linear_combination (1 / 16 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)
  have hinv0 : fresnelSecondInvariant
      (fresnelMatrix (Matrix.diagonal ![0, 1, 4]) ![0, 0, -2] ![0, 0, 2] (-1 / 8)
        (orthWaveDir stdObserver ![0, 1, 0]) v) = 0 := by
    rw [fresnel_quartic_factorization isTimelikeObserver_stdObserver hq_dir
      ((isSpatialTetrad_iff _ _ _ _).mp htet).1, halpha, hbeta, hgamma]
    linear_combination v ^ 2 * hv_quad
  have hZt : fresnelMatrix (Matrix.diagonal ![0, 1, 4]) ![0, 0, -2] ![0, 0, 2] (-1 / 8)
      (orthWaveDir stdObserver ![0, 1, 0]) v *ᵥ stdObserver = 0 :=
    fresnelMatrix_mulVec_observer htet (-1 / 8) (isSpatialVec_orthWaveDir stdObserver ![0, 1, 0]) v
  have htZ : lowerIndex stdObserver ᵥ*
      fresnelMatrix (Matrix.diagonal ![0, 1, 4]) ![0, 0, -2] ![0, 0, 2] (-1 / 8)
        (orthWaveDir stdObserver ![0, 1, 0]) v = 0 :=
    observer_vecMul_fresnelMatrix htet (-1 / 8) (isSpatialVec_orthWaveDir stdObserver ![0, 1, 0]) v
  refine ⟨isTimelikeObserver_stdObserver, hq_dir, htet, ?_, ?_, ?_, ?_, hinv0,
    isSpatialVec_orthWaveDir _ _, ?_, ?_⟩
  · rw [oneWayCondition_iff, halpha, hbeta, hgamma]; norm_num
  · linarith
  · simp only [phaseSpeedMinus, hdisc]; rw [halpha, hbeta, hv_eq]; norm_num; linarith
  · exact (rank_le_one_iff_secondInvariant_eq_zero isTimelikeObserver_stdObserver hZt htZ).mpr hinv0
  · rw [hphat]; intro h0; have := congrFun h0 2; simp at this
  · rw [hphat]; ext a; fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination -hv_quad

end Papers.arxiv_2211_00477
