module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard V Craster, Bryn Davies, "Asymptotic
   characterisation of localised defect modes: Su-Schrieffer-Heeger and related models",
   arXiv:2202.07324v2, https://arxiv.org/abs/2202.07324. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07324.PiecewiseMedia
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Su–Schrieffer–Heeger Band-Gap Opening, Band-Edge Parity, and Zak Phase

Formalization of `arXiv:2202.07324v2` (`SSH_HFH-arXiv.tex`,
Section 2.6, lines 475–484): half-cell factorization `sshHalfCellMat`, band-gap opening for
`d ≠ 1/2`, first band-edge parity dichotomy, and Zak phase `\varphi_\mathrm{z}` quantization
with concrete non-vacuous witnesses.

## Main declarations

* `Papers.arxiv_2202_07324.sshHalfCellMat`,
  `Papers.arxiv_2202_07324.sshTransferMat_eq_halfCell_symm`,
  `Papers.arxiv_2202_07324.sshHalfCellMat_diag_sub`,
  `Papers.arxiv_2202_07324.sshHalfCellMat_diag_sum_bound`.
* `Papers.arxiv_2202_07324.sshTransferMat_sub_half_apply_zero_zero`,
  `Papers.arxiv_2202_07324.exists_band_gap_sshPeriodicMedium_of_ne_half`,
  `Papers.arxiv_2202_07324.ssh_first_band_edge_parity`,
  `Papers.arxiv_2202_07324.sshPeriodicMedium_antiperiodic_parity`.
* `Papers.arxiv_2202_07324.zakPhase`,
  `Papers.arxiv_2202_07324.zakPhase_eq_of_symm_periodic_gauge`,
  `Papers.arxiv_2202_07324.zakPhase_quantized_of_symm_periodic_gauge`,
  `Papers.arxiv_2202_07324.exists_nonvacuous_zakPhase_zero`,
  `Papers.arxiv_2202_07324.exists_nonvacuous_zakPhase_pi`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2202_07324

/-! ### 1. Half-Cell Transfer Matrix Factorization -/

section HalfCell

/-- Half-cell transfer matrix from `x = 0` to `x = 1 / 2` for the SSH periodic medium. -/
@[expose] noncomputable def sshHalfCellMat (r d a ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  piecewiseConstTransferMat 1 ((d - a) / 2) ω * piecewiseConstTransferMat r a ω *
    piecewiseConstTransferMat 1 ((1 - d - a) / 2) ω

/-- Definitional unfolding of `Papers.arxiv_2202_07324.sshHalfCellMat`. -/
theorem sshHalfCellMat_def (r d a ω : ℝ) :
    sshHalfCellMat r d a ω = piecewiseConstTransferMat 1 ((d - a) / 2) ω *
      piecewiseConstTransferMat r a ω * piecewiseConstTransferMat 1 ((1 - d - a) / 2) ω := rfl

/-- Unimodularity of the SSH half-cell transfer matrix. -/
theorem det_sshHalfCellMat (r d a ω : ℝ) : (sshHalfCellMat r d a ω).det = 1 := by
  simp only [sshHalfCellMat_def, Matrix.det_mul, det_piecewiseConstTransferMat, mul_one]

private lemma symm_conj_mul (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    helmholtzSymmetryMat * (X * Y) * helmholtzSymmetryMat =
      (helmholtzSymmetryMat * X * helmholtzSymmetryMat) *
      (helmholtzSymmetryMat * Y * helmholtzSymmetryMat) := by
  have hsq : helmholtzSymmetryMat * (X * (helmholtzSymmetryMat * helmholtzSymmetryMat) * Y) *
      helmholtzSymmetryMat = (helmholtzSymmetryMat * X * helmholtzSymmetryMat) *
      (helmholtzSymmetryMat * Y * helmholtzSymmetryMat) := by simp only [Matrix.mul_assoc]
  simpa only [helmholtzSymmetryMat_sq, mul_one] using hsq

/-- Factorization of the SSH unit-cell transfer matrix in terms of `sshHalfCellMat`. -/
theorem sshTransferMat_eq_halfCell_symm (r d a ω : ℝ) :
    sshTransferMat r d a ω = helmholtzSymmetryMat * (sshHalfCellMat r d a ω)⁻¹ *
      helmholtzSymmetryMat * sshHalfCellMat r d a ω := by
  have hinv : ∀ ρ l : ℝ, helmholtzSymmetryMat * (piecewiseConstTransferMat ρ l ω)⁻¹ *
      helmholtzSymmetryMat = piecewiseConstTransferMat ρ l ω := fun ρ l ↦ by
    rw [← piecewiseConstTransferMat_neg_len, helmholtzSymmetryMat_mul_piecewiseConstTransferMat,
      neg_neg]
  set A := piecewiseConstTransferMat 1 ((d - a) / 2) ω
  set B := piecewiseConstTransferMat r a ω
  set C := piecewiseConstTransferMat 1 ((1 - d - a) / 2) ω
  have hAA : A * A = piecewiseConstTransferMat 1 (d - a) ω := by
    rw [piecewiseConstTransferMat_mul]; congr 1; ring
  have hconj : helmholtzSymmetryMat * (A * B * C)⁻¹ * helmholtzSymmetryMat = C * B * A := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, symm_conj_mul, symm_conj_mul, hinv, hinv, hinv]
    simp only [A, B, C, Matrix.mul_assoc]
  rw [sshHalfCellMat_def, sshTransferMat_def]
  change C * B * piecewiseConstTransferMat 1 (d - a) ω * B * C =
    helmholtzSymmetryMat * (A * B * C)⁻¹ * helmholtzSymmetryMat * (A * B * C)
  rw [hconj, ← hAA]; simp only [Matrix.mul_assoc]

private lemma transfer_symm_mul_entry (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : M.det = 1) :
    let T := helmholtzSymmetryMat * M⁻¹ * helmholtzSymmetryMat * M
    T 0 0 = 2 * M 0 0 * M 1 1 - 1 ∧ T 0 1 = 2 * M 0 1 * M 1 1 ∧
      T 1 0 = 2 * M 0 0 * M 1 0 ∧ T 1 1 = 2 * M 0 0 * M 1 1 - 1 := by
  intro T
  have hinv : M⁻¹ = Matrix.adjugate M := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  have hs00 : helmholtzSymmetryMat 0 0 = 1 := by simp [helmholtzSymmetryMat_def]
  have hs01 : helmholtzSymmetryMat 0 1 = 0 := by simp [helmholtzSymmetryMat_def]
  have hs10 : helmholtzSymmetryMat 1 0 = 0 := by simp [helmholtzSymmetryMat_def]
  have hs11 : helmholtzSymmetryMat 1 1 = -1 := by simp [helmholtzSymmetryMat_def]
  have hadj00 : M⁻¹ 0 0 = M 1 1 := by simp [hinv, Matrix.adjugate_fin_two]
  have hadj01 : M⁻¹ 0 1 = -M 0 1 := by simp [hinv, Matrix.adjugate_fin_two]
  have hadj10 : M⁻¹ 1 0 = -M 1 0 := by simp [hinv, Matrix.adjugate_fin_two]
  have hadj11 : M⁻¹ 1 1 = M 0 0 := by simp [hinv, Matrix.adjugate_fin_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [T, Matrix.mul_apply, Fin.sum_univ_two, hs00, hs01, hs10, hs11,
      hadj00, hadj01, hadj10, hadj11]
    linear_combination -hdet'
  · simp only [T, Matrix.mul_apply, Fin.sum_univ_two, hs00, hs01, hs10, hs11,
      hadj00, hadj01, hadj10, hadj11]
    ring
  · simp only [T, Matrix.mul_apply, Fin.sum_univ_two, hs00, hs01, hs10, hs11,
      hadj00, hadj01, hadj10, hadj11]
    ring
  · simp only [T, Matrix.mul_apply, Fin.sum_univ_two, hs00, hs01, hs10, hs11,
      hadj00, hadj01, hadj10, hadj11]
    linear_combination -hdet'

/-- `(0, 0)` entry of `sshTransferMat` in terms of the half-cell diagonal entries. -/
theorem sshTransferMat_apply_zero_zero_halfCell (r d a ω : ℝ) :
    (sshTransferMat r d a ω) 0 0 =
      2 * (sshHalfCellMat r d a ω) 0 0 * (sshHalfCellMat r d a ω) 1 1 - 1 := by
  rw [sshTransferMat_eq_halfCell_symm]
  exact (transfer_symm_mul_entry _ (det_sshHalfCellMat r d a ω)).1

/-- `(0, 1)` entry of `sshTransferMat` in terms of `sshHalfCellMat`. -/
theorem sshTransferMat_apply_zero_one_halfCell (r d a ω : ℝ) :
    (sshTransferMat r d a ω) 0 1 =
      2 * (sshHalfCellMat r d a ω) 0 1 * (sshHalfCellMat r d a ω) 1 1 := by
  rw [sshTransferMat_eq_halfCell_symm]
  exact (transfer_symm_mul_entry _ (det_sshHalfCellMat r d a ω)).2.1

/-- `(1, 0)` entry of `sshTransferMat` in terms of `sshHalfCellMat`. -/
theorem sshTransferMat_apply_one_zero_halfCell (r d a ω : ℝ) :
    (sshTransferMat r d a ω) 1 0 =
      2 * (sshHalfCellMat r d a ω) 0 0 * (sshHalfCellMat r d a ω) 1 0 := by
  rw [sshTransferMat_eq_halfCell_symm]
  exact (transfer_symm_mul_entry _ (det_sshHalfCellMat r d a ω)).2.2.1

private lemma piecewiseConstTransferMat_zero_freq (r l : ℝ) :
    piecewiseConstTransferMat r l 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma sshHalfCellMat_diag_formulas {r d a ω : ℝ} (hr : r ≠ 0) (hω : ω ≠ 0) :
    let α₁ := ((d - a) / 2) * ω; let α₂ := ((1 - d - a) / 2) * ω; let γ := r * a * ω
    (sshHalfCellMat r d a ω) 0 0 = Real.cos γ * Real.cos (α₁ + α₂) -
      Real.sin γ * (r * Real.sin α₁ * Real.cos α₂ + r⁻¹ * Real.cos α₁ * Real.sin α₂) ∧
    (sshHalfCellMat r d a ω) 1 1 = Real.cos γ * Real.cos (α₁ + α₂) -
      Real.sin γ * (r * Real.cos α₁ * Real.sin α₂ + r⁻¹ * Real.sin α₁ * Real.cos α₂) := by
  intro α₁ α₂ γ
  simp only [sshHalfCellMat_def, Matrix.mul_apply, Fin.sum_univ_two,
    piecewiseConstTransferMat_apply_zero_zero, piecewiseConstTransferMat_apply_zero_one,
    piecewiseConstTransferMat_apply_one_zero, piecewiseConstTransferMat_apply_one_one,
    one_mul, Real.cos_add]
  constructor <;> · dsimp only [α₁, α₂, γ]; field_simp [hr, hω]; ring

private lemma sshHalfCellMat_diag_eq_trig {r d a : ℝ} (hr : r ≠ 0) (ω : ℝ) :
    (sshHalfCellMat r d a ω) 0 0 = Real.cos (r * a * ω) * Real.cos ((1 / 2 - a) * ω) -
      Real.sin (r * a * ω) * (r * Real.sin (((d - a) / 2) * ω) * Real.cos (((1 - d - a) / 2) * ω) +
        r⁻¹ * Real.cos (((d - a) / 2) * ω) * Real.sin (((1 - d - a) / 2) * ω)) ∧
    (sshHalfCellMat r d a ω) 1 1 = Real.cos (r * a * ω) * Real.cos ((1 / 2 - a) * ω) -
      Real.sin (r * a * ω) * (r * Real.cos (((d - a) / 2) * ω) * Real.sin (((1 - d - a) / 2) * ω) +
        r⁻¹ * Real.sin (((d - a) / 2) * ω) * Real.cos (((1 - d - a) / 2) * ω)) := by
  by_cases hω : ω = 0
  · subst hω; simp [sshHalfCellMat_def, piecewiseConstTransferMat_zero_freq]
  · obtain ⟨h0, h1⟩ := sshHalfCellMat_diag_formulas (d := d) (a := a) hr hω
    have hs : ((d - a) / 2) * ω + ((1 - d - a) / 2) * ω = (1 / 2 - a) * ω := by ring
    exact ⟨by rw [h0, hs], by rw [h1, hs]⟩

private lemma continuous_sshHalfCellMat_diag {r d a : ℝ} (hr : r ≠ 0) :
    (Continuous fun ω ↦ (sshHalfCellMat r d a ω) 0 0) ∧
      (Continuous fun ω ↦ (sshHalfCellMat r d a ω) 1 1) :=
  ⟨by rw [show (fun ω ↦ (sshHalfCellMat r d a ω) 0 0) = _ from
      funext fun ω ↦ (sshHalfCellMat_diag_eq_trig hr ω).1]; fun_prop,
   by rw [show (fun ω ↦ (sshHalfCellMat r d a ω) 1 1) = _ from
      funext fun ω ↦ (sshHalfCellMat_diag_eq_trig hr ω).2]; fun_prop⟩

/-- Diagonal difference of the SSH half-cell transfer matrix. -/
theorem sshHalfCellMat_diag_sub {r d a ω : ℝ} (hr : r ≠ 0) (hω : ω ≠ 0) :
    (sshHalfCellMat r d a ω) 1 1 - (sshHalfCellMat r d a ω) 0 0 =
      ((r ^ 2 - 1) / r) * Real.sin (r * a * ω) * Real.sin ((d - 1 / 2) * ω) := by
  obtain ⟨h00, h11⟩ := sshHalfCellMat_diag_formulas (r := r) (d := d) (a := a) (ω := ω) hr hω
  rw [h11, h00, ← show ((d - a) / 2) * ω - ((1 - d - a) / 2) * ω = (d - 1 / 2) * ω by ring,
    Real.sin_sub]; field_simp [hr]; ring

/-- At `ω_b = π / (1/2 - a + r * a)`, the trace of `sshHalfCellMat` is strictly negative. -/
theorem sshHalfCellMat_diag_sum_bound {r d a : ℝ}
    (hr : 0 < r) (hr1 : r ≠ 1) (ha : 0 < a) (had : a < d) (hd : d < 1 - a) :
    let ω_b := Real.pi / (1 / 2 - a + r * a)
    sshHalfCellMat r d a ω_b 0 0 + sshHalfCellMat r d a ω_b 1 1 < 0 := by
  intro ω_b
  have ha2 : a < 1 / 2 := by linarith
  have hL : 0 < 1 / 2 - a + r * a := by positivity
  have hωb_pos : 0 < ω_b := div_pos Real.pi_pos hL
  obtain ⟨h00, h11⟩ := sshHalfCellMat_diag_formulas (r := r) (d := d) (a := a) (ω := ω_b)
    hr.ne' hωb_pos.ne'
  set α₁ := ((d - a) / 2) * ω_b; set α₂ := ((1 - d - a) / 2) * ω_b; set γ := r * a * ω_b
  have hsum_α : α₁ + α₂ = (1 / 2 - a) * ω_b := by simp [α₁, α₂]; ring
  have hsum_π : (α₁ + α₂) + γ = Real.pi := by
    rw [hsum_α]; simp only [γ, ω_b]; rw [← add_mul, mul_div_cancel₀ Real.pi hL.ne']
  have hθ_pos : 0 < α₁ + α₂ := by rw [hsum_α]; exact mul_pos (by linarith) hωb_pos
  have hγ_pos : 0 < γ := mul_pos (mul_pos hr ha) hωb_pos
  have hsin_θ := Real.sin_pos_of_mem_Ioo ⟨hθ_pos, by linarith⟩
  have hsin_γ := Real.sin_pos_of_mem_Ioo ⟨hγ_pos, by linarith⟩
  have hrr : 2 < r + r⁻¹ := by
    have : 0 < (r - 1) ^ 2 / r := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hr1)) hr
    field_simp [hr.ne'] at this ⊢; linarith
  have hsum_eq : sshHalfCellMat r d a ω_b 0 0 + sshHalfCellMat r d a ω_b 1 1 =
      2 * Real.cos γ * Real.cos (α₁ + α₂) - (r + r⁻¹) * Real.sin γ * Real.sin (α₁ + α₂) := by
    rw [h00, h11, Real.sin_add]; ring
  have hcos_π : Real.cos γ * Real.cos (α₁ + α₂) - Real.sin γ * Real.sin (α₁ + α₂) = -1 := by
    rw [← Real.cos_add, add_comm γ, hsum_π, Real.cos_pi]
  linarith [mul_pos (by linarith : 0 < r + r⁻¹ - 2) (mul_pos hsin_γ hsin_θ)]

end HalfCell

/-! ### 2. Band-Gap Opening and First Band-Edge Parity Dichotomy -/

section BandGapAndParity

/-- Exact `(0, 0)` difference between `sshTransferMat r d a ω` and
`sshTransferMat r (1 / 2) a ω`. -/
theorem sshTransferMat_sub_half_apply_zero_zero {r d a ω : ℝ} (hr : r ≠ 0) (hω : ω ≠ 0) :
    (sshTransferMat r d a ω) 0 0 - (sshTransferMat r (1 / 2) a ω) 0 0 =
      -((r ^ 2 - 1) ^ 2 / (2 * r ^ 2)) *
        Real.sin (r * a * ω) ^ 2 * Real.sin ((1 / 2 - d) * ω) ^ 2 := by
  have hTA_d : sshTransferMat r d a ω = sshInterfaceTA r a (1 / 2 - d) ω := by
    rw [sshInterfaceTA_eq_sshTransferMat]; ring_nf
  have hTA_half : sshTransferMat r (1 / 2) a ω = sshInterfaceTA r a 0 ω := by
    rw [sshInterfaceTA_eq_sshTransferMat]; ring_nf
  rw [hTA_d, hTA_half, sshInterfaceTA_apply_zero_zero_eq hr hω,
    sshInterfaceTA_apply_zero_zero_eq hr hω]
  set φ := (1 / 2 - a) * ω; set δ := (1 / 2 - d) * ω; set γ := r * a * ω
  rw [show (1 / 2 + (1 / 2 - d) - a) * ω = φ + δ by simp [φ, δ]; ring,
    show (1 / 2 - (1 / 2 - d) - a) * ω = φ - δ by simp [φ, δ]; ring,
    show (1 / 2 + (0 : ℝ) - a) * ω = φ by simp [φ],
    show (1 / 2 - (0 : ℝ) - a) * ω = φ by simp [φ]]
  have hcos_prod : Real.cos (φ - δ) * Real.cos (φ + δ) = Real.cos φ ^ 2 - Real.sin δ ^ 2 := by
    rw [Real.cos_sub, Real.cos_add]; nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq δ]
  have hsin_prod : Real.sin (φ - δ) * Real.sin (φ + δ) = Real.sin φ ^ 2 - Real.sin δ ^ 2 := by
    rw [Real.sin_sub, Real.sin_add]; nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq δ]
  have hcross : Real.cos (φ - δ) * Real.sin (φ + δ) =
      2 * Real.cos φ * Real.sin φ - Real.cos (φ + δ) * Real.sin (φ - δ) := by
    rw [Real.cos_add, Real.cos_sub, Real.sin_sub, Real.sin_add]
    linear_combination 2 * Real.cos φ * Real.sin φ * Real.sin_sq_add_cos_sq δ
  have hcos2g : Real.cos (2 * γ) = 1 - 2 * Real.sin γ ^ 2 := by
    have h := Real.cos_two_mul γ; linarith [Real.sin_sq_add_cos_sq γ]
  have hcγ : Real.cos γ ^ 2 = 1 - Real.sin γ ^ 2 := by linarith [Real.sin_sq_add_cos_sq γ]
  simp only [mul_assoc, hcos_prod, hsin_prod, hcos2g]
  rw [show Real.cos (φ - δ) * (Real.sin (φ + δ) * Real.sin (2 * γ)) =
    (Real.cos (φ - δ) * Real.sin (φ + δ)) * Real.sin (2 * γ) by ring, hcross, hcγ]
  field_simp [hr]; ring

private lemma helmholtzTransferMatrix_zero_trace {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c) :
    (helmholtzTransferMatrix c 0 0 1).trace = 2 := by
  have hs1 : IsRealHelmholtzSolOn c 0 0 1 (fun _ ↦ 1) (fun _ ↦ 0) :=
    ⟨continuousOn_const, continuousOn_const, fun t _ ↦ ⟨by simp, by simp⟩⟩
  have hs2 : IsRealHelmholtzSolOn c 0 0 1 (fun t ↦ t) (fun _ ↦ 1) :=
    ⟨continuousOn_id, continuousOn_const, fun t _ ↦ ⟨by simp, by simp⟩⟩
  have h00 : (helmholtzTransferMatrix c 0 0 1) 0 0 = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      (congrFun (helmholtzTransferMatrix_mulVec zero_le_one hc hs1) 0).symm
  have h11 : (helmholtzTransferMatrix c 0 0 1) 1 1 = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      (congrFun (helmholtzTransferMatrix_mulVec zero_le_one hc hs2) 1).symm
  rw [Matrix.trace_fin_two, h00, h11]; norm_num

/-- Band-gap opening for `sshPeriodicMedium r d a` when `d ≠ 1 / 2`: at the touching frequency
of `d = 1 / 2`, the transfer-matrix trace drops strictly below `-2`. -/
theorem exists_band_gap_sshPeriodicMedium_of_ne_half {r d a : ℝ}
    (hr : 0 < r) (hr1 : r ≠ 1) (ha : 0 < a) (had : a < d) (hd : d < 1 - a)
    (hd_half : d ≠ 1 / 2) :
    ∃ ω : ℝ, 0 < ω ∧ (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω 0 1).trace < -2 ∧
      ω ∉ blochSpectrum (sshPeriodicMedium r d a) 1 := by
  have ha2 : a < 1 / 2 := by linarith
  set ω_b := Real.pi / (1 / 2 - a + r * a)
  have hL : 0 < 1 / 2 - a + r * a := by positivity
  have hωb_pos : 0 < ω_b := div_pos Real.pi_pos hL
  have hsum := sshHalfCellMat_diag_sum_bound (r := r) (d := 1 / 2) (a :=
    a) hr hr1 ha ha2 (by linarith)
  have hsub_b := sshHalfCellMat_diag_sub (r := r) (d := 1 / 2) (a := a) (ω :=
    ω_b) hr.ne' hωb_pos.ne'
  simp only [sub_self, zero_mul, Real.sin_zero, mul_zero] at hsub_b
  have h0 : sshHalfCellMat r (1 / 2) a 0 0 0 = 1 := by
    simp [sshHalfCellMat_def, piecewiseConstTransferMat_zero_freq]
  have hmem0 : (0 : ℝ) ∈ Set.Icc (sshHalfCellMat r (1 / 2) a ω_b 0 0)
      (sshHalfCellMat r (1 / 2) a 0 0 0) := ⟨by linarith [hsum, hsub_b], by linarith [h0]⟩
  obtain ⟨ω, hω_mem, hM0⟩ := intermediate_value_Icc' hωb_pos.le
    (continuous_sshHalfCellMat_diag (d := 1 / 2) (a := a) hr.ne').1.continuousOn hmem0
  dsimp only at hM0
  have hω_pos : 0 < ω := lt_of_le_of_ne hω_mem.1 (by rintro rfl; linarith [h0, hM0])
  have hω_ltb : ω < ω_b := lt_of_le_of_ne hω_mem.2 (by rintro rfl; linarith [hsum, hsub_b, hM0])
  have hM1 : sshHalfCellMat r (1 / 2) a ω 1 1 = 0 := by
    have hsub := sshHalfCellMat_diag_sub (r := r) (d := 1 / 2) (a := a) (ω := ω) hr.ne' hω_pos.ne'
    simp only [sub_self, zero_mul, Real.sin_zero, mul_zero] at hsub; linarith [hsub, hM0]
  have hThalf : (sshTransferMat r (1 / 2) a ω) 0 0 = -1 := by
    rw [sshTransferMat_apply_zero_zero_halfCell, hM0, hM1]; ring
  have hlt_pi : ∀ c : ℝ, c < 1 / 2 - a + r * a → c * ω < Real.pi := fun c hc ↦
    calc c * ω < (1 / 2 - a + r * a) * ω := mul_lt_mul_of_pos_right hc hω_pos
      _ < (1 / 2 - a + r * a) * ω_b := mul_lt_mul_of_pos_left hω_ltb hL
      _ = Real.pi := mul_div_cancel₀ _ hL.ne'
  have hsin_ra := Real.sin_pos_of_mem_Ioo ⟨mul_pos (mul_pos hr ha) hω_pos, hlt_pi _ (by linarith)⟩
  have hsin_d : 0 < Real.sin ((1 / 2 - d) * ω) ^ 2 := by
    have hpos : 0 < |1 / 2 - d| := abs_pos.mpr (sub_ne_zero.mpr hd_half.symm)
    have hlt1 : |1 / 2 - d| < 1 / 2 - a + r * a := by
      have := abs_lt.mpr (⟨by linarith, by linarith⟩ : -(1 / 2 - a) < 1 / 2 - d ∧
        1 / 2 - d < 1 / 2 - a)
      linarith [mul_pos hr ha]
    have hsin_abs := Real.sin_pos_of_mem_Ioo ⟨mul_pos hpos hω_pos, hlt_pi _ hlt1⟩
    rcases le_total 0 (1 / 2 - d) with h | h
    · rw [abs_of_nonneg h] at hsin_abs; exact sq_pos_of_pos hsin_abs
    · rw [abs_of_nonpos h, neg_mul, Real.sin_neg] at hsin_abs
      have : Real.sin ((1 / 2 - d) * ω) < 0 := by linarith
      exact sq_pos_of_neg this
  have hcoeff : 0 < (r ^ 2 - 1) ^ 2 / (2 * r ^ 2) := div_pos (sq_pos_of_ne_zero (by
    rw [show r ^ 2 - 1 = (r - 1) * (r + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hr1) (by linarith))) (by positivity)
  have hT00 : (sshTransferMat r d a ω) 0 0 < -1 := by
    have hd' := sshTransferMat_sub_half_apply_zero_zero (d := d) (a := a) hr.ne' hω_pos.ne'
    linarith [mul_pos (mul_pos hcoeff (sq_pos_of_pos hsin_ra)) hsin_d]
  have hdiag : (sshTransferMat r d a ω) 0 0 = (sshTransferMat r d a ω) 1 1 := by
    rw [sshTransferMat_eq_halfCell_symm]
    have hs := transfer_symm_mul_entry _ (det_sshHalfCellMat r d a ω)
    exact hs.1.trans hs.2.2.2.symm
  have htr : (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω 0 1).trace < -2 := by
    rw [helmholtzTransferMatrix_sshPeriodicMedium_cell hr ha had hd hω_pos.ne',
      Matrix.trace_fin_two, ← hdiag]; linarith
  refine ⟨ω, hω_pos, htr, ?_⟩
  rw [mem_blochSpectrum_iff_abs_trace_le_two (isInvSqLocIntegrable_sshPeriodicMedium r d a)]
  exact fun hle ↦ by linarith [(abs_le.mp hle).1]

private lemma sshHalfCellMat_le_one_and_neg_at_quarter {r d a : ℝ}
    (hr : 0 < r) (ha : 0 < a) (had : a < d) (hd : d < 1 - a) :
    let ω_q := Real.pi / (2 * max (1 / 2 - a) (r * a))
    0 < ω_q ∧ ω_q ≤ Real.pi / (1 / 2 - a + r * a) ∧
    (∀ ω ∈ Set.Icc 0 ω_q, sshHalfCellMat r d a ω 0 0 ≤ 1 ∧ sshHalfCellMat r d a ω 1 1 ≤ 1) ∧
    sshHalfCellMat r d a ω_q 0 0 < 0 ∧ sshHalfCellMat r d a ω_q 1 1 < 0 := by
  intro ω_q; set A := 1 / 2 - a; set B := r * a
  have hA : 0 < A := by simp only [A]; linarith
  have hB : 0 < B := mul_pos hr ha
  have hm : 0 < max A B := lt_max_of_lt_left hA
  have hωq_pos : 0 < ω_q := div_pos Real.pi_pos (by positivity)
  have hωq_le : ω_q ≤ Real.pi / (A + B) := div_le_div_of_nonneg_left Real.pi_pos.le
    (add_pos hA hB) (by linarith [le_max_left A B, le_max_right A B])
  have hle_pi2 : ∀ c : ℝ, 0 ≤ c → c ≤ max A B → ∀ ω ∈ Set.Icc 0 ω_q,
      0 ≤ c * ω ∧ c * ω ≤ Real.pi / 2 := fun c hc hcM ω hω ↦ by
    have hbd : c * ω ≤ Real.pi / 2 := calc c * ω ≤ c * ω_q := mul_le_mul_of_nonneg_left hω.2 hc
      _ ≤ max A B * ω_q := mul_le_mul_of_nonneg_right hcM hωq_pos.le
      _ = Real.pi / 2 := by dsimp only [ω_q, A, B]; field_simp [hm.ne']
    exact ⟨mul_nonneg hc hω.1, hbd⟩
  refine ⟨hωq_pos, hωq_le, fun ω hω ↦ ?_, ?_⟩
  · have hAb := hle_pi2 A hA.le (le_max_left A B) ω hω
    have hBb := hle_pi2 B hB.le (le_max_right A B) ω hω
    have h1b := hle_pi2 ((d - a) / 2) (by linarith)
      (le_trans (by dsimp only [A]; linarith) (le_max_left A B)) ω hω
    have h2b := hle_pi2 ((1 - d - a) / 2) (by linarith)
      (le_trans (by dsimp only [A]; linarith) (le_max_left A B)) ω hω
    rw [(sshHalfCellMat_diag_eq_trig hr.ne' ω).1, (sshHalfCellMat_diag_eq_trig hr.ne' ω).2]
    have hc2 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hAb.2⟩
    have hsB := Real.sin_nonneg_of_mem_Icc ⟨hBb.1, by linarith [Real.pi_pos]⟩
    have hs1 := Real.sin_nonneg_of_mem_Icc ⟨h1b.1, by linarith [Real.pi_pos]⟩
    have hc1 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1b.2⟩
    have hs2 := Real.sin_nonneg_of_mem_Icc ⟨h2b.1, by linarith [Real.pi_pos]⟩
    have hcos_2 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2b.2⟩
    have hcos_le : Real.cos (B * ω) * Real.cos (A * ω) ≤ 1 :=
      (mul_le_of_le_one_left hc2 (Real.cos_le_one _)).trans (Real.cos_le_one _)
    have hp1 : 0 ≤ Real.sin (B * ω) * (r * Real.sin (((d - a) / 2) * ω) *
        Real.cos (((1 - d - a) / 2) * ω) + r⁻¹ * Real.cos (((d - a) / 2) * ω) *
        Real.sin (((1 - d - a) / 2) * ω)) := by positivity
    have hp2 : 0 ≤ Real.sin (B * ω) * (r * Real.cos (((d - a) / 2) * ω) *
        Real.sin (((1 - d - a) / 2) * ω) + r⁻¹ * Real.sin (((d - a) / 2) * ω) *
        Real.cos (((1 - d - a) / 2) * ω)) := by positivity
    exact ⟨by dsimp only [A, B] at hcos_le hp1 ⊢; linarith,
      by dsimp only [A, B] at hcos_le hp2 ⊢; linarith⟩
  · rw [(sshHalfCellMat_diag_eq_trig hr.ne' ω_q).1, (sshHalfCellMat_diag_eq_trig hr.ne' ω_q).2]
    have hAb := hle_pi2 A hA.le (le_max_left A B) ω_q ⟨hωq_pos.le, le_rfl⟩
    have hBb := hle_pi2 B hB.le (le_max_right A B) ω_q ⟨hωq_pos.le, le_rfl⟩
    have hα₁_pos : 0 < ((d - a) / 2) * ω_q := mul_pos (by linarith) hωq_pos
    have hα₂_pos : 0 < ((1 - d - a) / 2) * ω_q := mul_pos (by linarith) hωq_pos
    have hsum : ((d - a) / 2) * ω_q + ((1 - d - a) / 2) * ω_q = A * ω_q := by simp [A]; ring
    have h1_lt : ((d - a) / 2) * ω_q < Real.pi / 2 := by linarith [hAb.2]
    have h2_lt : ((1 - d - a) / 2) * ω_q < Real.pi / 2 := by linarith [hAb.2]
    have hsin_γ := Real.sin_pos_of_mem_Ioo ⟨mul_pos hB hωq_pos,
      lt_of_le_of_lt hBb.2 (by linarith [Real.pi_pos])⟩
    have hsin_1 := Real.sin_pos_of_mem_Ioo ⟨hα₁_pos, lt_trans h1_lt (by linarith [Real.pi_pos])⟩
    have hsin_2 := Real.sin_pos_of_mem_Ioo ⟨hα₂_pos, lt_trans h2_lt (by linarith [Real.pi_pos])⟩
    have hcos_1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1_lt⟩
    have hcos_2 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2_lt⟩
    have hcos_zero : Real.cos (B * ω_q) * Real.cos (A * ω_q) = 0 := by
      rcases le_total A B with hAB | hBA
      · have harg : B * ω_q = Real.pi / 2 := by
          dsimp only [ω_q]; rw [show max (1 / 2 - a) (r * a) =
            B from max_eq_right hAB]; field_simp [hB.ne']
        rw [harg, Real.cos_pi_div_two, zero_mul]
      · have harg : A * ω_q = Real.pi / 2 := by
          dsimp only [ω_q]; rw [show max (1 / 2 - a) (r * a) =
            A from max_eq_left hBA]; field_simp [hA.ne']
        rw [harg, Real.cos_pi_div_two, mul_zero]
    have ht1 : 0 < Real.sin (B * ω_q) * (r * Real.sin (((d - a) / 2) * ω_q) *
        Real.cos (((1 - d - a) / 2) * ω_q) + r⁻¹ * Real.cos (((d - a) / 2) * ω_q) *
        Real.sin (((1 - d - a) / 2) * ω_q)) := by positivity
    have ht2 : 0 < Real.sin (B * ω_q) * (r * Real.cos (((d - a) / 2) * ω_q) *
        Real.sin (((1 - d - a) / 2) * ω_q) + r⁻¹ * Real.sin (((d - a) / 2) * ω_q) *
        Real.cos (((1 - d - a) / 2) * ω_q)) := by positivity
    exact ⟨by dsimp only [A, B] at hcos_zero ht1 ⊢; linarith,
      by dsimp only [A, B] at hcos_zero ht2 ⊢; linarith⟩

/-- **First band-edge parity dichotomy for `sshPeriodicMedium r d a`**. -/
theorem ssh_first_band_edge_parity {r d a : ℝ}
    (hr : 0 < r) (ha : 0 < a) (had : a < d) (hd : d < 1 - a) :
    ∃ ω₁ ∈ Set.Ioo 0 (Real.pi / (1 / 2 - a + r * a)),
      (∀ ω ∈ Set.Icc 0 ω₁, ω ∈ blochSpectrum (sshPeriodicMedium r d a) 1) ∧
      (∀ ω ∈ Set.Ico 0 ω₁,
        -2 < (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω 0 1).trace) ∧
      (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1).trace = -2 ∧
      (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 0 0 = -1 ∧
      (1 < r → d < 1 / 2 → (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 0 1 = 0 ∧
        (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 1 0 ≠ 0) ∧
      (1 < r → 1 / 2 < d → (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 1 0 = 0 ∧
        (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 0 1 ≠ 0) ∧
      (r < 1 → d < 1 / 2 → (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 1 0 = 0 ∧
        (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 0 1 ≠ 0) ∧
      (r < 1 → 1 / 2 < d → (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 0 1 = 0 ∧
        (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 1 0 ≠ 0) := by
  set ω_q := Real.pi / (2 * max (1 / 2 - a) (r * a))
  obtain ⟨hωq_pos, hωq_le, hle_one, hneg_q⟩ := sshHalfCellMat_le_one_and_neg_at_quarter hr ha had hd
  let p : ℝ → ℝ := fun ω ↦ sshHalfCellMat r d a ω 0 0
  let t : ℝ → ℝ := fun ω ↦ sshHalfCellMat r d a ω 1 1
  obtain ⟨hp_cont, ht_cont⟩ := continuous_sshHalfCellMat_diag (d := d) (a := a) hr.ne'
  have hp0 : p 0 = 1 := by simp [p, sshHalfCellMat_def, piecewiseConstTransferMat_zero_freq]
  have ht0 : t 0 = 1 := by simp [t, sshHalfCellMat_def, piecewiseConstTransferMat_zero_freq]
  let S : Set ℝ := {ω ∈ Set.Icc 0 ω_q | p ω = 0 ∨ t ω = 0}
  have hS_ne : S.Nonempty := by
    obtain ⟨ω, hω_mem, hω_eq⟩ := intermediate_value_Icc' hωq_pos.le hp_cont.continuousOn
      ⟨hneg_q.1.le, by linarith [hp0]⟩
    exact ⟨ω, hω_mem, Or.inl hω_eq⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
  let ω₁ : ℝ := sInf S
  have hω₁_mem : ω₁ ∈ S := (isClosed_Icc.inter ((isClosed_eq hp_cont continuous_const).union
    (isClosed_eq ht_cont continuous_const))).csInf_mem hS_ne hS_bdd
  have hω₁_pos : 0 < ω₁ := lt_of_le_of_ne hω₁_mem.1.1 fun h0 ↦ by
    have h0S : (0 : ℝ) ∈ S := h0 ▸ hω₁_mem; rcases h0S.2 with h | h <;> linarith [hp0, ht0]
  have hω₁_ltq : ω₁ < ω_q := lt_of_le_of_ne hω₁_mem.1.2 fun hq ↦ by
    have hqS : ω_q ∈ S := hq ▸ hω₁_mem; rcases hqS.2 with h | h <;> linarith [hneg_q.1, hneg_q.2]
  have hsign_avoid : ∀ f : ℝ → ℝ, Continuous f → f 0 = 1 → (∀ y ∈ Set.Icc 0 ω₁, f y = 0 → y = ω₁) →
      (∀ y ∈ Set.Ico 0 ω₁, 0 < f y) ∧ 0 ≤ f ω₁ := fun f hfc hf0 hzero ↦
    ⟨fun y hy ↦ by
      by_contra hle; push Not at hle
      obtain ⟨y', hy', hy'0⟩ := intermediate_value_Icc' hy.1 hfc.continuousOn ⟨hle, by linarith⟩
      exact absurd (hzero y' ⟨hy'.1,
        hy'.2.trans hy.2.le⟩ hy'0) (ne_of_lt (lt_of_le_of_lt hy'.2 hy.2)),
    by
      by_contra hlt; push Not at hlt
      obtain ⟨y', hy', hy'0⟩ :=
        intermediate_value_Icc' hω₁_pos.le hfc.continuousOn ⟨hlt.le, by linarith⟩
      exact absurd (hzero y' hy' hy'0) (by rintro rfl; linarith)⟩
  have hp_sign := hsign_avoid p hp_cont hp0 fun y hy hpy ↦ le_antisymm hy.2
    (csInf_le hS_bdd ⟨⟨hy.1, hy.2.trans hω₁_ltq.le⟩, Or.inl hpy⟩)
  have ht_sign := hsign_avoid t ht_cont ht0 fun y hy hty ↦ le_antisymm hy.2
    (csInf_le hS_bdd ⟨⟨hy.1, hy.2.trans hω₁_ltq.le⟩, Or.inr hty⟩)
  have hc_adm := isInvSqLocIntegrable_sshPeriodicMedium r d a
  have hT₁_eq := helmholtzTransferMatrix_sshPeriodicMedium_cell hr ha had hd hω₁_pos.ne'
  have hs₁ := transfer_symm_mul_entry _ (det_sshHalfCellMat r d a ω₁)
  have hpt₁_zero : p ω₁ * t ω₁ = 0 := by rcases hω₁_mem.2 with h | h <;> simp [h]
  have hqs : sshHalfCellMat r d a ω₁ 0 1 * sshHalfCellMat r d a ω₁ 1 0 = -1 := by
    have hdet := det_sshHalfCellMat r d a ω₁; rw [Matrix.det_fin_two] at hdet
    change p ω₁ * t ω₁ - sshHalfCellMat r d a ω₁ 0 1 * sshHalfCellMat r d a ω₁ 1 0 =
      1 at hdet; linarith
  have hq_ne : sshHalfCellMat r d a ω₁ 0 1 ≠ 0 :=
    fun h ↦ by rw [h, zero_mul] at hqs; norm_num at hqs
  have hs_ne : sshHalfCellMat r d a ω₁ 1 0 ≠ 0 :=
    fun h ↦ by rw [h, mul_zero] at hqs; norm_num at hqs
  have hm : 0 < max (1 / 2 - a) (r * a) := lt_max_of_lt_left (by linarith)
  have hsin_ra : 0 < Real.sin (r * a * ω₁) := Real.sin_pos_of_mem_Ioo
    ⟨mul_pos (mul_pos hr ha) hω₁_pos, by
      have hB : r * a * ω_q ≤ Real.pi / 2 := calc r * a * ω_q
        _ ≤ max (1 / 2 - a) (r * a) * ω_q :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hωq_pos.le
        _ = Real.pi / 2 := by dsimp only [ω_q]; field_simp [hm.ne']
      linarith [mul_lt_mul_of_pos_left hω₁_ltq (mul_pos hr ha), Real.pi_pos]⟩
  have hA_le : (1 / 2 - a) * ω_q ≤ Real.pi / 2 := calc (1 / 2 - a) * ω_q
    _ ≤ max (1 / 2 - a) (r * a) * ω_q := mul_le_mul_of_nonneg_right (le_max_left _ _) hωq_pos.le
    _ = Real.pi / 2 := by dsimp only [ω_q]; field_simp [hm.ne']
  have hsub₁ := sshHalfCellMat_diag_sub (r := r) (d := d) (a := a) (ω := ω₁) hr.ne' hω₁_pos.ne'
  have hbranch : (t ω₁ < p ω₁ → (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 0 1 = 0 ∧
      (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 1 0 ≠ 0) ∧
      (p ω₁ < t ω₁ → (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 1 0 = 0 ∧
      (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 0 1 ≠ 0) :=
    ⟨fun htp ↦ by
      have ht0' : t ω₁ = 0 := hω₁_mem.2.elim (fun _ ↦ by linarith [ht_sign.2]) id
      rw [hT₁_eq, sshTransferMat_apply_zero_one_halfCell, sshTransferMat_apply_one_zero_halfCell]
      exact ⟨by rw [show sshHalfCellMat r d a ω₁ 1 1 = t ω₁ from rfl, ht0', mul_zero],
        mul_ne_zero (mul_ne_zero two_ne_zero (by linarith [ht_sign.2])) hs_ne⟩,
    fun hpt ↦ by
      have hp0' : p ω₁ = 0 := hω₁_mem.2.elim id (fun _ ↦ by linarith [hp_sign.2])
      rw [hT₁_eq, sshTransferMat_apply_one_zero_halfCell, sshTransferMat_apply_zero_one_halfCell]
      exact ⟨by rw [show sshHalfCellMat r d a ω₁ 0 0 = p ω₁ from rfl, hp0', mul_zero, zero_mul],
        mul_ne_zero (mul_ne_zero two_ne_zero hq_ne) (by linarith [hp_sign.2])⟩⟩
  have hsin_d : (d < 1 / 2 → Real.sin ((d - 1 / 2) * ω₁) < 0) ∧
      (1 / 2 < d → 0 < Real.sin ((d - 1 / 2) * ω₁)) :=
    ⟨fun hd_lt ↦ by
      have h1 := mul_lt_mul_of_pos_right (by linarith : 1 / 2 - d < 1 / 2 - a) hω₁_pos
      have h2 := mul_lt_mul_of_pos_left hω₁_ltq (by linarith : 0 < 1 / 2 - a)
      have hs := Real.sin_pos_of_mem_Ioo (x := (1 / 2 - d) * ω₁)
        ⟨mul_pos (by linarith) hω₁_pos, by linarith [h1, h2, hA_le, Real.pi_pos]⟩
      rw [show (d - 1 / 2) * ω₁ = -((1 / 2 - d) * ω₁) by ring, Real.sin_neg]; linarith,
    fun hd_gt ↦ Real.sin_pos_of_mem_Ioo ⟨mul_pos (by linarith) hω₁_pos, by
      have h1 := mul_lt_mul_of_pos_right (by linarith : d - 1 / 2 < 1 / 2 - a) hω₁_pos
      have h2 := mul_lt_mul_of_pos_left hω₁_ltq (by linarith : 0 < 1 / 2 - a)
      linarith [h1, h2, hA_le, Real.pi_pos]⟩⟩
  have hr_gt1 : 1 < r → 0 < (r ^ 2 - 1) / r := fun h ↦ div_pos (by nlinarith) hr
  have hr_lt1 : r < 1 → (r ^ 2 - 1) / r < 0 := fun h ↦ div_neg_of_neg_of_pos (by nlinarith) hr
  refine ⟨ω₁, ⟨hω₁_pos, lt_of_lt_of_le hω₁_ltq hωq_le⟩, fun ω hω ↦ ?_, fun ω hω ↦ ?_, ?_, ?_,
    fun h1 h2 ↦ hbranch.1 (by
      have hd' := mul_neg_of_pos_of_neg (mul_pos (hr_gt1 h1) hsin_ra) (hsin_d.1 h2)
      change t ω₁ - p ω₁ = _ at hsub₁; linarith [hsub₁, hd']),
    fun h1 h2 ↦ hbranch.2 (by
      have hd' := mul_pos (mul_pos (hr_gt1 h1) hsin_ra) (hsin_d.2 h2)
      change t ω₁ - p ω₁ = _ at hsub₁; linarith [hsub₁, hd']),
    fun h1 h2 ↦ hbranch.2 (by
      have hd' := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (hr_lt1 h1) hsin_ra) (hsin_d.1 h2)
      change t ω₁ - p ω₁ = _ at hsub₁; linarith [hsub₁, hd']),
    fun h1 h2 ↦ hbranch.1 (by
      have hd' := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hr_lt1 h1) hsin_ra) (hsin_d.2 h2)
      change t ω₁ - p ω₁ = _ at hsub₁; linarith [hsub₁, hd'])⟩
  · rw [mem_blochSpectrum_iff_abs_trace_le_two hc_adm]
    by_cases hω0 : ω = 0
    · subst hω0; rw [helmholtzTransferMatrix_zero_trace hc_adm]; norm_num
    · have hle1 := hle_one ω ⟨hω.1, hω.2.trans hω₁_ltq.le⟩
      have hnn : 0 ≤ p ω ∧ 0 ≤ t ω := hω.2.eq_or_lt.elim (fun h ↦ h ▸ ⟨hp_sign.2, ht_sign.2⟩)
        (fun hlt ↦ ⟨(hp_sign.1 ω ⟨hω.1, hlt⟩).le, (ht_sign.1 ω ⟨hω.1, hlt⟩).le⟩)
      have hprod_le : p ω * t ω ≤ 1 := (mul_le_of_le_one_left hnn.2 hle1.1).trans hle1.2
      have hprod_nn := mul_nonneg hnn.1 hnn.2
      rw [helmholtzTransferMatrix_sshPeriodicMedium_cell hr ha had hd hω0,
        sshTransferMat_eq_halfCell_symm]
      have hs := transfer_symm_mul_entry _ (det_sshHalfCellMat r d a ω)
      rw [Matrix.trace_fin_two, hs.1, hs.2.2.2]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · by_cases hω0 : ω = 0
    · subst hω0; rw [helmholtzTransferMatrix_zero_trace hc_adm]; norm_num
    · rw [helmholtzTransferMatrix_sshPeriodicMedium_cell hr ha had hd hω0,
      sshTransferMat_eq_halfCell_symm]
      have hs := transfer_symm_mul_entry _ (det_sshHalfCellMat r d a ω)
      rw [Matrix.trace_fin_two, hs.1,
        hs.2.2.2]; linarith [mul_pos (hp_sign.1 ω hω) (ht_sign.1 ω hω)]
  · rw [hT₁_eq, sshTransferMat_eq_halfCell_symm, Matrix.trace_fin_two, hs₁.1, hs₁.2.2.2,
    mul_assoc 2]
    change 2 * (p ω₁ * t ω₁) - 1 + (2 * (p ω₁ * t ω₁) - 1) = -2; rw [hpt₁_zero]; ring
  · rw [hT₁_eq, sshTransferMat_eq_halfCell_symm, hs₁.1, mul_assoc 2]
    change 2 * (p ω₁ * t ω₁) - 1 = -1; rw [hpt₁_zero]; ring

private lemma isHelmholtzSolOn_reflect_unit {c : ℝ → ℝ} (hmed : IsPeriodicSymmetricMedium c 1)
    {ω : ℂ} {u v : ℝ → ℂ} (hsol : IsHelmholtzSolOn c ω 0 1 u v) :
    IsHelmholtzSolOn c ω 0 1 (fun t ↦ u (1 - t)) (fun t ↦ -v (1 - t)) := by
  have hmaps : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) :=
    fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h_ae : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), ((c s : ℂ)⁻¹ ^ 2) =
    ((c (1 - s) : ℂ)⁻¹ ^ 2) := by
    have hs := hmed.2.2.2.2; rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hs
    filter_upwards [hs] with s hs_eq; exact_mod_cast hs_eq
  refine ⟨hsol.1.comp (continuous_const.sub continuous_id).continuousOn hmaps,
    (hsol.2.1.comp (continuous_const.sub continuous_id).continuousOn hmaps).neg, fun t ht ↦ ?_⟩
  have hc1 := intervalIntegral.integral_comp_sub_left v 1 (a := 0) (b := t); rw [sub_zero] at hc1
  have hi_v1 : IntervalIntegrable v volume 0 (1 - t) :=
    (hsol.2.1.mono (Icc_subset_Icc_right (hmaps ht).2)).intervalIntegrable_of_Icc (hmaps ht).1
  have hi_v2 : IntervalIntegrable v volume (1 - t) 1 :=
    (hsol.2.1.mono (Icc_subset_Icc_left (hmaps ht).1)).intervalIntegrable_of_Icc (hmaps ht).2
  have huv := intervalIntegral.integral_add_adjacent_intervals hi_v1 hi_v2
  have hu_eq : u (1 - t) = u (1 - 0) + ∫ s in (0 : ℝ)..t, -v (1 - s) := by
    rw [sub_zero, intervalIntegral.integral_neg, hc1]
    linear_combination (hsol.2.2 (1 - t) (hmaps ht)).1 - (hsol.2.2 1 ⟨zero_le_one, le_rfl⟩).1 + huv
  have hc2 := intervalIntegral.integral_comp_sub_left (fun s ↦ (c s : ℂ)⁻¹ ^ 2 * u s) 1 (a :=
    0) (b := t)
  rw [sub_zero] at hc2
  have hcg : (∫ s in (0 : ℝ)..t, (c s : ℂ)⁻¹ ^ 2 * u (1 - s)) =
      ∫ s in (0 : ℝ)..t, (c (1 - s) : ℂ)⁻¹ ^ 2 * u (1 - s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h_ae] with s hs hsm
    rw [hs (by rw [uIoc_of_le ht.1] at hsm; exact ⟨hsm.1.le, hsm.2.trans ht.2⟩)]
  have hint_01 : IntegrableOn (fun s ↦ (c s : ℂ)⁻¹ ^ 2 * u s) (Icc 0 1) volume := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hsol.1
    have hcm : AEStronglyMeasurable (fun s ↦ (c s : ℂ)⁻¹ ^ 2) (volume.restrict (Icc 0 1)) := by
      simpa [Complex.ofReal_pow, Complex.ofReal_inv] using
        Complex.continuous_ofReal.comp_aestronglyMeasurable (hmed.2.1.aestronglyMeasurable 0 1)
    refine ((hmed.2.1.integrableOn 0 1).mul_const (max K 0)).mono'
      (hcm.mul (hsol.1.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      ← inv_pow]
    exact mul_le_mul_of_nonneg_left ((hK s hs).trans (le_max_left K 0)) (sq_nonneg _)
  have hsu := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (hmaps ht).1).mpr
      (hint_01.mono_set (Icc_subset_Icc_right (hmaps ht).2)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (hmaps ht).2).mpr
      (hint_01.mono_set (Icc_subset_Icc_left (hmaps ht).1)))
  have hv_eq : -v (1 - t) =
    -v (1 - 0) - ω ^ 2 * ∫ s in (0 : ℝ)..t, (c s : ℂ)⁻¹ ^ 2 * u (1 - s) := by
    rw [sub_zero, hcg, hc2]
    linear_combination -(hsol.2.2 (1 - t) (hmaps ht)).2 + (hsol.2.2 1 ⟨zero_le_one, le_rfl⟩).2 +
      ω ^ 2 * hsu
  exact ⟨hu_eq, hv_eq⟩

/-- **Parity of antiperiodic band-edge eigenmodes (`T 0 0 = -1`)**: when `T 0 1 = 0` (`T 1 0 ≠ 0`)
any antiperiodic solution is even about `1 / 2`; when `T 1 0 = 0` (`T 0 1 ≠ 0`) it is odd. -/
theorem sshPeriodicMedium_antiperiodic_parity {r d a ω₁ : ℝ} {u v : ℝ → ℂ}
    (hr : 0 < r)
    (hT00 : (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 0 0 = -1)
    (hsol : IsHelmholtzSolOn (sshPeriodicMedium r d a) (ω₁ : ℂ) 0 1 u v)
    (hu : u 1 = -u 0) (hv : v 1 = -v 0) :
    ((helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 0 1 = 0 →
      (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 1 0 ≠ 0 →
      ∀ x ∈ Set.Icc 0 1, u (1 - x) = u x) ∧
    ((helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 1 0 = 0 →
      (helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1) 0 1 ≠ 0 →
      ∀ x ∈ Set.Icc 0 1, u (1 - x) = -u x) := by
  have hmed := isPeriodicSymmetricMedium_sshPeriodicMedium (d := d) (a := a) hr
  set T := helmholtzTransferMatrix (sshPeriodicMedium r d a) ω₁ 0 1
  have hT11 : T 1 1 = -1 := by
    have h11 := (hmed.transfer_symm_rel ω₁).2.2; change T 0 0 = T 1 1 at h11; rw [← h11]; exact hT00
  have hmul := helmholtzTransferMatrix_map_ofReal_mulVec zero_le_one hmed.2.1
    (Complex.ofReal_im ω₁) hsol
  have hrow0 : (T 0 0 : ℂ) * u 0 + (T 0 1 : ℂ) * v 0 = -u 0 := by
    simpa [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu] using (congrFun hmul 0).symm
  have hrow1 : (T 1 0 : ℂ) * u 0 + (T 1 1 : ℂ) * v 0 = -v 0 := by
    simpa [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv] using (congrFun hmul 1).symm
  have href := isHelmholtzSolOn_reflect_unit hmed hsol
  refine ⟨fun _ hT10 x hx ↦ ?_, fun _ hT01 x hx ↦ ?_⟩
  · have hu0 : u 0 = 0 := (mul_eq_zero.mp (by
      rw [hT11, Complex.ofReal_neg, Complex.ofReal_one] at hrow1; linear_combination hrow1 :
        (T 1 0 : ℂ) * u 0 = 0)).resolve_left (Complex.ofReal_ne_zero.mpr hT10)
    exact (eqOn_of_isHelmholtzSolOn_eq_at hmed.2.1 href hsol ⟨le_rfl, zero_le_one⟩
      (by simp [hu, hu0]) (by simp [hv])).1 hx
  · have hv0 : v 0 = 0 := (mul_eq_zero.mp (by
      rw [hT00, Complex.ofReal_neg, Complex.ofReal_one] at hrow0; linear_combination hrow0 :
        (T 0 1 : ℂ) * v 0 = 0)).resolve_left (Complex.ofReal_ne_zero.mpr hT01)
    simpa using congrArg Neg.neg ((eqOn_of_isHelmholtzSolOn_eq_at hmed.2.1 href.neg hsol
      ⟨le_rfl, zero_le_one⟩ (by simp [hu]) (by simp [hv, hv0])).1 hx)

end BandGapAndParity

/-! ### 3. Zak Phase (`\varphi_\mathrm{z}`), Quantization, and Witnesses -/

section ZakPhase

/-- Zak phase `\varphi_\mathrm{z}` of a normalized Bloch mode family `u α x` on `[0, h]`. -/
@[expose] noncomputable def zakPhase (h : ℝ) (u : ℝ → ℝ → ℂ) : ℂ :=
  Complex.I * ∫ α in (-Real.pi / h)..(Real.pi / h),
    ∫ x in (0 : ℝ)..h, starRingEnd ℂ (u α x) * deriv (fun β ↦ u β x) α

/-- Definitional unfolding of `Papers.arxiv_2202_07324.zakPhase`. -/
theorem zakPhase_def (h : ℝ) (u : ℝ → ℝ → ℂ) :
    zakPhase h u = Complex.I * ∫ α in (-Real.pi / h)..(Real.pi / h),
      ∫ x in (0 : ℝ)..h, starRingEnd ℂ (u α x) * deriv (fun β ↦ u β x) α := rfl

private lemma continuousOn_intervalIntegral_of_prod {a b c d : ℝ} (hcd : c ≤ d)
    {F : ℝ → ℝ → ℂ} (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun α ↦ ∫ x in c..d, F α x) (Icc a b) := fun α₀ hα₀ ↦ by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ max C 0)
    (μ := volume) (a := c) (b := d) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with α hα
    rw [uIoc_of_le hcd]
    exact ((hF.comp (by fun_prop : Continuous fun x : ℝ ↦ (α, x)).continuousOn
      (fun x hx ↦ ⟨hα, hx⟩)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with α hα
    exact Eventually.of_forall fun x hx ↦ by
      rw [uIoc_of_le hcd] at hx; exact (hC (α, x) ⟨hα,
        Ioc_subset_Icc_self hx⟩).trans (le_max_left C 0)
  · exact Eventually.of_forall fun x hx ↦ by
      rw [uIoc_of_le hcd] at hx
      exact hF.comp (by fun_prop : Continuous fun α : ℝ ↦ (α, x)).continuousOn
        (fun α hα ↦ ⟨hα, Ioc_subset_Icc_self hx⟩) α₀ hα₀

/-- Exact Zak-phase evaluation under inversion symmetry `(α, x) ↦ (-α, h - x)` and gauge `γ`:
`\varphi_\mathrm{z} = γ(\pi/h) - γ(0)`. -/
theorem zakPhase_eq_of_symm_periodic_gauge {h : ℝ} (hh : 0 < h)
    {u u' : ℝ → ℝ → ℂ} {γ γ' : ℝ → ℝ}
    (hcont_u : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      (Icc (-Real.pi / h) (Real.pi / h) ×ˢ Icc 0 h))
    (hcont_u' : ContinuousOn (fun p : ℝ × ℝ ↦ u' p.1 p.2)
      (Icc (-Real.pi / h) (Real.pi / h) ×ˢ Icc 0 h))
    (hderiv_u : ∀ α ∈ Icc (-Real.pi / h) (Real.pi / h), ∀ x ∈ Icc 0 h,
      HasDerivAt (fun β ↦ u β x) (u' α x) α)
    (hnorm : ∀ α ∈ Icc (-Real.pi / h) (Real.pi / h), ∫ x in (0 : ℝ)..h, (‖u α x‖ ^ 2 : ℝ) = 1)
    (hcont_γ' : ContinuousOn γ' (Icc 0 (Real.pi / h)))
    (hderiv_γ : ∀ α ∈ Icc 0 (Real.pi / h), HasDerivAt γ (γ' α) α)
    (hsymm : ∀ α ∈ Icc 0 (Real.pi / h), ∀ x ∈ Icc 0 h,
      u (-α) x = Complex.exp (Complex.I * γ α) * u α (h - x)) :
    zakPhase h u = ((γ (Real.pi / h) - γ 0 : ℝ) : ℂ) := by
  set L := Real.pi / h; have hL : 0 < L := div_pos Real.pi_pos hh
  have hnegL : -Real.pi / h = -L := by simp [L, neg_div]
  let A : ℝ → ℂ := fun α ↦ ∫ x in (0 : ℝ)..h, starRingEnd ℂ (u α x) * u' α x
  have hA_cont : ContinuousOn A (Icc (-L) L) := continuousOn_intervalIntegral_of_prod hh.le
    ((Complex.continuous_conj.comp_continuousOn (hcont_u.mono (by rw [hnegL]))).mul
      (hcont_u'.mono (by rw [hnegL])))
  have hA_int1 : IntervalIntegrable A volume (-L) 0 :=
    (hA_cont.mono (Icc_subset_Icc_right hL.le)).intervalIntegrable_of_Icc (by linarith)
  have hA_int2 : IntervalIntegrable A volume 0 L :=
    (hA_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hL.le
  have hA_int_neg : IntervalIntegrable (fun α ↦ A (-α)) volume 0 L :=
    (hA_cont.comp continuousOn_neg (fun α hα ↦ ⟨by linarith [hα.2],
      by linarith [hα.1]⟩)).intervalIntegrable_of_Icc hL.le
  have hsplit : (∫ α in (-L)..L, A α) = (∫ α in 0..L, (A (-α) + A α)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hA_int1 hA_int2,
      show (∫ α in (-L)..0, A α) = ∫ α in (0 : ℝ)..L, A (-α) from by
        rw [intervalIntegral.integral_comp_neg]; simp,
      intervalIntegral.integral_add hA_int_neg hA_int2]
  have hpair_Ioo : ∀ α ∈ Ioo 0 L, A (-α) + A α = -Complex.I * (γ' α : ℂ) := fun α hα ↦ by
    have hα_pos : α ∈ Icc 0 L := Ioo_subset_Icc_self hα
    have hα_mem : α ∈ Icc (-Real.pi / h) (Real.pi / h) := by
      rw [hnegL]; exact ⟨by linarith [hα.1], hα.2.le⟩
    have hnα_mem : -α ∈ Icc (-Real.pi / h) (Real.pi / h) := by
      rw [hnegL]; exact ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have h_deriv_neg : ∀ x ∈ Icc 0 h, u' (-α) x = -Complex.exp (Complex.I * γ α) *
        (Complex.I * (γ' α : ℂ) * u α (h - x) + u' α (h - x)) := fun x hx ↦ by
      have hL_d : HasDerivAt (fun β ↦ u (-β) x) (-u' (-α) x) α :=
        ((hderiv_u (-α) hnα_mem x hx).scomp α (hasDerivAt_neg' α)).congr_deriv
          (by rw [neg_smul, one_smul])
      have hγ_c : HasDerivAt (fun β ↦ Complex.exp (Complex.I * (γ β : ℂ)))
          ((Complex.I * (γ' α : ℂ)) * Complex.exp (Complex.I * (γ α : ℂ))) α := by
        convert ((hasDerivAt_const α Complex.I).mul
          (hderiv_γ α (by simpa [L] using hα_pos)).ofReal_comp).cexp using 1
        simp [mul_comm]
      have hR_d := hγ_c.mul (hderiv_u α hα_mem (h - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      have hev : (fun β ↦ u (-β) x) =ᶠ[𝓝 α] (fun β ↦ Complex.exp (Complex.I * γ β) * u β (h -
        x)) := by
        filter_upwards [Icc_mem_nhds hα.1 hα.2] with β hβ; exact hsymm β hβ x hx
      linear_combination -(hL_d.congr_of_eventuallyEq hev.symm).unique hR_d
    have hconj_exp : starRingEnd ℂ (Complex.exp (Complex.I * γ α)) * Complex.exp (Complex.I * γ α) =
      1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]; simp
    have hu_sub : ContinuousOn (fun x : ℝ ↦ u α (h - x)) (Icc 0 h) :=
      hcont_u.comp (by fun_prop : Continuous fun x : ℝ ↦ (α, h - x)).continuousOn
        (fun x hx ↦ ⟨hα_mem, ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩)
    have hu'_sub : ContinuousOn (fun x : ℝ ↦ u' α (h - x)) (Icc 0 h) :=
      hcont_u'.comp (by fun_prop : Continuous fun x : ℝ ↦ (α, h - x)).continuousOn
        (fun x hx ↦ ⟨hα_mem, ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩)
    have hA_neg_eq : A (-α) = ∫ x in (0 : ℝ)..h, (-(Complex.I * (γ' α : ℂ) *
        (‖u α (h - x)‖ ^ 2 : ℂ)) - starRingEnd ℂ (u α (h - x)) * u' α (h - x)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
      rw [uIoc_of_le hh.le] at hx; have hx' := Ioc_subset_Icc_self hx
      rw [hsymm α (by simpa [L] using hα_pos) x hx', h_deriv_neg x hx', map_mul]
      have hsq : starRingEnd ℂ (u α (h - x)) * u α (h - x) = (‖u α (h - x)‖ ^ 2 : ℂ) :=
        Complex.conj_mul' _
      calc (starRingEnd ℂ (Complex.exp (Complex.I * γ α)) * starRingEnd ℂ (u α (h - x))) *
            (-Complex.exp (Complex.I * γ α) * (Complex.I * (γ' α : ℂ) * u α (h - x) + u' α (h - x)))
          = -(starRingEnd ℂ (Complex.exp (Complex.I * γ α)) * Complex.exp (Complex.I * γ α)) *
              (Complex.I * (γ' α : ℂ) * (starRingEnd ℂ (u α (h - x)) * u α (h - x)) +
                starRingEnd ℂ (u α (h - x)) * u' α (h - x)) := by ring
        _ = -(Complex.I * (γ' α : ℂ) * (‖u α (h - x)‖ ^ 2 : ℂ)) -
              starRingEnd ℂ (u α (h - x)) * u' α (h - x) := by rw [hconj_exp, hsq]; ring
    have hnorm_c : (∫ x in (0 : ℝ)..h, (‖u α (h - x)‖ ^ 2 : ℂ)) = 1 := by
      have hc := intervalIntegral.integral_comp_sub_left
        (fun y ↦ (‖u α y‖ ^ 2 : ℂ)) h (a := 0) (b := h)
      rw [sub_zero, sub_self] at hc
      have hint : IntervalIntegrable (fun x ↦ (‖u α x‖ ^ 2 : ℝ)) volume 0 h :=
        ContinuousOn.intervalIntegrable_of_Icc hh.le
          (((hcont_u.comp (by fun_prop : Continuous fun x : ℝ ↦ (α, x)).continuousOn
            (fun x hx ↦ ⟨hα_mem, hx⟩)).norm).pow 2)
      have hcast := Complex.ofRealCLM.intervalIntegral_comp_comm hint
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow, hnorm α hα_mem,
        Complex.ofReal_one] at hcast
      exact hc.trans hcast
    have hint1 : IntervalIntegrable (fun x ↦ -(Complex.I * (γ' α : ℂ) * (‖u α (h -
      x)‖ ^ 2 : ℂ))) volume 0 h :=
      (((continuousOn_const : ContinuousOn (fun _ ↦ Complex.I * (γ' α : ℂ)) (Icc 0 h)).mul
        ((Complex.continuous_ofReal.comp_continuousOn hu_sub.norm).pow 2)).intervalIntegrable_of_Icc
          hh.le).neg
    have hint2 : IntervalIntegrable (fun x ↦ starRingEnd ℂ (u α (h - x)) * u' α (h -
      x)) volume 0 h :=
      ((Complex.continuous_conj.comp_continuousOn hu_sub).mul
        hu'_sub).intervalIntegrable_of_Icc hh.le
    have hA_sub : (∫ x in (0 : ℝ)..h, starRingEnd ℂ (u α (h - x)) * u' α (h - x)) = A α := by
      simpa using intervalIntegral.integral_comp_sub_left
        (fun y ↦ starRingEnd ℂ (u α y) * u' α y) h (a := 0) (b := h)
    rw [hA_neg_eq, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, hnorm_c, hA_sub]; dsimp only [A]; ring
  rw [zakPhase_def, hnegL]
  have hcongr1 : (∫ α in (-L)..L, ∫ x in (0 : ℝ)..h,
    starRingEnd ℂ (u α x) * deriv (fun β ↦ u β x) α) =
      ∫ α in (-L)..L, A α := intervalIntegral.integral_congr_ae (Eventually.of_forall fun α hα ↦ by
    rw [uIoc_of_le (by linarith : -L ≤ L)] at hα
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ by
      rw [uIoc_of_le hh.le] at hx
      rw [(hderiv_u α (by rw [hnegL]; exact Ioc_subset_Icc_self hα) x
        (Ioc_subset_Icc_self hx)).deriv]))
  have hcongr2 : (∫ α in (0 : ℝ)..L, (A (-α) + A α)) =
    ∫ α in (0 : ℝ)..L, (-Complex.I * (γ' α : ℂ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    have h_mem : ∀ᵐ α ∂volume.restrict (Ioc 0 L), α ∈ Ioo 0 L := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h_mem] with α hα hm
    rw [uIoc_of_le hL.le] at hm; exact hpair_Ioo α (hα hm)
  have hftc : (∫ α in (0 : ℝ)..L, γ' α) = γ L - γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun α hα ↦ hderiv_γ α (by simpa [uIcc_of_le hL.le, L] using hα))
    (hcont_γ'.intervalIntegrable_of_Icc hL.le)
  have hftc_c : (∫ α in (0 : ℝ)..L, (γ' α : ℂ)) = ((γ L - γ 0 : ℝ) : ℂ) := by
    have hγ_int : IntervalIntegrable γ' volume 0 L := hcont_γ'.intervalIntegrable_of_Icc hL.le
    have hcast := Complex.ofRealCLM.intervalIntegral_comp_comm hγ_int
    simp only [Complex.ofRealCLM_apply, hftc] at hcast; exact hcast
  rw [hcongr1, hsplit, hcongr2, intervalIntegral.integral_const_mul, hftc_c]
  calc Complex.I * (-Complex.I * ((γ L - γ 0 : ℝ) : ℂ))
      = -(Complex.I * Complex.I) * ((γ L - γ 0 : ℝ) : ℂ) := by ring
    _ = ((γ (Real.pi / h) - γ 0 : ℝ) : ℂ) := by dsimp only [L]; simp

/-- **Zak phase parity quantization**: under inversion symmetry and periodic Bloch gauge,
`\varphi_\mathrm{z} \equiv 0 \pmod{2\pi}` when `u (π/h)` is even about `h/2`, and
`\varphi_\mathrm{z} \equiv \pi \pmod{2\pi}` when `u (π/h)` is odd about `h/2`. -/
theorem zakPhase_quantized_of_symm_periodic_gauge {h : ℝ} (hh : 0 < h)
    {u u' : ℝ → ℝ → ℂ} {γ γ' : ℝ → ℝ}
    (hcont_u : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      (Icc (-Real.pi / h) (Real.pi / h) ×ˢ Icc 0 h))
    (hcont_u' : ContinuousOn (fun p : ℝ × ℝ ↦ u' p.1 p.2)
      (Icc (-Real.pi / h) (Real.pi / h) ×ˢ Icc 0 h))
    (hderiv_u : ∀ α ∈ Icc (-Real.pi / h) (Real.pi / h), ∀ x ∈ Icc 0 h,
      HasDerivAt (fun β ↦ u β x) (u' α x) α)
    (hnorm : ∀ α ∈ Icc (-Real.pi / h) (Real.pi / h), ∫ x in (0 : ℝ)..h, (‖u α x‖ ^ 2 : ℝ) = 1)
    (hcont_γ' : ContinuousOn γ' (Icc 0 (Real.pi / h)))
    (hderiv_γ : ∀ α ∈ Icc 0 (Real.pi / h), HasDerivAt γ (γ' α) α)
    (hsymm : ∀ α ∈ Icc 0 (Real.pi / h), ∀ x ∈ Icc 0 h,
      u (-α) x = Complex.exp (Complex.I * γ α) * u α (h - x))
    (heven0 : ∀ x ∈ Icc 0 h, u 0 (h - x) = u 0 x)
    (hper : ∀ x ∈ Icc 0 h, u (Real.pi / h) x = u (-Real.pi / h) x) :
    ((∀ x ∈ Icc 0 h, u (Real.pi / h) (h - x) = u (Real.pi / h) x) →
      ∃ k : ℤ, zakPhase h u = 2 * Real.pi * k) ∧
    ((∀ x ∈ Icc 0 h, u (Real.pi / h) (h - x) = -u (Real.pi / h) x) →
      ∃ k : ℤ, zakPhase h u = Real.pi + 2 * Real.pi * k) := by
  have hL : 0 < Real.pi / h := div_pos Real.pi_pos hh
  have hnegL : -Real.pi / h = -(Real.pi / h) := by ring
  have hzak := zakPhase_eq_of_symm_periodic_gauge hh hcont_u hcont_u' hderiv_u hnorm hcont_γ'
    hderiv_γ hsymm
  have hexp_int : ∀ θ : ℝ, Complex.exp (Complex.I * θ) = 1 → ∃ k : ℤ, θ = 2 * Real.pi * k := by
    intro θ hθ; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hθ
    have him := congrArg Complex.im hk
    have h1 : (Complex.I * (θ : ℂ)).im = θ := by simp
    have h2 : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by simp
    rw [h1, h2] at him; exact ⟨k, by linarith⟩
  have hexp_from_norm : ∀ (α : ℝ) (c : ℂ), α ∈ Icc (-Real.pi / h) (Real.pi / h) →
      (∀ x ∈ Icc 0 h, u α x = c * u α x) → c = 1 := by
    intro α c hα hscale
    have hint : IntervalIntegrable (fun x ↦ (‖u α x‖ ^ 2 : ℝ)) volume 0 h :=
      ContinuousOn.intervalIntegrable_of_Icc hh.le (((hcont_u.comp
        (by fun_prop : Continuous fun x : ℝ ↦ (α, x)).continuousOn (fun x hx ↦ ⟨hα,
          hx⟩)).norm).pow 2)
    have hnorm_c : (∫ x in (0 : ℝ)..h, (‖u α x‖ ^ 2 : ℂ)) = 1 := by
      have hcast := Complex.ofRealCLM.intervalIntegral_comp_comm hint
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow, hnorm α hα,
        Complex.ofReal_one] at hcast
      exact hcast
    have heq_int : (∫ x in (0 : ℝ)..h, (‖u α x‖ ^ 2 : ℂ)) =
      c * ∫ x in (0 : ℝ)..h, (‖u α x‖ ^ 2 : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
      rw [uIoc_of_le hh.le] at hx
      calc (‖u α x‖ ^ 2 : ℂ) = starRingEnd ℂ (u α x) * u α x := (Complex.conj_mul' _).symm
        _ = starRingEnd ℂ (u α x) * (c * u α x) := by rw [← hscale x (Ioc_subset_Icc_self hx)]
        _ = c * (‖u α x‖ ^ 2 : ℂ) := by rw [← Complex.conj_mul']; ring
    rw [hnorm_c, mul_one] at heq_int; exact heq_int.symm
  obtain ⟨k₀, hk₀⟩ := hexp_int (γ 0) (hexp_from_norm 0 (Complex.exp (Complex.I * γ 0))
    ⟨by linarith [hL], hL.le⟩ (fun x hx ↦ by
      have h0 := hsymm 0 (left_mem_Icc.mpr hL.le) x hx; rw [neg_zero, heven0 x hx] at h0; exact h0))
  refine ⟨fun hevenL ↦ ?_, fun hoddL ↦ ?_⟩
  · obtain ⟨k₁, hk₁⟩ := hexp_int (γ (Real.pi / h))
      (hexp_from_norm (Real.pi / h) (Complex.exp (Complex.I * γ (Real.pi / h)))
        ⟨by linarith [hL], le_rfl⟩ (fun x hx ↦ by
          have h1 := hsymm (Real.pi / h) (right_mem_Icc.mpr hL.le) x hx
          rw [← hnegL, ← hper x hx, hevenL x hx] at h1; exact h1))
    refine ⟨k₁ - k₀, ?_⟩; rw [hzak, hk₁, hk₀]; push_cast; ring
  · have hexp_neg : Complex.exp (Complex.I * γ (Real.pi / h)) = -1 := by
      have hc := hexp_from_norm (Real.pi / h) (-Complex.exp (Complex.I * γ (Real.pi / h)))
        ⟨by linarith [hL], le_rfl⟩ fun x hx ↦ by
        have h1 := hsymm (Real.pi / h) (right_mem_Icc.mpr hL.le) x hx
        rw [← hnegL, ← hper x hx, hoddL x hx] at h1; linear_combination h1
      linear_combination -hc
    obtain ⟨k₁, hk₁⟩ := hexp_int (γ (Real.pi / h) - Real.pi) (by
      rw [show Complex.I * ((γ (Real.pi / h) - Real.pi : ℝ) : ℂ) =
          Complex.I * γ (Real.pi / h) + (-(Real.pi * Complex.I)) by push_cast; ring,
        Complex.exp_add, hexp_neg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num)
    refine ⟨k₁ - k₀, ?_⟩
    rw [hzak, show γ (Real.pi / h) = Real.pi + 2 * Real.pi * k₁ by linarith, hk₀]; push_cast; ring

/-- Non-vacuous witness of the trivial Zak phase `φ_z = 0` (`h = 1`, constant mode `u₀ ≡ 1`). -/
theorem exists_nonvacuous_zakPhase_zero :
    ∃ (u u' : ℝ → ℝ → ℂ) (γ γ' : ℝ → ℝ),
      ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc (-Real.pi / 1) (Real.pi / 1) ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ u' p.1 p.2) (Icc (-Real.pi / 1) (Real.pi / 1) ×ˢ Icc 0 1) ∧
      (∀ α ∈ Icc (-Real.pi / 1) (Real.pi / 1), ∀ x ∈ Icc 0 1,
        HasDerivAt (fun β ↦ u β x) (u' α x) α) ∧
      (∀ α ∈ Icc (-Real.pi / 1) (Real.pi / 1), ∫ x in (0 : ℝ)..1, (‖u α x‖ ^ 2 : ℝ) = 1) ∧
      ContinuousOn γ' (Icc 0 (Real.pi / 1)) ∧
      (∀ α ∈ Icc 0 (Real.pi / 1), HasDerivAt γ (γ' α) α) ∧
      (∀ α ∈ Icc 0 (Real.pi / 1), ∀ x ∈ Icc 0 1,
        u (-α) x = Complex.exp (Complex.I * γ α) * u α (1 - x)) ∧
      (∀ x ∈ Icc 0 1, u 0 (1 - x) = u 0 x) ∧
      (∀ x ∈ Icc 0 1, u (Real.pi / 1) x = u (-Real.pi / 1) x) ∧
      (∀ x ∈ Icc 0 1, u (Real.pi / 1) (1 - x) = u (Real.pi / 1) x) ∧
      zakPhase 1 u = 0 := by
  refine ⟨fun _ _ ↦ 1, fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    continuousOn_const, continuousOn_const, fun α _ x _ ↦ hasDerivAt_const α 1,
    fun _ _ ↦ by simp, continuousOn_const, fun α _ ↦ hasDerivAt_const α 0,
    fun _ _ _ _ ↦ by simp, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  rw [zakPhase_eq_of_symm_periodic_gauge zero_lt_one continuousOn_const continuousOn_const
    (fun α _ x _ ↦ hasDerivAt_const α 1) (fun _ _ ↦ by simp) continuousOn_const
    (fun α _ ↦ hasDerivAt_const α 0) (fun _ _ _ _ ↦ by simp)]; simp

/-- Non-vacuous witness of the topological Zak phase `φ_z = π` (`h = 1`, twisting Bloch family). -/
theorem exists_nonvacuous_zakPhase_pi :
    ∃ (u u' : ℝ → ℝ → ℂ) (γ γ' : ℝ → ℝ),
      ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc (-Real.pi / 1) (Real.pi / 1) ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ u' p.1 p.2) (Icc (-Real.pi / 1) (Real.pi / 1) ×ˢ Icc 0 1) ∧
      (∀ α ∈ Icc (-Real.pi / 1) (Real.pi / 1), ∀ x ∈ Icc 0 1,
        HasDerivAt (fun β ↦ u β x) (u' α x) α) ∧
      (∀ α ∈ Icc (-Real.pi / 1) (Real.pi / 1), ∫ x in (0 : ℝ)..1, (‖u α x‖ ^ 2 : ℝ) = 1) ∧
      ContinuousOn γ' (Icc 0 (Real.pi / 1)) ∧
      (∀ α ∈ Icc 0 (Real.pi / 1), HasDerivAt γ (γ' α) α) ∧
      (∀ α ∈ Icc 0 (Real.pi / 1), ∀ x ∈ Icc 0 1,
        u (-α) x = Complex.exp (Complex.I * γ α) * u α (1 - x)) ∧
      (∀ x ∈ Icc 0 1, u 0 (1 - x) = u 0 x) ∧
      (∀ x ∈ Icc 0 1, u (Real.pi / 1) x = u (-Real.pi / 1) x) ∧
      (∀ x ∈ Icc 0 1, u (Real.pi / 1) (1 - x) = -u (Real.pi / 1) x) ∧
      zakPhase 1 u = Real.pi := by
  let v : ℝ → ℝ → ℂ := fun α x ↦
    (Real.cos (α / 2) : ℂ) +
      Complex.I * (Real.sin (α / 2) : ℂ) * (Real.sqrt 3 : ℂ) * (2 * (x : ℂ) - 1)
  let u : ℝ → ℝ → ℂ := fun α x ↦ Complex.exp (-Complex.I * (α : ℂ) / 2) * v α x
  let v' : ℝ → ℝ → ℂ := fun α x ↦ (-(1 / 2 : ℂ) * (Real.sin (α / 2) : ℂ)) +
    Complex.I * ((1 / 2 : ℂ) * (Real.cos (α / 2) : ℂ)) * (Real.sqrt 3 : ℂ) * (2 * (x : ℂ) - 1)
  let u' : ℝ → ℝ → ℂ :=
    fun α x ↦ (-Complex.I / 2) * Complex.exp (-Complex.I * (α : ℂ) / 2) * v α x +
    Complex.exp (-Complex.I * (α : ℂ) / 2) * v' α x
  have hcont_u : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      (Icc (-Real.pi / 1) (Real.pi / 1) ×ˢ Icc 0 1) := by dsimp only [u, v]; fun_prop
  have hcont_u' : ContinuousOn (fun p : ℝ × ℝ ↦ u' p.1 p.2)
      (Icc (-Real.pi / 1) (Real.pi / 1) ×ˢ Icc 0 1) := by dsimp only [u', v, v']; fun_prop
  have hderiv_u : ∀ α ∈ Icc (-Real.pi / 1) (Real.pi / 1), ∀ x ∈ Icc 0 1,
      HasDerivAt (fun β ↦ u β x) (u' α x) α := fun α _ x _ ↦ by
    have hd_exp : HasDerivAt (fun β : ℝ ↦ Complex.exp (-Complex.I * (β : ℂ) / 2))
        ((-Complex.I / 2) * Complex.exp (-Complex.I * (α : ℂ) / 2)) α := by
      simpa [mul_comm] using
        ((((hasDerivAt_id α).ofReal_comp.const_mul (-Complex.I)).div_const 2)).cexp
    have hd_cos : HasDerivAt (fun β : ℝ ↦ (Real.cos (β / 2) : ℂ))
        (-(1 / 2 : ℂ) * (Real.sin (α / 2) : ℂ)) α := by
      refine ((Real.hasDerivAt_cos (α / 2)).comp α
        ((hasDerivAt_id α).div_const 2)).ofReal_comp.congr_deriv ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]; ring
    have hd_sin : HasDerivAt (fun β : ℝ ↦ (Real.sin (β / 2) : ℂ))
        ((1 / 2 : ℂ) * (Real.cos (α / 2) : ℂ)) α := by
      refine ((Real.hasDerivAt_sin (α / 2)).comp α
        ((hasDerivAt_id α).div_const 2)).ofReal_comp.congr_deriv ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]; ring
    have hd_v : HasDerivAt (fun β ↦ v β x) (v' α x) α := by
      convert hd_cos.add ((hd_sin.const_mul Complex.I).mul_const (Real.sqrt 3 : ℂ) |>.mul_const
        (2 * (x : ℂ) - 1)) using 1
    convert hd_exp.mul hd_v using 1
  have hnorm : ∀ α ∈ Icc (-Real.pi / 1) (Real.pi / 1),
      ∫ x in (0 : ℝ)..1, (‖u α x‖ ^ 2 : ℝ) = 1 := fun α _ ↦ by
    have hnorm_exp : ‖Complex.exp (-Complex.I * (α : ℂ) / 2)‖ = 1 := by
      rw [show -Complex.I * (α : ℂ) / 2 = ((-α / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-α / 2)
    have hsq_eq : ∀ x : ℝ, ‖u α x‖ ^ 2 =
        Real.cos (α / 2) ^ 2 + 3 * Real.sin (α / 2) ^ 2 * (2 * x - 1) ^ 2 := fun x ↦ by
      rw [show u α x = Complex.exp (-Complex.I * (α : ℂ) / 2) * v α x from rfl, norm_mul,
        hnorm_exp, one_mul, Complex.sq_norm, Complex.normSq_apply]
      have hv_split : v α x = ((Real.cos (α / 2) : ℝ) : ℂ) +
          (((Real.sin (α / 2) * Real.sqrt 3 * (2 * x - 1) : ℝ) : ℂ)) * Complex.I := by
        dsimp only [v]; push_cast; ring
      have hre : (v α x).re = Real.cos (α / 2) := by
        rw [hv_split]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
      have him : (v α x).im = Real.sin (α / 2) * Real.sqrt 3 * (2 * x - 1) := by
        rw [hv_split]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add]
      rw [hre, him]; have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linear_combination Real.sin (α / 2) ^ 2 * (2 * x - 1) ^ 2 * h3
    have hint_poly : (∫ x in (0 : ℝ)..1, (2 * x - 1) ^ 2) = 1 / 3 := by
      have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ (2 * t - 1) ^ 3 / 6) ((2 * x - 1) ^ 2) x := fun x _ ↦
        (((((hasDerivAt_id' x).const_mul 2).sub_const 1).pow 3).div_const 6).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]; norm_num
    simp_rw [hsq_eq]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (IntervalIntegrable.const_mul (Continuous.intervalIntegrable (by fun_prop) 0 1) _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_poly]
    simp only [sub_zero, smul_eq_mul, one_mul]; linear_combination Real.cos_sq_add_sin_sq (α / 2)
  have hsymm : ∀ α ∈ Icc 0 (Real.pi / 1), ∀ x ∈ Icc 0 1,
      u (-α) x = Complex.exp (Complex.I * α) * u α (1 - x) := fun α _ x _ ↦ by
    have hexp : Complex.exp (-Complex.I * ((-α : ℝ) : ℂ) / 2) =
        Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * (α : ℂ) / 2) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hv : v (-α) x = v α (1 - x) := by
      simp only [v, neg_div, Real.cos_neg, Real.sin_neg]; push_cast; ring
    simp only [u, hexp, hv, mul_assoc]
  have hoddL : ∀ x ∈ Icc 0 1, u (Real.pi / 1) (1 - x) = -u (Real.pi / 1) x := fun x _ ↦ by
    have hv_odd : v (Real.pi / 1) (1 - x) = -v (Real.pi / 1) x := by
      simp only [v, div_one, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero,
        Complex.ofReal_one, zero_add]; push_cast; ring
    simp only [u, hv_odd, mul_neg]
  have hper : ∀ x ∈ Icc 0 1, u (Real.pi / 1) x = u (-Real.pi / 1) x := fun x hx ↦ by
    have hs := hsymm (Real.pi / 1) (right_mem_Icc.mpr (div_pos Real.pi_pos zero_lt_one).le) x hx
    have ho := hoddL x hx; simp only [div_one] at hs ho
    rw [ho, show Complex.I * (Real.pi : ℂ) =
      Real.pi * Complex.I by ring, Complex.exp_pi_mul_I] at hs
    rw [show -Real.pi / 1 = -Real.pi by ring, div_one]; linear_combination -hs
  refine ⟨u, u', fun α ↦ α, fun _ ↦ 1, hcont_u, hcont_u', hderiv_u, hnorm, continuousOn_const,
    fun α _ ↦ hasDerivAt_id α, hsymm, fun _ _ ↦ by simp [u, v], hper, hoddL, ?_⟩
  rw [zakPhase_eq_of_symm_periodic_gauge zero_lt_one hcont_u hcont_u' hderiv_u hnorm
    continuousOn_const (fun α _ ↦ hasDerivAt_id α) hsymm]; simp

end ZakPhase

end Papers.arxiv_2202_07324
