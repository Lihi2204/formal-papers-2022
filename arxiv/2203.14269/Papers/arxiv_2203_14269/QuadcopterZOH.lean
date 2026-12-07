module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Koegel, Mohamed Ibrahim, Christian
   Kallies, Rolf Findeisen, "Safe Hierarchical Model Predictive Control and Planning for
   Autonomous Systems", arXiv:2203.14269 (v1), https://arxiv.org/abs/2203.14269v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14269.QuadcopterDynamics

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Zero-Order Hold Controllability and 3D Quadcopter Spectral Bound

This auxiliary module proves controllability preservation under non-aliasing zero-order hold (ZOH)
sampling (`isControllable_zoh_of_isControllable`) via the complex Popov--Belevitch--Hautus (PBH)
criterion and generalized eigenspace reduction, together with the imaginary-part eigenvalue bound
`quadA3D_unit_leftEig_im_lt_one` for the concrete continuous-time 10-state linearized 3D quadcopter
matrix `quadA3D 1 1 1 10 1 1 1 1`.

## Main declarations

- `isControllable_zoh_of_isControllable`: ZOH discretization preserves controllability whenever
  sampling step `h > 0` satisfies the non-aliasing condition `h * |Im λ| < π` on all eigenvalues.
- `quadA3D_unit_leftEig_im_lt_one`: every left eigenvalue `λ` of `quadA3D 1 1 1 10 1 1 1 1`
  satisfies `|Im λ| < 1`.

## Source correspondence

Supports `arXiv:2203.14269v1` (`paper.tex`), Section 3 (Assumption 2) and Section 4 (3D quadcopter
ZOH discretization with `T_p = 0.5 s`, `T_t = 0.05 s`).

## Formalization Notes

None.
-/

public section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2203_14269

/-! ### 1. Controllability of ZOH discretization under non-aliasing sampling -/

private lemma matrix_map_exp_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    (NormedSpace.exp (t • A)).map (algebraMap ℝ ℂ) =
      NormedSpace.exp ((t : ℂ) • A.map (algebraMap ℝ ℂ)) := by
  have harg : (t : ℂ) • A.map (algebraMap ℝ ℂ) = (t • A).map (algebraMap ℝ ℂ) := by
    ext p q
    simp
  rw [harg]
  exact Matrix.exp_map_ofReal (t • A)

private lemma matrix_exp_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) :
    (NormedSpace.exp X)ᵀ = NormedSpace.exp (Xᵀ) := by
  let L : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
    ({ toFun := Matrix.transpose
       map_add' := Matrix.transpose_add
       map_smul' := fun c M ↦ by ext i j; simp } :
      Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ).toContinuousLinearMap
  have htsum : NormedSpace.exp X = ∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹ • X ^ k) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
  have htsumT : NormedSpace.exp (Xᵀ) = ∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹ • (Xᵀ) ^ k) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
  have hsum : Summable fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹ • X ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable (𝕂 := ℂ) X)
  calc (NormedSpace.exp X)ᵀ
      = L (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹ • X ^ k)) := by rw [htsum]; rfl
    _ = ∑' k : ℕ, L ((Nat.factorial k : ℂ)⁻¹ • X ^ k) := L.map_tsum hsum
    _ = ∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹ • (Xᵀ) ^ k) := by
        refine tsum_congr fun k ↦ ?_
        change ((Nat.factorial k : ℂ)⁻¹ • X ^ k)ᵀ = (Nat.factorial k : ℂ)⁻¹ • (Xᵀ) ^ k
        rw [Matrix.transpose_smul, Matrix.transpose_pow]
    _ = NormedSpace.exp (Xᵀ) := htsumT.symm

private lemma summable_pow_mul_inv_factorial (c : ℂ) :
    Summable fun k : ℕ ↦ c ^ k * (Nat.factorial k : ℂ)⁻¹ := by
  refine .of_norm ?_
  simpa [norm_mul, norm_pow, norm_inv, Complex.norm_natCast, div_eq_mul_inv] using
    Real.summable_pow_div_factorial ‖c‖

private lemma exp_mulVec_of_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) {w : n → ℂ} {c : ℂ} (hw : X *ᵥ w = c • w) :
    NormedSpace.exp X *ᵥ w = Complex.exp c • w := by
  let L : Matrix n n ℂ →L[ℂ] (n → ℂ) :=
    ({ toFun := fun M ↦ M *ᵥ w
       map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ w
       map_smul' := fun a M ↦ Matrix.smul_mulVec a M w } :
      Matrix n n ℂ →ₗ[ℂ] (n → ℂ)).toContinuousLinearMap
  have hpow : ∀ k : ℕ, (X ^ k) *ᵥ w = (c ^ k) • w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hw, smul_smul, pow_succ]
  have hsum : Summable fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹ • X ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable (𝕂 := ℂ) X)
  have hsum_c : Summable fun k : ℕ ↦ c ^ k * (Nat.factorial k : ℂ)⁻¹ :=
    summable_pow_mul_inv_factorial c
  have hmap :
      NormedSpace.exp X *ᵥ w = ∑' k : ℕ, (c ^ k * (Nat.factorial k : ℂ)⁻¹) • w := by
    calc NormedSpace.exp X *ᵥ w
        = L (NormedSpace.exp X) := rfl
      _ = L (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹ • X ^ k)) := by
          rw [NormedSpace.exp_eq_tsum ℂ]
      _ = ∑' k : ℕ, L ((Nat.factorial k : ℂ)⁻¹ • X ^ k) := L.map_tsum hsum
      _ = ∑' k : ℕ, (c ^ k * (Nat.factorial k : ℂ)⁻¹) • w := by
          refine tsum_congr fun k ↦ ?_
          change ((Nat.factorial k : ℂ)⁻¹ • X ^ k) *ᵥ w =
            (c ^ k * (Nat.factorial k : ℂ)⁻¹) • w
          rw [Matrix.smul_mulVec, hpow k, smul_smul, mul_comm]
  let S : ℂ →L[ℂ] (n → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight w
  have hsmul_sum :
      ∑' k : ℕ, (c ^ k * (Nat.factorial k : ℂ)⁻¹) • w =
        (∑' k : ℕ, c ^ k * (Nat.factorial k : ℂ)⁻¹) • w :=
    (S.map_tsum hsum_c).symm
  have hexp_c : Complex.exp c = ∑' k : ℕ, c ^ k * (Nat.factorial k : ℂ)⁻¹ := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
    refine tsum_congr fun k ↦ ?_
    simp [smul_eq_mul, mul_comm]
  rw [hmap, hsmul_sum, ← hexp_c]

private lemma zohInputMat_one_comm_and_mul_eq {n m : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℝ) :
    let M : Matrix n n ℝ := Dynamics.zohInputMat A 1 h
    A * M = M * A ∧
    A * M = Dynamics.zohStateMat A h - 1 ∧
    Dynamics.zohInputMat A B h = M * B := by
  intro M
  have hMB : Dynamics.zohInputMat A B h = M * B := by
    change Dynamics.zohInputMat A B h = Dynamics.zohInputMat A 1 h * B
    rw [Dynamics.zohInputMat_eq_integral_exp_mul, Dynamics.zohInputMat_eq_integral_exp_mul,
      Matrix.mul_one]
  have hAM : A * M = Dynamics.zohStateMat A h - 1 := by
    have hmul := Dynamics.mul_zohInputMat_add A (1 : Matrix n n ℝ) h
    rw [Matrix.mul_one] at hmul
    exact eq_sub_of_add_eq hmul
  have hcomm : A * M = M * A := by
    have hI : M = ∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • A) := by
      change Dynamics.zohInputMat A 1 h = _
      rw [Dynamics.zohInputMat_eq_integral_exp_mul, Matrix.mul_one]
    have hint : IntervalIntegrable (fun τ : ℝ ↦ NormedSpace.exp (τ • A)) volume 0 h :=
      (Dynamics.continuous_zohStateMat A).intervalIntegrable 0 h
    let L : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
      (LinearMap.mul ℝ (Matrix n n ℝ) A).toContinuousLinearMap
    let R : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
      ((LinearMap.mul ℝ (Matrix n n ℝ)).flip A).toContinuousLinearMap
    have hL : A * M = ∫ τ in (0 : ℝ)..h, A * NormedSpace.exp (τ • A) := by
      rw [hI]
      exact (L.intervalIntegral_comp_comm hint).symm
    have hR : M * A = ∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • A) * A := by
      rw [hI]
      exact (R.intervalIntegral_comp_comm hint).symm
    rw [hL, hR]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    exact (Dynamics.commute_zohStateMat A τ).eq
  exact ⟨hcomm, hAM, hMB⟩

private lemma matrix_map_mul_ofReal {r s t : Type*} [Fintype s]
    (X : Matrix r s ℝ) (Y : Matrix s t ℝ) :
    (X * Y).map (algebraMap ℝ ℂ) = X.map (algebraMap ℝ ℂ) * Y.map (algebraMap ℝ ℂ) := by
  ext i j
  simp [Matrix.mul_apply]

/-- ZOH discretization preserves controllability whenever sampling step `h > 0` satisfies the
non-aliasing condition `h * |Im λ| < π` on every left eigenvalue `λ` of `A`. -/
theorem isControllable_zoh_of_isControllable
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {h : ℝ} (hh : 0 < h)
    (hctrl : Matrix.IsControllable A B)
    (hspec : ∀ (lam : ℂ) (w : n → ℂ), w ≠ 0 →
      (Aᵀ.map Complex.ofRealHom) *ᵥ w = lam • w → h * |lam.im| < Real.pi) :
    Matrix.IsControllable (Dynamics.zohStateMat A h) (Dynamics.zohInputMat A B h) := by
  rw [Matrix.isControllable_real_iff_pbh] at hctrl ⊢
  intro μ v hv hΦv hBdv
  let M : Matrix n n ℝ := Dynamics.zohInputMat A 1 h
  obtain ⟨hcomm_AM, hAM_eq, hBd_eq⟩ := zohInputMat_one_comm_and_mul_eq A B h
  let AℂT : Matrix n n ℂ := Aᵀ.map (algebraMap ℝ ℂ)
  let BℂT : Matrix m n ℂ := Bᵀ.map (algebraMap ℝ ℂ)
  let MℂT : Matrix n n ℂ := Mᵀ.map (algebraMap ℝ ℂ)
  let ΦℂT : Matrix n n ℂ := (Dynamics.zohStateMat A h)ᵀ.map (algebraMap ℝ ℂ)
  have hΦℂT_eq : ΦℂT = NormedSpace.exp ((h : ℂ) • AℂT) := by
    change ((Dynamics.zohStateMat A h).map (algebraMap ℝ ℂ))ᵀ = _
    rw [Dynamics.zohStateMat_def, matrix_map_exp_ofReal, matrix_exp_transpose]
    rfl
  have hcomm_M : AℂT * MℂT = MℂT * AℂT := by
    have hT : Aᵀ * Mᵀ = Mᵀ * Aᵀ := by
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hcomm_AM]
    calc AℂT * MℂT = (Aᵀ * Mᵀ).map (algebraMap ℝ ℂ) := (matrix_map_mul_ofReal Aᵀ Mᵀ).symm
      _ = (Mᵀ * Aᵀ).map (algebraMap ℝ ℂ) := by rw [hT]
      _ = MℂT * AℂT := matrix_map_mul_ofReal Mᵀ Aᵀ
  have hAMℂ : AℂT * MℂT = ΦℂT - 1 := by
    have hT : Mᵀ * Aᵀ = (Dynamics.zohStateMat A h)ᵀ - 1 := by
      rw [← Matrix.transpose_mul, hAM_eq, Matrix.transpose_sub, Matrix.transpose_one]
    calc AℂT * MℂT = MℂT * AℂT := hcomm_M
      _ = (Mᵀ * Aᵀ).map (algebraMap ℝ ℂ) := (matrix_map_mul_ofReal Mᵀ Aᵀ).symm
      _ = ((Dynamics.zohStateMat A h)ᵀ - 1).map (algebraMap ℝ ℂ) := by rw [hT]
      _ = ΦℂT - 1 := by
          ext i j
          by_cases hij : i = j <;> simp [ΦℂT, hij]
  have hΦ_eq_add : ΦℂT = AℂT * MℂT + 1 := eq_add_of_sub_eq hAMℂ.symm
  have hcomm_ΦA : AℂT * ΦℂT = ΦℂT * AℂT := by
    rw [hΦ_eq_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc, ← hcomm_M, ← Matrix.mul_assoc]
  have hcomm_ΦM : MℂT * ΦℂT = ΦℂT * MℂT := by
    rw [hΦ_eq_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      ← Matrix.mul_assoc, hcomm_M, Matrix.mul_assoc]
  have hBdℂ : BℂT * MℂT = (Dynamics.zohInputMat A B h)ᵀ.map (algebraMap ℝ ℂ) := by
    have hT : Bᵀ * Mᵀ = (Dynamics.zohInputMat A B h)ᵀ := by
      rw [← Matrix.transpose_mul, ← hBd_eq]
    calc BℂT * MℂT = (Bᵀ * Mᵀ).map (algebraMap ℝ ℂ) := (matrix_map_mul_ofReal Bᵀ Mᵀ).symm
      _ = (Dynamics.zohInputMat A B h)ᵀ.map (algebraMap ℝ ℂ) := by rw [hT]
  have hpi_inj : ∀ {lam₁ lam₂ : ℂ},
      (∃ w₁ : n → ℂ, w₁ ≠ 0 ∧ AℂT *ᵥ w₁ = lam₁ • w₁) →
      (∃ w₂ : n → ℂ, w₂ ≠ 0 ∧ AℂT *ᵥ w₂ = lam₂ • w₂) →
      Complex.exp ((h : ℂ) * lam₁) = Complex.exp ((h : ℂ) * lam₂) → lam₁ = lam₂ := by
    rintro lam₁ lam₂ ⟨w₁, hw₁, hAw₁⟩ ⟨w₂, hw₂, hAw₂⟩ hexp
    have hb₁ : h * |lam₁.im| < Real.pi := hspec lam₁ w₁ hw₁ hAw₁
    have hb₂ : h * |lam₂.im| < Real.pi := hspec lam₂ w₂ hw₂ hAw₂
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hk_re : h * lam₁.re = h * lam₂.re := by
      have hre := congrArg Complex.re hk
      simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre
    have hk_im : h * lam₁.im - h * lam₂.im = 2 * Real.pi * (k : ℝ) := by
      have him := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat] at him
      linarith
    have hre_eq : lam₁.re = lam₂.re := mul_left_cancel₀ hh.ne' hk_re
    have hlt2pi : |2 * Real.pi * (k : ℝ)| < 2 * Real.pi := by
      rw [← hk_im]
      calc |h * lam₁.im - h * lam₂.im|
          ≤ |h * lam₁.im| + |h * lam₂.im| := abs_sub _ _
        _ = h * |lam₁.im| + h * |lam₂.im| := by
            rw [abs_mul, abs_mul, abs_of_pos hh]
        _ < Real.pi + Real.pi := add_lt_add hb₁ hb₂
        _ = 2 * Real.pi := by ring
    have hk_abs : |(k : ℝ)| < 1 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hlt2pi
      nlinarith [Real.pi_pos]
    have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hk_abs)
    subst hk0
    simp only [Int.cast_zero, mul_zero, sub_eq_zero] at hk_im
    have him_eq : lam₁.im = lam₂.im := mul_left_cancel₀ hh.ne' hk_im
    exact Complex.ext hre_eq him_eq
  have hM_inj : MℂT *ᵥ v ≠ 0 := by
    intro hMv0
    let Kker : Submodule ℂ (n → ℂ) := LinearMap.ker MℂT.mulVecLin
    have hv_mem : v ∈ Kker := hMv0
    have hKker_nt : Nontrivial Kker := ⟨⟨v, hv_mem⟩, 0, by simp [hv]⟩
    have hinv : ∀ x ∈ Kker, AℂT.mulVecLin x ∈ Kker := by
      intro x hx
      change MℂT *ᵥ (AℂT *ᵥ x) = 0
      rw [Matrix.mulVec_mulVec, ← hcomm_M, ← Matrix.mulVec_mulVec]
      have hx0 : MℂT *ᵥ x = 0 := hx
      rw [hx0, Matrix.mulVec_zero]
    let T : Module.End ℂ Kker := AℂT.mulVecLin.restrict hinv
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue T
    obtain ⟨w, hw_eig⟩ := hlam.exists_hasEigenvector
    have hw0 : (w : n → ℂ) ≠ 0 := fun h0 ↦ hw_eig.2 (Subtype.ext h0)
    have hAw : AℂT *ᵥ (w : n → ℂ) = lam • (w : n → ℂ) :=
      congrArg Subtype.val hw_eig.apply_eq_smul
    have hMw : MℂT *ᵥ (w : n → ℂ) = 0 := w.2
    have hΦw : ΦℂT *ᵥ (w : n → ℂ) = (w : n → ℂ) := by
      have hsub : (ΦℂT - 1) *ᵥ (w : n → ℂ) = 0 := by
        rw [← hAMℂ, ← Matrix.mulVec_mulVec, hMw, Matrix.mulVec_zero]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
      exact hsub
    have hexp_w : ΦℂT *ᵥ (w : n → ℂ) = Complex.exp ((h : ℂ) * lam) • (w : n → ℂ) := by
      rw [hΦℂT_eq]
      refine exp_mulVec_of_eigenvector ((h : ℂ) • AℂT) ?_
      rw [Matrix.smul_mulVec, hAw, smul_smul]
    have hexp_eq : Complex.exp ((h : ℂ) * lam) = 1 := by
      have h1 : Complex.exp ((h : ℂ) * lam) • (w : n → ℂ) = (1 : ℂ) • (w : n → ℂ) := by
        rw [one_smul]
        exact hexp_w.symm.trans hΦw
      exact smul_left_injective ℂ hw0 h1
    have hlam0 : lam = 0 := by
      by_contra hne
      have hb := hspec lam w hw0 hAw
      have hexp0 : Complex.exp ((h : ℂ) * lam) = Complex.exp 0 := by
        simpa [Complex.exp_zero] using hexp_eq
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp0
      rw [zero_add] at hk
      have hk_re : h * lam.re = h * (0 : ℂ).re := by
        have hre := congrArg Complex.re hk
        simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre
      have hk_im : h * lam.im = 2 * Real.pi * (k : ℝ) := by
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, Complex.intCast_re, Complex.intCast_im,
          Complex.mul_re, Complex.re_ofNat] at him
        linarith
      have hk_abs : |(k : ℝ)| < 1 := by
        have hlt : |2 * Real.pi * (k : ℝ)| < Real.pi :=
          hk_im ▸ (by rwa [abs_mul, abs_of_pos hh])
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hlt
        nlinarith [Real.pi_pos]
      have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hk_abs)
      subst hk0
      simp only [Int.cast_zero, mul_zero] at hk_im
      have hk_im0 : h * lam.im = h * (0 : ℂ).im := by simpa using hk_im
      exact hne (Complex.ext (mul_left_cancel₀ hh.ne' hk_re) (mul_left_cancel₀ hh.ne' hk_im0))
    rw [hlam0, zero_smul] at hAw
    have hM_val : MℂT *ᵥ (w : n → ℂ) = (h : ℂ) • (w : n → ℂ) := by
      have hM_int : Mᵀ = ∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • Aᵀ) := by
        have hI : M = ∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • A) := by
          change Dynamics.zohInputMat A 1 h = _
          rw [Dynamics.zohInputMat_eq_integral_exp_mul, Matrix.mul_one]
        have hint : IntervalIntegrable (fun τ : ℝ ↦ NormedSpace.exp (τ • A)) volume 0 h :=
          (Dynamics.continuous_zohStateMat A).intervalIntegrable 0 h
        let Ltr : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
          ({ toFun := Matrix.transpose
             map_add' := Matrix.transpose_add
             map_smul' := fun c X ↦ by ext i j; simp } :
            Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ).toContinuousLinearMap
        calc Mᵀ = Ltr (∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • A)) := by rw [hI]; rfl
          _ = ∫ τ in (0 : ℝ)..h, Ltr (NormedSpace.exp (τ • A)) :=
              (Ltr.intervalIntegral_comp_comm hint).symm
          _ = ∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • Aᵀ) := by
              refine intervalIntegral.integral_congr fun τ _ ↦ ?_
              change (NormedSpace.exp (τ • A))ᵀ = NormedSpace.exp (τ • Aᵀ)
              let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
              have hts : NormedSpace.exp (τ • A) =
                  ∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹ • (τ • A) ^ k) := by
                rw [NormedSpace.exp_eq_tsum ℝ]
              have htsT : NormedSpace.exp (τ • Aᵀ) =
                  ∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹ • (τ • Aᵀ) ^ k) := by
                rw [NormedSpace.exp_eq_tsum ℝ]
              have hs : Summable fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹ • (τ • A) ^ k) := by
                simpa [NormedSpace.expSeries_apply_eq] using
                  (NormedSpace.expSeries_summable (𝕂 := ℝ) (τ • A))
              rw [hts, htsT]
              change Ltr (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹ • (τ • A) ^ k)) = _
              rw [Ltr.map_tsum hs]
              refine tsum_congr fun k ↦ ?_
              change ((Nat.factorial k : ℝ)⁻¹ • (τ • A) ^ k)ᵀ =
                (Nat.factorial k : ℝ)⁻¹ • (τ • Aᵀ) ^ k
              rw [Matrix.transpose_smul, Matrix.transpose_pow, Matrix.transpose_smul]
      have hre_im : ∀ i : n, (MℂT *ᵥ (w : n → ℂ)) i = (h : ℂ) * (w : n → ℂ) i := by
        intro i
        have hi : (MℂT *ᵥ (w : n → ℂ)) i =
            ∑ j : n, ((Mᵀ i j : ℝ) : ℂ) * (w : n → ℂ) j := by
          simp [MℂT, Matrix.mulVec, dotProduct]
        let fRe : n → ℝ := fun j ↦ ((w : n → ℂ) j).re
        let fIm : n → ℝ := fun j ↦ ((w : n → ℂ) j).im
        have hAwRe : Aᵀ *ᵥ fRe = 0 := by
          ext k
          have hk := congrArg Complex.re (congrFun hAw k)
          simpa [AℂT, Matrix.mulVec, dotProduct, fRe] using hk
        have hAwIm : Aᵀ *ᵥ fIm = 0 := by
          ext k
          have hk := congrArg Complex.im (congrFun hAw k)
          simpa [AℂT, Matrix.mulVec, dotProduct, fIm] using hk
        have hexpRe : ∀ τ : ℝ, NormedSpace.exp (τ • Aᵀ) *ᵥ fRe = fRe := by
          intro τ
          have h1 : ∀ k : ℕ, ((τ • Aᵀ) ^ k) *ᵥ fRe = if k = 0 then fRe else 0 := by
            intro k
            cases k with
            | zero => simp
            | succ k =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
              rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hAwRe, smul_zero,
                Matrix.mulVec_zero]
          have hsum_re : Summable fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹ • (τ • Aᵀ) ^ k) := by
            simpa [NormedSpace.expSeries_apply_eq] using
              (NormedSpace.expSeries_summable (𝕂 := ℝ) (τ • Aᵀ))
          let EvV : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
            ({ toFun := fun X ↦ X *ᵥ fRe
               map_add' := fun X₁ X₂ ↦ Matrix.add_mulVec X₁ X₂ fRe
               map_smul' := fun a X ↦ Matrix.smul_mulVec a X fRe } :
              Matrix n n ℝ →ₗ[ℝ] (n → ℝ)).toContinuousLinearMap
          calc NormedSpace.exp (τ • Aᵀ) *ᵥ fRe
              = EvV (NormedSpace.exp (τ • Aᵀ)) := rfl
            _ = EvV (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹ • (τ • Aᵀ) ^ k)) := by
                rw [NormedSpace.exp_eq_tsum ℝ]
            _ = ∑' k : ℕ, EvV ((Nat.factorial k : ℝ)⁻¹ • (τ • Aᵀ) ^ k) := EvV.map_tsum hsum_re
            _ = ∑' k : ℕ, (if k = 0 then fRe else 0) := by
                refine tsum_congr fun k ↦ ?_
                change ((Nat.factorial k : ℝ)⁻¹ • (τ • Aᵀ) ^ k) *ᵥ fRe = _
                rw [Matrix.smul_mulVec, h1 k]
                split_ifs with hk0
                · simp [hk0]
                · simp only [smul_zero]
            _ = fRe := tsum_ite_eq (0 : ℕ) (fun _ ↦ fRe)
        have hexpIm : ∀ τ : ℝ, NormedSpace.exp (τ • Aᵀ) *ᵥ fIm = fIm := by
          intro τ
          have h1 : ∀ k : ℕ, ((τ • Aᵀ) ^ k) *ᵥ fIm = if k = 0 then fIm else 0 := by
            intro k
            cases k with
            | zero => simp
            | succ k =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
              rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hAwIm, smul_zero,
                Matrix.mulVec_zero]
          have hsum_im : Summable fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹ • (τ • Aᵀ) ^ k) := by
            simpa [NormedSpace.expSeries_apply_eq] using
              (NormedSpace.expSeries_summable (𝕂 := ℝ) (τ • Aᵀ))
          let EvV : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
            ({ toFun := fun X ↦ X *ᵥ fIm
               map_add' := fun X₁ X₂ ↦ Matrix.add_mulVec X₁ X₂ fIm
               map_smul' := fun a X ↦ Matrix.smul_mulVec a X fIm } :
              Matrix n n ℝ →ₗ[ℝ] (n → ℝ)).toContinuousLinearMap
          calc NormedSpace.exp (τ • Aᵀ) *ᵥ fIm
              = EvV (NormedSpace.exp (τ • Aᵀ)) := rfl
            _ = EvV (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹ • (τ • Aᵀ) ^ k)) := by
                rw [NormedSpace.exp_eq_tsum ℝ]
            _ = ∑' k : ℕ, EvV ((Nat.factorial k : ℝ)⁻¹ • (τ • Aᵀ) ^ k) := EvV.map_tsum hsum_im
            _ = ∑' k : ℕ, (if k = 0 then fIm else 0) := by
                refine tsum_congr fun k ↦ ?_
                change ((Nat.factorial k : ℝ)⁻¹ • (τ • Aᵀ) ^ k) *ᵥ fIm = _
                rw [Matrix.smul_mulVec, h1 k]
                split_ifs with hk0
                · simp [hk0]
                · simp only [smul_zero]
            _ = fIm := tsum_ite_eq (0 : ℕ) (fun _ ↦ fIm)
        have hM_re : (Mᵀ *ᵥ fRe) i = h * fRe i := by
          have hintT : IntervalIntegrable (fun τ : ℝ ↦ NormedSpace.exp (τ • Aᵀ)) volume 0 h :=
            (Dynamics.continuous_zohStateMat Aᵀ).intervalIntegrable 0 h
          let EvR : Matrix n n ℝ →L[ℝ] ℝ :=
            ({ toFun := fun X ↦ (X *ᵥ fRe) i
               map_add' := fun X₁ X₂ ↦ congrFun (Matrix.add_mulVec X₁ X₂ fRe) i
               map_smul' := fun a X ↦ congrFun (Matrix.smul_mulVec a X fRe) i } :
              Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
          calc (Mᵀ *ᵥ fRe) i = EvR (∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • Aᵀ)) := by
                rw [hM_int]; rfl
            _ = ∫ τ in (0 : ℝ)..h, EvR (NormedSpace.exp (τ • Aᵀ)) :=
                (EvR.intervalIntegral_comp_comm hintT).symm
            _ = ∫ _ in (0 : ℝ)..h, fRe i :=
                intervalIntegral.integral_congr fun τ _ ↦ congrFun (hexpRe τ) i
            _ = h * fRe i := by simp [sub_zero, smul_eq_mul]
        have hM_im : (Mᵀ *ᵥ fIm) i = h * fIm i := by
          have hintT : IntervalIntegrable (fun τ : ℝ ↦ NormedSpace.exp (τ • Aᵀ)) volume 0 h :=
            (Dynamics.continuous_zohStateMat Aᵀ).intervalIntegrable 0 h
          let EvI : Matrix n n ℝ →L[ℝ] ℝ :=
            ({ toFun := fun X ↦ (X *ᵥ fIm) i
               map_add' := fun X₁ X₂ ↦ congrFun (Matrix.add_mulVec X₁ X₂ fIm) i
               map_smul' := fun a X ↦ congrFun (Matrix.smul_mulVec a X fIm) i } :
              Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
          calc (Mᵀ *ᵥ fIm) i = EvI (∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • Aᵀ)) := by
                rw [hM_int]; rfl
            _ = ∫ τ in (0 : ℝ)..h, EvI (NormedSpace.exp (τ • Aᵀ)) :=
                (EvI.intervalIntegral_comp_comm hintT).symm
            _ = ∫ _ in (0 : ℝ)..h, fIm i :=
                intervalIntegral.integral_congr fun τ _ ↦ congrFun (hexpIm τ) i
            _ = h * fIm i := by simp [sub_zero, smul_eq_mul]
        apply Complex.ext
        · have hre_eq : ((MℂT *ᵥ (w : n → ℂ)) i).re = (Mᵀ *ᵥ fRe) i := by
            simp [MℂT, fRe, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re]
          have hrhs : ((h : ℂ) * (w : n → ℂ) i).re = h * fRe i := by simp [fRe]
          exact hre_eq.trans (hM_re.trans hrhs.symm)
        · have him_eq : ((MℂT *ᵥ (w : n → ℂ)) i).im = (Mᵀ *ᵥ fIm) i := by
            simp [MℂT, fIm, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im]
          have hrhs : ((h : ℂ) * (w : n → ℂ) i).im = h * fIm i := by simp [fIm]
          exact him_eq.trans (hM_im.trans hrhs.symm)
      ext i
      exact hre_im i
    have hzero_eq : (h : ℂ) • (w : n → ℂ) = 0 := hM_val.symm.trans hMw
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    exact hw0 (smul_eq_zero.mp hzero_eq |>.resolve_left hhC)
  let u : n → ℂ := MℂT *ᵥ v
  have hu_ne : u ≠ 0 := hM_inj
  have hBu : BℂT *ᵥ u = 0 := by
    change BℂT *ᵥ (MℂT *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, hBdℂ]
    exact hBdv
  have hΦu : ΦℂT *ᵥ u = μ • u := by
    change ΦℂT *ᵥ (MℂT *ᵥ v) = μ • (MℂT *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← hcomm_ΦM, ← Matrix.mulVec_mulVec, hΦv, Matrix.mulVec_smul]
  let Eμ : Submodule ℂ (n → ℂ) := LinearMap.ker (ΦℂT.mulVecLin - μ • LinearMap.id)
  have hu_mem : u ∈ Eμ := by
    change ΦℂT *ᵥ u - μ • u = 0
    rw [hΦu, sub_self]
  have hEμ_nt : Nontrivial Eμ := ⟨⟨u, hu_mem⟩, 0, by simp [hu_ne]⟩
  have hEμ_inv : ∀ x ∈ Eμ, AℂT.mulVecLin x ∈ Eμ := by
    intro x hx
    have hx' : ΦℂT *ᵥ x = μ • x := sub_eq_zero.mp hx
    change ΦℂT *ᵥ (AℂT *ᵥ x) - μ • (AℂT *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, ← hcomm_ΦA, ← Matrix.mulVec_mulVec, hx', Matrix.mulVec_smul,
      sub_self]
  let T : Module.End ℂ Eμ := AℂT.mulVecLin.restrict hEμ_inv
  obtain ⟨lam₀, hlam₀⟩ := Module.End.exists_eigenvalue T
  obtain ⟨w₀, hw₀_eig⟩ := hlam₀.exists_hasEigenvector
  have hw₀_ne' : (w₀ : n → ℂ) ≠ 0 := fun h0 ↦ hw₀_eig.2 (Subtype.ext h0)
  have hAw₀ : AℂT *ᵥ (w₀ : n → ℂ) = lam₀ • (w₀ : n → ℂ) :=
    congrArg Subtype.val hw₀_eig.apply_eq_smul
  have hΦw₀ : ΦℂT *ᵥ (w₀ : n → ℂ) = μ • (w₀ : n → ℂ) := sub_eq_zero.mp w₀.2
  have hμ_eq : μ = Complex.exp ((h : ℂ) * lam₀) := by
    have hexp := exp_mulVec_of_eigenvector ((h : ℂ) • AℂT)
      (by rw [Matrix.smul_mulVec, hAw₀, smul_smul])
    rw [← hΦℂT_eq, hΦw₀] at hexp
    exact smul_left_injective ℂ hw₀_ne' hexp
  have hmax : ∀ lam : ℂ, lam ≠ lam₀ → T.maxGenEigenspace lam = ⊥ := by
    intro lam hne
    by_contra hne_bot
    have hnt : Nontrivial (T.maxGenEigenspace lam) := Submodule.nontrivial_iff_ne_bot.mpr hne_bot
    have hinv_gen : ∀ x ∈ T.maxGenEigenspace lam, T x ∈ T.maxGenEigenspace lam := by
      intro x hx
      rw [Module.End.mem_maxGenEigenspace] at hx ⊢
      obtain ⟨k, hk⟩ := hx
      have hcomm_pow : ∀ m : ℕ, ((T - lam • 1) ^ m) (T x) = T (((T - lam • 1) ^ m) x) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          simp only [pow_succ', mul_apply_eq_comp]
          rw [ih]
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub,
            map_smul]
      refine ⟨k, ?_⟩
      rw [hcomm_pow k, hk, map_zero]
    let Tgen : Module.End ℂ (T.maxGenEigenspace lam) := T.restrict hinv_gen
    obtain ⟨lam', hlam'⟩ := Module.End.exists_eigenvalue Tgen
    obtain ⟨wg, hwg_eig⟩ := hlam'.exists_hasEigenvector
    have hTwg : T (wg : Eμ) = lam' • (wg : Eμ) := congrArg Subtype.val hwg_eig.apply_eq_smul
    have hlam'_eq : lam' = lam := by
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace T lam (wg : Eμ)).mp wg.2
      have hpow : ∀ m : ℕ, ((T - lam • 1) ^ m) (wg : Eμ) = ((lam' - lam) ^ m) • (wg : Eμ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply, hTwg,
            LinearMap.smul_apply, one_apply_eq_self, ← sub_smul, smul_smul, pow_succ]
      have hpowk := hpow k
      rw [hk] at hpowk
      have hwg_ne' : (wg : Eμ) ≠ 0 := fun h0 ↦ hwg_eig.2 (Subtype.ext h0)
      have hc0 : (lam' - lam) ^ k = 0 := (smul_eq_zero.mp hpowk.symm).resolve_right hwg_ne'
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hc0)
    rw [hlam'_eq] at hTwg
    have hwg_val_ne : ((wg : Eμ) : n → ℂ) ≠ 0 :=
      fun h0 ↦ hwg_eig.2 (Subtype.ext (Subtype.ext h0))
    have hAwg : AℂT *ᵥ ((wg : Eμ) : n → ℂ) = lam • ((wg : Eμ) : n → ℂ) :=
      congrArg Subtype.val hTwg
    have hΦwg : ΦℂT *ᵥ ((wg : Eμ) : n → ℂ) = μ • ((wg : Eμ) : n → ℂ) :=
      sub_eq_zero.mp (wg : Eμ).2
    have hexp_wg : Complex.exp ((h : ℂ) * lam) = Complex.exp ((h : ℂ) * lam₀) := by
      have hexp := exp_mulVec_of_eigenvector ((h : ℂ) • AℂT)
        (by rw [Matrix.smul_mulVec, hAwg, smul_smul])
      rw [← hΦℂT_eq, hΦwg, hμ_eq] at hexp
      exact (smul_left_injective ℂ hwg_val_ne hexp).symm
    exact hne (hpi_inj ⟨_, hwg_val_ne, hAwg⟩ ⟨_, hw₀_ne', hAw₀⟩ hexp_wg)
  have hu_gen : ⟨u, hu_mem⟩ ∈ T.maxGenEigenspace lam₀ := by
    have htop := Module.End.iSup_maxGenEigenspace_eq_top T
    have hsup : T.maxGenEigenspace lam₀ = ⊤ := by
      rw [← htop]
      refine le_antisymm (le_iSup _ lam₀) (iSup_le fun lam ↦ ?_)
      by_cases hlam : lam = lam₀
      · subst hlam; exact le_rfl
      · rw [hmax lam hlam]; exact bot_le
    rw [hsup]
    trivial
  obtain ⟨d, hd⟩ := (Module.End.mem_maxGenEigenspace T lam₀ ⟨u, hu_mem⟩).mp hu_gen
  let Bmat : Matrix n n ℂ := AℂT - lam₀ • 1
  have hBpow : ∀ m : ℕ, (Bmat ^ m) *ᵥ u = (((T - lam₀ • 1) ^ m) ⟨u, hu_mem⟩ : n → ℂ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, pow_succ', mul_apply_eq_comp]
      have hstep : ∀ y : Eμ, Bmat *ᵥ (y : n → ℂ) = ↑((T - lam₀ • 1) y) := by
        intro y
        change (AℂT - lam₀ • 1) *ᵥ (y : n → ℂ) = (T y : n → ℂ) - lam₀ • (y : n → ℂ)
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        rfl
      exact hstep _
  have hBd_u : (Bmat ^ d) *ᵥ u = 0 := by
    rw [hBpow d, hd]
    rfl
  have hcomm_split :
      Commute (((h : ℂ) * lam₀) • (1 : Matrix n n ℂ)) ((h : ℂ) • Bmat) :=
    Commute.smul_left (Commute.smul_right (Commute.one_left _) _) _
  let : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have hexp_split : ΦℂT = Complex.exp ((h : ℂ) * lam₀) • NormedSpace.exp ((h : ℂ) • Bmat) := by
    have hsplit : (h : ℂ) • AℂT = ((h : ℂ) * lam₀) • (1 : Matrix n n ℂ) + (h : ℂ) • Bmat := by
      simp only [Bmat, smul_sub, smul_smul]
      abel
    rw [hΦℂT_eq, hsplit, NormedSpace.exp_add_of_commute hcomm_split]
    have hexp_scalar :
        NormedSpace.exp (((h : ℂ) * lam₀) • (1 : Matrix n n ℂ)) =
          Complex.exp ((h : ℂ) * lam₀) • (1 : Matrix n n ℂ) := by
      have hpow1 : ∀ k : ℕ,
          ((((h : ℂ) * lam₀) • (1 : Matrix n n ℂ)) ^ k) =
            (((h : ℂ) * lam₀) ^ k) • (1 : Matrix n n ℂ) := by
        intro k
        rw [smul_pow, one_pow]
      have htsum :
          NormedSpace.exp (((h : ℂ) * lam₀) • (1 : Matrix n n ℂ)) =
            ∑' k : ℕ, ((((h : ℂ) * lam₀) ^ k * (Nat.factorial k : ℂ)⁻¹) •
              (1 : Matrix n n ℂ)) := by
        rw [NormedSpace.exp_eq_tsum ℂ]
        refine tsum_congr fun k ↦ ?_
        rw [hpow1 k, smul_smul, mul_comm]
      let S : ℂ →L[ℂ] Matrix n n ℂ :=
        (ContinuousLinearMap.id ℂ ℂ).smulRight (1 : Matrix n n ℂ)
      have hsum_c : Summable fun k : ℕ ↦ ((h : ℂ) * lam₀) ^ k * (Nat.factorial k : ℂ)⁻¹ :=
        summable_pow_mul_inv_factorial ((h : ℂ) * lam₀)
      have hexp_c :
          Complex.exp ((h : ℂ) * lam₀) =
            ∑' k : ℕ, ((h : ℂ) * lam₀) ^ k * (Nat.factorial k : ℂ)⁻¹ := by
        rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
        refine tsum_congr fun k ↦ ?_
        simp [smul_eq_mul, mul_comm]
      have hS_tsum :
          (∑' k : ℕ, ((((h : ℂ) * lam₀) ^ k * (Nat.factorial k : ℂ)⁻¹) •
            (1 : Matrix n n ℂ))) =
            S (∑' k : ℕ, ((h : ℂ) * lam₀) ^ k * (Nat.factorial k : ℂ)⁻¹) :=
        (S.map_tsum hsum_c).symm
      rw [htsum, hS_tsum, ← hexp_c]
      rfl
    rw [hexp_scalar, Matrix.smul_mul, Matrix.one_mul]
  have hexpB_u : NormedSpace.exp ((h : ℂ) • Bmat) *ᵥ u = u := by
    have h1 : (Complex.exp ((h : ℂ) * lam₀)) • (NormedSpace.exp ((h : ℂ) • Bmat) *ᵥ u) =
        Complex.exp ((h : ℂ) * lam₀) • u := by
      rw [← Matrix.smul_mulVec, ← hexp_split, hΦu, hμ_eq]
    have h2 := congrArg ((Complex.exp ((h : ℂ) * lam₀))⁻¹ • ·) h1
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul, one_smul] at h2
  let P : ℕ → Prop := fun m ↦ (Bmat ^ m) *ᵥ u = 0
  have hexP : ∃ m, P m := ⟨d, hBd_u⟩
  let m₀ := Nat.find hexP
  have hm₀ : (Bmat ^ m₀) *ᵥ u = 0 := Nat.find_spec hexP
  have hm₀_ne : m₀ ≠ 0 := by
    intro h0
    have h1 : u = 0 := by simpa [h0] using hm₀
    exact hu_ne h1
  have hm₀_eq_one : m₀ = 1 := by
    by_contra hm1
    have hm2 : 2 ≤ m₀ := by omega
    have hsum_exp : Summable fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹ • ((h : ℂ) • Bmat) ^ k) := by
      simpa [NormedSpace.expSeries_apply_eq] using
        (NormedSpace.expSeries_summable (𝕂 := ℂ) ((h : ℂ) • Bmat))
    let Lmul : Matrix n n ℂ →L[ℂ] (n → ℂ) :=
      ({ toFun := fun X ↦ X *ᵥ ((Bmat ^ (m₀ - 2)) *ᵥ u)
         map_add' := fun X₁ X₂ ↦ Matrix.add_mulVec X₁ X₂ _
         map_smul' := fun a X ↦ Matrix.smul_mulVec a X _ } :
        Matrix n n ℂ →ₗ[ℂ] (n → ℂ)).toContinuousLinearMap
    have hcomm_B : ∀ k : ℕ,
        (((h : ℂ) • Bmat) ^ k) *ᵥ ((Bmat ^ (m₀ - 2)) *ᵥ u) =
          (((h : ℂ) ^ k)) • ((Bmat ^ (m₀ - 2 + k)) *ᵥ u) := by
      intro k
      rw [smul_pow, Matrix.smul_mulVec, Matrix.mulVec_mulVec, ← pow_add,
        Nat.add_comm k (m₀ - 2)]
    have hterm_zero : ∀ k ≥ 2,
        Lmul ((Nat.factorial k : ℂ)⁻¹ • ((h : ℂ) • Bmat) ^ k) = 0 := by
      intro k hk
      change ((Nat.factorial k : ℂ)⁻¹ • ((h : ℂ) • Bmat) ^ k) *ᵥ ((Bmat ^ (m₀ - 2)) *ᵥ u) = 0
      rw [Matrix.smul_mulVec, hcomm_B k, smul_smul]
      have hge : m₀ ≤ m₀ - 2 + k := by omega
      have hpow0 : (Bmat ^ (m₀ - 2 + k)) *ᵥ u = 0 := by
        rw [← Nat.sub_add_cancel hge, pow_add, ← Matrix.mulVec_mulVec, hm₀, Matrix.mulVec_zero]
      rw [hpow0, smul_zero]
    have hLHS :
        Lmul (NormedSpace.exp ((h : ℂ) • Bmat)) =
          (Bmat ^ (m₀ - 2)) *ᵥ (NormedSpace.exp ((h : ℂ) • Bmat) *ᵥ u) := by
      have hcommB : Commute (NormedSpace.exp ((h : ℂ) • Bmat)) (Bmat ^ (m₀ - 2)) := by
        have h1 : Commute ((h : ℂ) • Bmat) Bmat := by
          rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul]
        exact (h1.exp_left).pow_right (m₀ - 2)
      calc Lmul (NormedSpace.exp ((h : ℂ) • Bmat))
          = NormedSpace.exp ((h : ℂ) • Bmat) *ᵥ ((Bmat ^ (m₀ - 2)) *ᵥ u) := rfl
        _ = (NormedSpace.exp ((h : ℂ) • Bmat) * Bmat ^ (m₀ - 2)) *ᵥ u :=
            Matrix.mulVec_mulVec _ _ _
        _ = (Bmat ^ (m₀ - 2) * NormedSpace.exp ((h : ℂ) • Bmat)) *ᵥ u := by rw [hcommB.eq]
        _ = (Bmat ^ (m₀ - 2)) *ᵥ (NormedSpace.exp ((h : ℂ) • Bmat) *ᵥ u) :=
            (Matrix.mulVec_mulVec _ _ _).symm
    rw [hexpB_u] at hLHS
    have hRHS :
        Lmul (NormedSpace.exp ((h : ℂ) • Bmat)) =
          (Bmat ^ (m₀ - 2)) *ᵥ u + (h : ℂ) • ((Bmat ^ (m₀ - 1)) *ᵥ u) := by
      have hexp_eq :
          NormedSpace.exp ((h : ℂ) • Bmat) =
            ∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹ • ((h : ℂ) • Bmat) ^ k) := by
        rw [NormedSpace.exp_eq_tsum ℂ]
      rw [hexp_eq, Lmul.map_tsum hsum_exp]
      have hsum_fin :
          (∑' k : ℕ, Lmul ((Nat.factorial k : ℂ)⁻¹ • ((h : ℂ) • Bmat) ^ k)) =
            ∑ k ∈ Finset.range 2, Lmul ((Nat.factorial k : ℂ)⁻¹ • ((h : ℂ) • Bmat) ^ k) :=
        tsum_eq_sum fun k hk ↦
          hterm_zero k (by simp only [Finset.mem_range, not_lt] at hk; exact hk)
      rw [hsum_fin, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : Lmul ((Nat.factorial 0 : ℂ)⁻¹ • ((h : ℂ) • Bmat) ^ 0) =
          (Bmat ^ (m₀ - 2)) *ᵥ u := by
        change ((Nat.factorial 0 : ℂ)⁻¹ • ((h : ℂ) • Bmat) ^ 0) *ᵥ
          ((Bmat ^ (m₀ - 2)) *ᵥ u) = _
        simp
      have h1 : Lmul ((Nat.factorial 1 : ℂ)⁻¹ • ((h : ℂ) • Bmat) ^ 1) =
          (h : ℂ) • ((Bmat ^ (m₀ - 1)) *ᵥ u) := by
        change ((Nat.factorial 1 : ℂ)⁻¹ • ((h : ℂ) • Bmat) ^ 1) *ᵥ
          ((Bmat ^ (m₀ - 2)) *ᵥ u) = _
        rw [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one, Matrix.smul_mulVec,
          Matrix.mulVec_mulVec, ← pow_succ', show m₀ - 2 + 1 = m₀ - 1 by omega]
      rw [h0, h1]
    have hcancel : (h : ℂ) • ((Bmat ^ (m₀ - 1)) *ᵥ u) = 0 := by
      have heq := congrArg (· - (Bmat ^ (m₀ - 2)) *ᵥ u) (hLHS.symm.trans hRHS)
      simpa using heq.symm
    have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    have hm_sub : (Bmat ^ (m₀ - 1)) *ᵥ u = 0 := (smul_eq_zero.mp hcancel).resolve_left hhC
    exact Nat.find_min hexP (show m₀ - 1 < m₀ by omega) hm_sub
  have hBu_eig : Bmat *ᵥ u = 0 := by simpa [hm₀_eq_one] using hm₀
  have hAu : AℂT *ᵥ u = lam₀ • u := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hBu_eig
    exact hBu_eig
  exact hctrl lam₀ u hu_ne hAu hBu

/-! ### 2. Imaginary-part spectral bound for the 10-state 3D quadcopter -/

private lemma quadALon_leftEig_im_lt_one (lam : ℂ) (v : Fin 4 → ℂ) (hv : v ≠ 0)
    (hAv : ((quadALon 1 10 1 1)ᵀ.map Complex.ofRealHom) *ᵥ v = lam • v) :
    |lam.im| < 1 := by
  have h0 : (0 : ℂ) = lam * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hAv 0
  have h1 : v 0 - v 1 = lam * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using
      congrFun hAv 1
  have h2 : -10 * v 1 - v 3 = lam * v 2 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using
      congrFun hAv 2
  have h3 : v 2 - v 3 = lam * v 3 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using
      congrFun hAv 3
  by_cases hlam0 : lam = 0
  · subst hlam0; norm_num
  · have hv0 : v 0 = 0 := (mul_eq_zero.mp h0.symm).resolve_left hlam0
    have hv1_eq : (lam + 1) * v 1 = 0 := by linear_combination -h1 + hv0
    by_cases hlam1 : lam + 1 = 0
    · have hlam_neg1 : lam = -1 := eq_neg_of_add_eq_zero_left hlam1
      subst hlam_neg1; norm_num
    · have hv1 : v 1 = 0 := (mul_eq_zero.mp hv1_eq).resolve_left hlam1
      have hv3_ne : v 3 ≠ 0 := by
        intro hv3
        have hv2 : v 2 = 0 := by linear_combination h3 + (lam + 1) * hv3
        apply hv
        ext i; fin_cases i <;> assumption
      have hquad : (lam ^ 2 + lam + 1) * v 3 = 0 := by
        have hv2 : v 2 = (lam + 1) * v 3 := by linear_combination h3
        linear_combination -h2 - 10 * hv1 - lam * hv2
      have hpoly : lam ^ 2 + lam + 1 = 0 := (mul_eq_zero.mp hquad).resolve_right hv3_ne
      by_cases him0 : lam.im = 0
      · simp [him0]
      · have hre_eq : lam.re = -(1 / 2 : ℝ) := by
          have him := congrArg Complex.im hpoly
          simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im,
            add_zero] at him
          have hfac : (2 * lam.re + 1) * lam.im = 0 := by linear_combination him
          have hlin := (mul_eq_zero.mp hfac).resolve_right him0
          linarith
        have hre := congrArg Complex.re hpoly
        simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re] at hre
        have him_sq : lam.im ^ 2 = 3 / 4 := by
          rw [hre_eq] at hre
          linarith
        rcases abs_choice lam.im with h_eq | h_eq <;> rw [h_eq] <;> nlinarith

private lemma quadALat_leftEig_im_lt_one (lam : ℂ) (v : Fin 4 → ℂ) (hv : v ≠ 0)
    (hAv : ((quadALat 1 10 1 1)ᵀ.map Complex.ofRealHom) *ᵥ v = lam • v) :
    |lam.im| < 1 := by
  have h0 : (0 : ℂ) = lam * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hAv 0
  have h1 : v 0 - v 1 = lam * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using
      congrFun hAv 1
  have h2 : 10 * v 1 - v 3 = lam * v 2 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using
      congrFun hAv 2
  have h3 : v 2 - v 3 = lam * v 3 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using
      congrFun hAv 3
  by_cases hlam0 : lam = 0
  · subst hlam0; norm_num
  · have hv0 : v 0 = 0 := (mul_eq_zero.mp h0.symm).resolve_left hlam0
    have hv1_eq : (lam + 1) * v 1 = 0 := by linear_combination -h1 + hv0
    by_cases hlam1 : lam + 1 = 0
    · have hlam_neg1 : lam = -1 := eq_neg_of_add_eq_zero_left hlam1
      subst hlam_neg1; norm_num
    · have hv1 : v 1 = 0 := (mul_eq_zero.mp hv1_eq).resolve_left hlam1
      have hv3_ne : v 3 ≠ 0 := by
        intro hv3
        have hv2 : v 2 = 0 := by linear_combination h3 + (lam + 1) * hv3
        apply hv
        ext i; fin_cases i <;> assumption
      have hquad : (lam ^ 2 + lam + 1) * v 3 = 0 := by
        have hv2 : v 2 = (lam + 1) * v 3 := by linear_combination h3
        linear_combination -h2 + 10 * hv1 - lam * hv2
      have hpoly : lam ^ 2 + lam + 1 = 0 := (mul_eq_zero.mp hquad).resolve_right hv3_ne
      by_cases him0 : lam.im = 0
      · simp [him0]
      · have hre_eq : lam.re = -(1 / 2 : ℝ) := by
          have him := congrArg Complex.im hpoly
          simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im,
            add_zero] at him
          have hfac : (2 * lam.re + 1) * lam.im = 0 := by linear_combination him
          have hlin := (mul_eq_zero.mp hfac).resolve_right him0
          linarith
        have hre := congrArg Complex.re hpoly
        simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re] at hre
        have him_sq : lam.im ^ 2 = 3 / 4 := by
          rw [hre_eq] at hre
          linarith
        rcases abs_choice lam.im with h_eq | h_eq <;> rw [h_eq] <;> nlinarith

private lemma quadAAlt_leftEig_im_lt_one (lam : ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hAv : ((quadAAlt 1)ᵀ.map Complex.ofRealHom) *ᵥ v = lam • v) :
    |lam.im| < 1 := by
  have h0 : (0 : ℂ) = lam * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAv 0
  have h1 : v 0 - v 1 = lam * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using
      congrFun hAv 1
  by_cases hlam0 : lam = 0
  · subst hlam0; norm_num
  · have hv0 : v 0 = 0 := (mul_eq_zero.mp h0.symm).resolve_left hlam0
    have hv1_ne : v 1 ≠ 0 := by
      intro hv1
      apply hv
      ext i; fin_cases i <;> assumption
    have hlam1 : (lam + 1) * v 1 = 0 := by linear_combination -h1 + hv0
    have hlam_neg1 : lam = -1 :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hlam1).resolve_right hv1_ne)
    subst hlam_neg1; norm_num

/-- Every left eigenvalue `λ` of `quadA3D 1 1 1 10 1 1 1 1` satisfies `|Im λ| < 1`. -/
theorem quadA3D_unit_leftEig_im_lt_one (lam : ℂ) (w : ((Fin 4 ⊕ Fin 4) ⊕ Fin 2) → ℂ)
    (hw : w ≠ 0) (hAv : ((quadA3D 1 1 1 10 1 1 1 1)ᵀ.map Complex.ofRealHom) *ᵥ w = lam • w) :
    |lam.im| < 1 := by
  have hmap :
      ((quadA3D 1 1 1 10 1 1 1 1)ᵀ.map Complex.ofRealHom) =
        Matrix.fromBlocks
          (Matrix.fromBlocks ((quadALon 1 10 1 1)ᵀ.map Complex.ofRealHom) 0 0
            ((quadALat 1 10 1 1)ᵀ.map Complex.ofRealHom))
          0 0 ((quadAAlt 1)ᵀ.map Complex.ofRealHom) := by
    rw [quadA3D_def]
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_map]
  rw [hmap] at hAv
  let wLon : Fin 4 → ℂ := fun i ↦ w (Sum.inl (Sum.inl i))
  let wLat : Fin 4 → ℂ := fun i ↦ w (Sum.inl (Sum.inr i))
  let wAlt : Fin 2 → ℂ := fun i ↦ w (Sum.inr i)
  by_cases hLon : wLon ≠ 0
  · refine quadALon_leftEig_im_lt_one lam wLon hLon ?_
    ext i
    have hi := congrFun hAv (Sum.inl (Sum.inl i))
    simpa [wLon, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hi
  · by_cases hLat : wLat ≠ 0
    · refine quadALat_leftEig_im_lt_one lam wLat hLat ?_
      ext i
      have hi := congrFun hAv (Sum.inl (Sum.inr i))
      simpa [wLat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hi
    · have hAlt : wAlt ≠ 0 := by
        intro hAlt0
        apply hw
        ext x
        rcases x with (i | i) | i
        · exact congrFun (not_not.mp hLon) i
        · exact congrFun (not_not.mp hLat) i
        · exact congrFun hAlt0 i
      refine quadAAlt_leftEig_im_lt_one lam wAlt hAlt ?_
      ext i
      have hi := congrFun hAv (Sum.inr i)
      simpa [wAlt, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hi

end Papers.arxiv_2203_14269
