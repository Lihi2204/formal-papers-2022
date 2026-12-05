module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marie Badreau and Frédéric Proïa,
"Consistency and asymptotic normality in a class of nearly unstable processes",
arXiv:2211.03385 (v2), https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03385.Memory
public import Papers.arxiv_2211_03385.RenormGram

import Papers.arxiv_2211_03385.Convergence
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Consistency in Probability of the Multivariate OLS Estimator

This module defines the multivariate ordinary least squares (OLS) estimator
`\widehat{θ}_n = S_{n, n-1}⁻¹ ∑_{k=1}^n Φ_{n, k-1} X_{n, k}` (`\label{Intro_OLSMulti}`),
proves its algebraic estimation error decomposition (`\label{EstErr}`, eq. `(3.25)`), and
establishes consistency in probability `‖\widehat{θ}_n - θ_n‖ → 0` (`\label{Thm_Consist}`,
Theorem 2.3) and `\widehat{θ}_n → θ` (`\label{ConsistOLS}`, Remark 2.2, eq. `(2.7)`) from
Sections 1, 2.2, and 3.3 of Marie Badreau and Frédéric Proïa, *Consistency and asymptotic normality
in a class of nearly unstable processes* (`arXiv:2211.03385v2`).

## Main declarations

* `arOlsCrossVec`, `arOlsEst`: multivariate OLS cross-product vector and estimator
  (`\label{Intro_OLSMulti}`).
* `arOlsCrossVec_eq_mulVec_add`, `arOlsEst_sub_eq_of_isUnit`: algebraic estimation error
  decomposition (`\label{EstErr}`, eq. `(3.25)`).
* `tendsto_measureReal_not_isUnit_arRenormGramComplex`: asymptotic nonsingularity of the
  renormalized empirical Gram matrix `Σ_n`.
* `tendsto_measureReal_norm_arOlsEst_sub`: consistency in probability `‖\widehat{θ}_n - θ_n‖ → 0`
  (`\label{Thm_Consist}`, Theorem 2.3).
* `tendsto_measureReal_norm_arOlsEst_sub_limit`: consistency in probability `\widehat{θ}_n → θ`
  (`\label{ConsistOLS}`, Remark 2.2, eq. `(2.7)`).

## Source correspondence

* Section 1 (`\label{Intro_OLSMulti}`): `arOlsCrossVec`, `arOlsEst`.
* Section 2.2 (`\label{Thm_Consist}`, Theorem 2.3; `\label{ConsistOLS}`, Remark 2.2 eq. `(2.7)`):
  `tendsto_measureReal_norm_arOlsEst_sub`, `tendsto_measureReal_norm_arOlsEst_sub_limit`.
* Section 3.3 (`\label{EstErr}`, eq. `(3.25)`): `arOlsCrossVec_eq_mulVec_add`,
  `arOlsEst_sub_eq_of_isUnit`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Kronecker Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2211_03385

section OLSConsistency

/-- Cross-product vector `∑_{k=1}^n Φ_{n, k-1}(ω) X_{n, k}(ω)` in `\label{Intro_OLSMulti}`. -/
def arOlsCrossVec {p : ℕ} [NeZero p] {Ω : Type*} (θSeq : ℕ → Fin p → ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin p → ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    arScalarObs θSeq Φ₀ ε n (k : ℤ) ω •
      varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n (k - 1) ω

/-- Definitional expansion of `arOlsCrossVec`. -/
theorem arOlsCrossVec_def {p : ℕ} [NeZero p] {Ω : Type*} (θSeq : ℕ → Fin p → ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    arOlsCrossVec θSeq Φ₀ ε n ω =
      ∑ k ∈ Finset.Icc 1 n,
        arScalarObs θSeq Φ₀ ε n (k : ℤ) ω •
          varStateArray (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n (k - 1) ω := by rfl

/-- Multivariate ordinary least squares (OLS) estimator
`\widehat{θ}_n = S_{n, n-1}⁻¹ ∑_{k=1}^n Φ_{n, k-1} X_{n, k}` (`\label{Intro_OLSMulti}`). -/
noncomputable def arOlsEst {p : ℕ} [NeZero p] {Ω : Type*} (θSeq : ℕ → Fin p → ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin p → ℝ :=
  (varEmpCovPre (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω)⁻¹.mulVec
    (arOlsCrossVec θSeq Φ₀ ε n ω)

/-- Definitional expansion of `arOlsEst`. -/
theorem arOlsEst_def {p : ℕ} [NeZero p] {Ω : Type*} (θSeq : ℕ → Fin p → ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    arOlsEst θSeq Φ₀ ε n ω =
      (varEmpCovPre (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω)⁻¹.mulVec
        (arOlsCrossVec θSeq Φ₀ ε n ω) := by rfl

theorem arOlsCrossVec_eq_mulVec_add {p : ℕ} [NeZero p] {Ω : Type*} (θSeq : ℕ → Fin p → ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    arOlsCrossVec θSeq Φ₀ ε n ω =
      (varEmpCovPre (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).mulVec (θSeq n) +
        (varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).mulVec (Pi.single 0 1) := by
  let A : ℕ → Matrix (Fin p) (Fin p) ℝ := fun m ↦ arCompanion (θSeq m)
  rw [arOlsCrossVec, varEmpCovPre_def, varMartTerm_eq_sum_range]
  have hreidx :
      (∑ k ∈ Finset.Icc 1 n,
        arScalarObs θSeq Φ₀ ε n (k : ℤ) ω • varStateArray A Φ₀ ε n (k - 1) ω) =
      ∑ k ∈ Finset.range n,
        arScalarObs θSeq Φ₀ ε n ((k + 1 : ℕ) : ℤ) ω • varStateArray A Φ₀ ε n k ω := by
    refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro k _; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel hk.1]
  rw [hreidx]
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.mulVec,
    dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply, arNoiseVec_apply p, Pi.single_apply,
    Finset.sum_mul]
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hobs : arScalarObs θSeq Φ₀ ε n ((k + 1 : ℕ) : ℤ) ω =
      (∑ j : Fin p, θSeq n j * varStateArray A Φ₀ ε n k ω j) + ε (k + 1) ω := by
    rw [arScalarObs_natCast, arStateArray_succ]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, arNoiseVec_apply p, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [A]
    rw [arCompanion_apply_zero (θSeq n) j, arStateArray_def]
  have heps_term :
      (∑ j : Fin p, varStateArray A Φ₀ ε n k ω i * (if j = 0 then ε (k + 1) ω else 0) *
        if j = 0 then (1 : ℝ) else 0) =
      ε (k + 1) ω * varStateArray A Φ₀ ε n k ω i := by
    rw [Finset.sum_eq_single (0 : Fin p)]
    · simp; ring
    · intro j _ hj; simp [hj]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  rw [hobs, Finset.sum_add_distrib, heps_term, add_mul]
  congr 1
  rw [Finset.sum_mul]
  dsimp only [A]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Algebraic estimation error decomposition (`\label{EstErr}`, eq. `(3.25)`): whenever
`V_n^{1/2}` and `P_n` are invertible (`n > n₀`, `1 - ρ_n > 0`) and `arRenormGramComplex` is
invertible,
`(\widehat{θ}_n - θ_n)_ℂ = (P_nᵀ)⁻¹ V_n^{1/2} Σ_n⁻¹ (V_n^{1/2} P_n⁻¹ (Z_n / n) e_p)`. -/
theorem arOlsEst_sub_eq_of_isUnit {p : ℕ} [NeZero p] {Ω : Type*}
    (θSeq : ℕ → Fin p → ℝ) (lam : Fin p → ℂ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) {n : ℕ} {ω : Ω}
    (hr : 0 < 1 - realSpectralRadius (arCompanion (θSeq n)))
    (hP : IsUnit (arEigenMatrix (arEigenBranch θSeq lam n)))
    (hSig : IsUnit (arRenormGramComplex θSeq lam Φ₀ ε n n ω))
    (hn : 1 ≤ n) :
    (fun i : Fin p ↦ ((arOlsEst θSeq Φ₀ ε n ω i - θSeq n i : ℝ) : ℂ)) =
      (((arEigenMatrix (arEigenBranch θSeq lam n))ᵀ)⁻¹ *
        (arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map Complex.ofReal *
        (arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹).mulVec
        (((arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map Complex.ofReal *
          (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹).mulVec
          ((((n : ℝ)⁻¹ •
            varMartTerm (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω).map Complex.ofReal).mulVec
            (Pi.single 0 1))) := by
  let A : ℕ → Matrix (Fin p) (Fin p) ℝ := fun m ↦ arCompanion (θSeq m)
  let r := 1 - realSpectralRadius (A n)
  let Vhalf : Matrix (Fin p) (Fin p) ℂ := (arRateDiagSqrt r).map Complex.ofReal
  let Vinv : Matrix (Fin p) (Fin p) ℂ := (arRateDiagSqrtInv r).map Complex.ofReal
  let Pn : Matrix (Fin p) (Fin p) ℂ := arEigenMatrix (arEigenBranch θSeq lam n)
  let R : Matrix (Fin p) (Fin p) ℂ := Vhalf * Pn⁻¹
  let Sn : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • varEmpCovPre A Φ₀ ε n ω
  let SigN : Matrix (Fin p) (Fin p) ℂ := arRenormGramComplex θSeq lam Φ₀ ε n n ω
  have hVh_inv : Vhalf * Vinv = 1 := by
    have h1 : arRateDiagSqrt (p := p) r * arRateDiagSqrtInv r = 1 := arRateDiagSqrt_mul_inv hr
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun h1 i) j)
    by_cases hij_eq : i = j <;>
      simpa [Vhalf, Vinv, Matrix.mul_apply, Matrix.one_apply, hij_eq, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_zero] using hij
  have hVinv_h : Vinv * Vhalf = 1 := by
    have h1 : arRateDiagSqrtInv (p := p) r * arRateDiagSqrt r = 1 := arRateDiagSqrtInv_mul_self hr
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun h1 i) j)
    by_cases hij_eq : i = j <;>
      simpa [Vhalf, Vinv, Matrix.mul_apply, Matrix.one_apply, hij_eq, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_zero] using hij
  have hP_det : IsUnit Pn.det := (Matrix.isUnit_iff_isUnit_det Pn).mp hP
  have hPt_det : IsUnit Pnᵀ.det := by rw [Matrix.det_transpose]; exact hP_det
  have hR_inv : Pn * Vinv * R = 1 := by
    dsimp only [R]
    calc
      Pn * Vinv * (Vhalf * Pn⁻¹) = Pn * ((Vinv * Vhalf) * Pn⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVinv_h, Matrix.one_mul, Matrix.mul_nonsing_inv Pn hP_det]
  have hRt_inv : Rᵀ * (Vinvᵀ * Pnᵀ) = 1 := by
    have htr : (Pn * Vinv * R)ᵀ = 1 := by rw [hR_inv, Matrix.transpose_one]
    simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using htr
  have hSn_fac : Sn.map Complex.ofReal = (Pn * Vinv) * SigN * (Vinvᵀ * Pnᵀ) := by
    have hSig_eq : SigN = R * Sn.map Complex.ofReal * Rᵀ := by
      dsimp only [SigN, Sn, R, r, A]
      rw [arRenormGramComplex_def, varEmpCovHorizon_self]
    rw [hSig_eq]
    symm
    calc
      (Pn * Vinv) * (R * Sn.map Complex.ofReal * Rᵀ) * (Vinvᵀ * Pnᵀ)
        = (Pn * Vinv * R) * Sn.map Complex.ofReal * (Rᵀ * (Vinvᵀ * Pnᵀ)) := by
            simp only [Matrix.mul_assoc]
      _ = Sn.map Complex.ofReal := by rw [hR_inv, hRt_inv, Matrix.one_mul, Matrix.mul_one]
  have hSig_det : IsUnit SigN.det := (Matrix.isUnit_iff_isUnit_det SigN).mp hSig
  have hSn_c_unit : IsUnit (Sn.map Complex.ofReal) := by
    rw [hSn_fac]
    have h1 : IsUnit (Pn * Vinv) :=
      hP.mul (show IsUnit Vinv from ⟨⟨Vinv, Vhalf, hVinv_h, hVh_inv⟩, rfl⟩)
    have h2 : IsUnit (Vinvᵀ * Pnᵀ) := by
      have hV_t : Vinvᵀ * Vhalfᵀ = 1 := by
        rw [← Matrix.transpose_mul, hVh_inv, Matrix.transpose_one]
      have hV_t' : Vhalfᵀ * Vinvᵀ = 1 := by
        rw [← Matrix.transpose_mul, hVinv_h, Matrix.transpose_one]
      exact (show IsUnit Vinvᵀ from ⟨⟨Vinvᵀ, Vhalfᵀ, hV_t, hV_t'⟩, rfl⟩).mul
        ((Matrix.isUnit_iff_isUnit_det _).mpr hPt_det)
    exact (h1.mul hSig).mul h2
  have hSn_c_det : IsUnit (Sn.map Complex.ofReal).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hSn_c_unit
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hSn_real_unit : IsUnit (varEmpCovPre A Φ₀ ε n ω) := by
    have hSn_r : IsUnit Sn := by
      rw [Matrix.isUnit_iff_isUnit_det] at hSn_c_unit ⊢
      rw [isUnit_iff_ne_zero] at hSn_c_unit ⊢
      intro hdet0
      apply hSn_c_unit
      have hcoe : (Complex.ofReal : ℝ → ℂ) = Complex.ofRealHom := rfl
      rw [hcoe, ← RingHom.mapMatrix_apply Complex.ofRealHom, ← RingHom.map_det, hdet0, map_zero]
    have h_eq : varEmpCovPre A Φ₀ ε n ω = (n : ℝ) • Sn := by
      dsimp only [Sn]; rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    rw [h_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Fintype.card_fin]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero p hn_pos.ne')).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp hSn_r)
  have hSn_real_det : IsUnit (varEmpCovPre A Φ₀ ε n ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hSn_real_unit
  have hSn_inv_c :
      (Sn.map Complex.ofReal)⁻¹ = (Pnᵀ)⁻¹ * Vhalf * SigN⁻¹ * R := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hSn_fac]
    calc
      ((Pn * Vinv) * SigN * (Vinvᵀ * Pnᵀ)) * ((Pnᵀ)⁻¹ * Vhalf * SigN⁻¹ * R)
        = (Pn * Vinv) * (SigN * ((Vinvᵀ * (Pnᵀ * (Pnᵀ)⁻¹) * Vhalf) * SigN⁻¹)) * R := by
            simp only [Matrix.mul_assoc]
      _ = (Pn * Vinv) * (SigN * ((Vinvᵀ * Vhalf) * SigN⁻¹)) * R := by
            rw [Matrix.mul_nonsing_inv Pnᵀ hPt_det, Matrix.mul_one]
      _ = (Pn * Vinv) * (SigN * SigN⁻¹) * R := by
            have hVt : Vinvᵀ * Vhalf = 1 := by
              have hV_eq : Vinvᵀ = Vinv := by
                ext i j
                simp only [Matrix.transpose_apply, Vinv, Matrix.map_apply,
                  arRateDiagSqrtInv_def (p := p) r, Matrix.diagonal_apply]
                by_cases hij : i = j <;> simp [hij, eq_comm]
              rw [hV_eq]; exact hVinv_h
            rw [hVt, Matrix.one_mul]
      _ = 1 := by rw [Matrix.mul_nonsing_inv SigN hSig_det, Matrix.mul_one, hR_inv]
  have hols_sub :
      arOlsEst θSeq Φ₀ ε n ω - θSeq n =
        Sn⁻¹.mulVec (((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω).mulVec (Pi.single 0 1)) := by
    rw [arOlsEst, arOlsCrossVec_eq_mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hSn_real_det, Matrix.one_mulVec, add_sub_cancel_left]
    have hSn_inv_eq : (varEmpCovPre A Φ₀ ε n ω)⁻¹ = (n : ℝ)⁻¹ • Sn⁻¹ := by
      have h_eq : varEmpCovPre A Φ₀ ε n ω = (n : ℝ) • Sn := by
        dsimp only [Sn]; rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      rw [h_eq]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      have hSn_det : IsUnit Sn.det := by
        rw [isUnit_iff_ne_zero]; intro h0
        apply (isUnit_iff_ne_zero.mp hSn_real_det)
        rw [h_eq, Matrix.det_smul, Fintype.card_fin, h0, mul_zero]
      exact Matrix.mul_nonsing_inv Sn hSn_det
    dsimp only [A] at hSn_inv_eq ⊢
    rw [hSn_inv_eq, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul]
  have hSn_inv_map : (Sn⁻¹).map Complex.ofReal = (Sn.map Complex.ofReal)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    have hSn_det : IsUnit Sn.det := by
      rw [isUnit_iff_ne_zero]; intro h0
      apply (isUnit_iff_ne_zero.mp hSn_c_det)
      have hcoe : (Complex.ofReal : ℝ → ℂ) = Complex.ofRealHom := rfl
      rw [hcoe, ← RingHom.mapMatrix_apply Complex.ofRealHom, ← RingHom.map_det, h0, map_zero]
    have hmul : Sn⁻¹ * Sn = 1 := Matrix.nonsing_inv_mul Sn hSn_det
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hmul i) j)
    by_cases hij_eq : i = j <;>
      simpa [Matrix.mul_apply, Matrix.one_apply, hij_eq, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_zero] using hij
  ext i
  have hi : ((arOlsEst θSeq Φ₀ ε n ω i - θSeq n i : ℝ) : ℂ) =
      ((Sn⁻¹.mulVec (((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω).mulVec (Pi.single 0 1)) i : ℝ) : ℂ) :=
    congrArg Complex.ofReal (congrFun hols_sub i)
  rw [hi]
  have hlhs_c :
      ((Sn⁻¹.mulVec (((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω).mulVec (Pi.single 0 1)) i : ℝ) : ℂ) =
      (((Sn⁻¹).map Complex.ofReal).mulVec
        ((((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω).map Complex.ofReal).mulVec
          (Pi.single 0 1))) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Pi.single_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  rw [hlhs_c, hSn_inv_map, hSn_inv_c]
  dsimp only [Pn, Vhalf, SigN, R, r, A]
  simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]

private lemma isOpen_isUnit_matrix {p : ℕ} :
    IsOpen {M : Matrix (Fin p) (Fin p) ℂ | IsUnit M} := by
  have heq : {M : Matrix (Fin p) (Fin p) ℂ | IsUnit M} =
      {M : Matrix (Fin p) (Fin p) ℂ | M.det ≠ 0} := by
    ext M
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [heq]
  exact isOpen_ne.preimage (Continuous.matrix_det continuous_id)

/-- **Asymptotic nonsingularity of `arRenormGramComplex`**: since `arPrecisionComplex lam σSq`
is invertible (`0 < σSq`) and `arRenormGramComplex → arPrecisionComplex` in probability,
`P.real {ω | ¬ IsUnit (arRenormGramComplex θSeq lam Φ₀ ε n n ω)} → 0`. -/
theorem tendsto_measureReal_not_isUnit_arRenormGramComplex {p : ℕ} [NeZero p]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v)
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) :
    Tendsto (fun n : ℕ ↦
      P.real {ω | ¬ IsUnit (arRenormGramComplex θSeq lam Φ₀ ε n n ω)})
      atTop (𝓝 0) := by
  have hH_unit := isUnit_arPrecisionComplex hH1 hH21 hNoise.σSq_pos.ne'
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_isUnit_matrix _ hH_unit
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measureReal_arRenormGramComplex hH1 hH21 hH3 hNoise hδ)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  exact hω (hball (mem_ball_iff_norm.mpr hlt))

private lemma frobenius_norm_arRateDiagSqrt_ofReal_le {p : ℕ} [NeZero p] {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖(arRateDiagSqrt (p := p) r).map Complex.ofReal‖ ≤ Real.sqrt p := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_sqrt ?_
  have hsum :
      (∑ i : Fin p, ∑ j : Fin p,
        ‖((arRateDiagSqrt (p := p) r).map Complex.ofReal) i j‖ ^ (2 : ℝ)) =
      ∑ i : Fin p, ‖((arRateDiagSqrt (p := p) r).map Complex.ofReal) i i‖ ^ (2 : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      simp [arRateDiagSqrt_def (p := p) r, hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hsum]
  calc
    (∑ i : Fin p, ‖((arRateDiagSqrt (p := p) r).map Complex.ofReal) i i‖ ^ (2 : ℝ))
      ≤ ∑ _i : Fin p, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp only [Matrix.map_apply, arRateDiagSqrt_def (p := p) r, Matrix.diagonal_apply_eq,
            Complex.norm_real, Real.norm_eq_abs, Real.rpow_two, sq_abs]
          by_cases hi : i = 0
          · subst hi; simp [Real.sq_sqrt hr0, hr1]
          · simp [hi]
    _ = (p : ℝ) := by simp

private lemma norm_toLp_mulVec_complex_le {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) (u : Fin p → ℂ) :
    ‖WithLp.toLp 2 (M.mulVec u)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Matrix.frobenius_norm_def,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i : Fin p, ‖M.mulVec u i‖ ^ 2
      ≤ ∑ i : Fin p, (∑ j : Fin p, ‖M i j‖ ^ 2) * (∑ j : Fin p, ‖u j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc
            ‖M.mulVec u i‖ ^ 2
              ≤ (∑ j : Fin p, ‖M i j‖ * ‖u j‖) ^ 2 := by
                  refine sq_le_sq.mpr ?_
                  rw [abs_of_nonneg (norm_nonneg _),
                    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
                      mul_nonneg (norm_nonneg _) (norm_nonneg _))]
                  simpa [Matrix.mulVec, dotProduct] using
                    norm_sum_le (Finset.univ : Finset (Fin p)) (fun j ↦ M i j * u j)
            _ ≤ (∑ j : Fin p, ‖M i j‖ ^ 2) * (∑ j : Fin p, ‖u j‖ ^ 2) :=
                  Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
                    (fun j ↦ ‖M i j‖) (fun j ↦ ‖u j‖)
    _ = (∑ i : Fin p, ∑ j : Fin p, ‖M i j‖ ^ (2 : ℝ)) * ∑ j : Fin p, ‖u j‖ ^ 2 := by
          simp only [Real.rpow_two, ← Finset.sum_mul]

private lemma mul_sqrt_sq_aux {C_P CH p x : ℝ} (hp : 0 ≤ p) :
    (C_P * Real.sqrt p * CH) * ((Real.sqrt p * C_P) * (x * 1)) = (p * C_P ^ 2 * CH) * x := by
  calc
    (C_P * Real.sqrt p * CH) * ((Real.sqrt p * C_P) * (x * 1))
      = ((Real.sqrt p * Real.sqrt p) * C_P ^ 2 * CH) * x := by ring
    _ = (p * C_P ^ 2 * CH) * x := by rw [Real.mul_self_sqrt hp]

private lemma norm_toLp_mulVec_three_le {p : ℕ}
    (M₁ M₂ M₃ : Matrix (Fin p) (Fin p) ℂ) (u : Fin p → ℂ)
    {b₁ b₂ b₃ bu : ℝ} (hb₁ : ‖M₁‖ ≤ b₁) (hb₂ : ‖M₂‖ ≤ b₂)
    (hb₃ : ‖M₃‖ ≤ b₃) (hbu : ‖WithLp.toLp 2 u‖ ≤ bu)
    (h2 : 0 ≤ b₂) (h3 : 0 ≤ b₃) :
    ‖WithLp.toLp 2 (M₁.mulVec (M₂.mulVec (M₃.mulVec u)))‖ ≤ b₁ * (b₂ * (b₃ * bu)) := by
  have h1 : ‖WithLp.toLp 2 (M₁.mulVec (M₂.mulVec (M₃.mulVec u)))‖ ≤
      ‖M₁‖ * ‖WithLp.toLp 2 (M₂.mulVec (M₃.mulVec u))‖ :=
    norm_toLp_mulVec_complex_le M₁ (M₂.mulVec (M₃.mulVec u))
  have h2' : ‖WithLp.toLp 2 (M₂.mulVec (M₃.mulVec u))‖ ≤
      ‖M₂‖ * ‖WithLp.toLp 2 (M₃.mulVec u)‖ :=
    norm_toLp_mulVec_complex_le M₂ (M₃.mulVec u)
  have h3' : ‖WithLp.toLp 2 (M₃.mulVec u)‖ ≤ ‖M₃‖ * ‖WithLp.toLp 2 u‖ :=
    norm_toLp_mulVec_complex_le M₃ u
  have hmul : ‖M₁‖ * (‖M₂‖ * (‖M₃‖ * ‖WithLp.toLp 2 u‖)) ≤ b₁ * (b₂ * (b₃ * bu)) := by
    refine mul_le_mul hb₁ ?_ (by positivity) ((norm_nonneg _).trans hb₁)
    refine mul_le_mul hb₂ ?_ (by positivity) h2
    exact mul_le_mul hb₃ hbu (norm_nonneg _) h3
  exact h1.trans ((mul_le_mul_of_nonneg_left (h2'.trans
    (mul_le_mul_of_nonneg_left h3' (norm_nonneg _))) (norm_nonneg _)).trans hmul)

private lemma frobenius_norm_mul_three_le {p : ℕ}
    (A B C : Matrix (Fin p) (Fin p) ℂ) {a b c : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) (hc : ‖C‖ ≤ c)
    (ha0 : 0 ≤ a) (hab0 : 0 ≤ a * b) :
    ‖A * B * C‖ ≤ a * b * c := by
  refine (Matrix.frobenius_norm_mul (A * B) C).trans ?_
  refine mul_le_mul ((Matrix.frobenius_norm_mul A B).trans
    (mul_le_mul ha hb (norm_nonneg _) ha0))
    hc (norm_nonneg _) hab0

private lemma norm_toLp_pi_single_zero_complex_le {p : ℕ} [NeZero p] :
    ‖WithLp.toLp 2 (Pi.single (M := fun _ : Fin p ↦ ℂ) (0 : Fin p) (1 : ℂ))‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum :
      (∑ i : Fin p, ‖(Pi.single (M := fun _ : Fin p ↦ ℂ) (0 : Fin p) (1 : ℂ)) i‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin p)]
    · simp
    · intro i _ hi; simp [hi]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  rw [hsum, Real.sqrt_one]

private lemma norm_matrix_triple_mulVec_le {p : ℕ} [NeZero p]
    (Pn Vh SigN : Matrix (Fin p) (Fin p) ℂ) (Z : Matrix (Fin p) (Fin p) ℝ)
    {C_P CH : ℝ} (hC_P : 0 < C_P)
    (hPinv_le : ‖Pn⁻¹‖ ≤ C_P) (hVh_le : ‖Vh‖ ≤ Real.sqrt p) (hSig_inv_le : ‖SigN⁻¹‖ ≤ CH) :
    ‖WithLp.toLp 2
        ((Pnᵀ⁻¹ * Vh * SigN⁻¹).mulVec
          ((Vh * Pn⁻¹).mulVec
            ((Z.map Complex.ofReal).mulVec (Pi.single (0 : Fin p) (1 : ℂ)))))‖ ≤
      ((p : ℝ) * C_P ^ 2 * CH) * ‖Z‖ := by
  have hPt_inv_le : ‖Pnᵀ⁻¹‖ ≤ C_P := by
    rw [← Matrix.transpose_nonsing_inv, Matrix.frobenius_norm_transpose]
    exact hPinv_le
  have hZ_c_eq : ‖Z.map Complex.ofReal‖ = ‖Z‖ := by
    rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
    simp only [Matrix.map_apply, Complex.norm_real]
  have hmat1 : ‖Pnᵀ⁻¹ * Vh * SigN⁻¹‖ ≤ C_P * Real.sqrt p * CH :=
    frobenius_norm_mul_three_le Pnᵀ⁻¹ Vh SigN⁻¹ hPt_inv_le hVh_le hSig_inv_le
      hC_P.le (by positivity)
  have hmat2 : ‖Vh * Pn⁻¹‖ ≤ Real.sqrt p * C_P :=
    (Matrix.frobenius_norm_mul Vh Pn⁻¹).trans
      (mul_le_mul hVh_le hPinv_le (norm_nonneg _) (by positivity))
  have hprod :
      ‖WithLp.toLp 2
          ((Pnᵀ⁻¹ * Vh * SigN⁻¹).mulVec
            ((Vh * Pn⁻¹).mulVec
              ((Z.map Complex.ofReal).mulVec (Pi.single (0 : Fin p) (1 : ℂ)))))‖ ≤
        (C_P * Real.sqrt p * CH) * ((Real.sqrt p * C_P) * (‖Z‖ * 1)) :=
    norm_toLp_mulVec_three_le (Pnᵀ⁻¹ * Vh * SigN⁻¹) (Vh * Pn⁻¹) (Z.map Complex.ofReal)
      (Pi.single (0 : Fin p) (1 : ℂ)) hmat1 hmat2 hZ_c_eq.le
      norm_toLp_pi_single_zero_complex_le (by positivity) (norm_nonneg _)
  have hsq := mul_sqrt_sq_aux (C_P := C_P) (CH := CH) (p := (p : ℝ)) (x := ‖Z‖)
    (Nat.cast_nonneg p)
  exact hprod.trans hsq.le

/-- **Consistency in probability of the multivariate OLS estimator** (`\label{Thm_Consist}`):
under `[IsProbabilityMeasure P]`, `(H₁)`, `(H₂₁)`, `(H₃)`, and `IsNearlyUnstableNoise`
(`𝔼[ε₁²] = σ² < ∞`), `‖\widehat{θ}_n - θ_n‖ → 0` in `P.real`-probability. -/
theorem tendsto_measureReal_norm_arOlsEst_sub {p : ℕ} [NeZero p]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v)
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      P.real {ω | δ ≤ ‖WithLp.toLp 2 (arOlsEst θSeq Φ₀ ε n ω - θSeq n)‖})
      atTop (𝓝 0) := by
  have hH3' := isHypH3_iff.mp hH3
  let A : ℕ → Matrix (Fin p) (Fin p) ℝ := fun m ↦ arCompanion (θSeq m)
  let ρ : ℕ → ℝ := fun n ↦ realSpectralRadius (A n)
  let μ : ℕ → Fin p → ℂ := fun n ↦ arEigenBranch θSeq lam n
  obtain ⟨n₀, hn₀, C_P, hC_P, C_pow, hC_pow, hdiag_all⟩ :=
    exists_arEigenBranch_diag_and_frobenius_bounds hH1 hH3
  have hbound : ∃ n₁ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ n > n₁, 0 ≤ ρ n ∧ ρ n < 1 ∧ ∀ k : ℕ, ‖A n ^ k‖ ≤ C * ρ n ^ k :=
    ⟨n₀, C_pow, hC_pow, fun n hn ↦
      ⟨realSpectralRadius_nonneg _, hH3'.2.1 n (hn₀.trans hn.le), (hdiag_all n hn).2.2.2.2.2.2.2⟩⟩
  have hr_lim : Tendsto (fun n : ℕ ↦ (1 - ρ n)⁻¹ / (n : ℝ)) atTop (𝓝 0) := by
    have hev : ∀ᶠ n in atTop, (1 - ρ n)⁻¹ / (n : ℝ) = (v n / (n : ℝ)) / c := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hρ_eq : 1 - ρ n = c / v n := by dsimp [ρ, A]; linarith [hH3'.2.2.1 n hn]
      rw [hρ_eq, inv_div]; ring
    have hdiv : Tendsto (fun n : ℕ ↦ (v n / (n : ℝ)) / c) atTop (𝓝 0) := by
      simpa using hH3'.2.2.2.2.div_const c
    exact hdiv.congr' (hev.mono fun _ h ↦ h.symm)
  have hH_unit := isUnit_arPrecisionComplex hH1 hH21 hNoise.σSq_pos.ne'
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.isOpen_iff.mp isOpen_isUnit_matrix _ hH_unit
  let Hinv := (arPrecisionComplex lam σSq)⁻¹
  let CH : ℝ := ‖Hinv‖ + 1
  have hCH : 0 < CH := by dsimp [CH]; positivity
  have hH_det_ne : (arPrecisionComplex lam σSq).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hH_unit)
  have hcont_inv :
      ContinuousAt (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M⁻¹) (arPrecisionComplex lam σSq) := by
    have hfun : (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M⁻¹) =
        fun M ↦ M.det⁻¹ • M.adjugate :=
      funext fun M ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hfun]
    exact ((continuous_id.matrix_det.continuousAt).inv₀ hH_det_ne).smul
      (continuous_id.matrix_adjugate.continuousAt)
  obtain ⟨η, hη, hinv_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp
    ((ContinuousAt.tendsto hcont_inv).eventually (Metric.ball_mem_nhds Hinv one_pos))
  let r_tol : ℝ := min (min η δ₀) 1
  have hr_tol : 0 < r_tol := lt_min (lt_min hη hδ₀) one_pos
  have hnot_inv_lim :
      Tendsto (fun n : ℕ ↦ P.real {ω | r_tol ≤
        ‖arRenormGramComplex θSeq lam Φ₀ ε n n ω - arPrecisionComplex lam σSq‖})
        atTop (𝓝 0) :=
    tendsto_measureReal_arRenormGramComplex hH1 hH21 hH3 hNoise hr_tol
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  let K : ℝ := (p : ℝ) * C_P ^ 2 * CH
  have hK : 0 < K := by positivity
  have hZ_lim : Tendsto (fun n : ℕ ↦ P.real {ω | δ / K ≤
      ‖(n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω‖}) atTop (𝓝 0) :=
    hNoise.tendsto_measureReal_inv_smul_varMartTerm A hbound hr_lim (div_pos hδ hK)
  have hsum_prob : Tendsto (fun n : ℕ ↦
      P.real {ω | r_tol ≤
        ‖arRenormGramComplex θSeq lam Φ₀ ε n n ω - arPrecisionComplex lam σSq‖} +
      P.real {ω | δ / K ≤ ‖(n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω‖}) atTop (𝓝 0) := by
    simpa only [add_zero] using hnot_inv_lim.add hZ_lim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_prob
  filter_upwards [eventually_gt_atTop n₀] with n hn
  have hn1 : 1 ≤ n := hn₀.trans hn.le
  obtain ⟨hinj, hbounds, _, _, _, hPn_le, hPinv_le, _⟩ := hdiag_all n hn
  have hP_unit : IsUnit (arEigenMatrix (μ n)) :=
    isUnit_arEigenMatrix hinj (fun j ↦ norm_pos_iff.mp (hbounds j).1)
  have hr_pos : 0 < 1 - ρ n := sub_pos.mpr (hH3'.2.1 n hn1)
  have hr_le1 : 1 - ρ n ≤ 1 := by linarith [realSpectralRadius_nonneg (A n)]
  let S₁ : Set Ω := {ω | r_tol ≤
    ‖arRenormGramComplex θSeq lam Φ₀ ε n n ω - arPrecisionComplex lam σSq‖}
  let S₂ : Set Ω := {ω | δ / K ≤ ‖(n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω‖}
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le S₁ S₂)
  simp only [Set.mem_ofPred_eq] at hω
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have hSig_close : ‖arRenormGramComplex θSeq lam Φ₀ ε n n ω - arPrecisionComplex lam σSq‖ <
      r_tol := lt_of_not_ge hnot.1
  have hZ_small : ‖(n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω‖ < δ / K := lt_of_not_ge hnot.2
  have hSig_mem_η : arRenormGramComplex θSeq lam Φ₀ ε n n ω ∈
      Metric.ball (arPrecisionComplex lam σSq) η :=
    mem_ball_iff_norm.mpr (hSig_close.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hSig_unit : IsUnit (arRenormGramComplex θSeq lam Φ₀ ε n n ω) :=
    hball₀ (mem_ball_iff_norm.mpr
      (hSig_close.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
  have hSig_inv_le : ‖(arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹‖ ≤ CH := by
    have h1 : ‖(arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - Hinv‖ < 1 :=
      mem_ball_iff_norm.mp (hinv_ball hSig_mem_η)
    have htri : ‖(arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹‖ ≤
        ‖(arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - Hinv‖ + ‖Hinv‖ := by
      simpa [sub_add_cancel] using
        norm_add_le ((arRenormGramComplex θSeq lam Φ₀ ε n n ω)⁻¹ - Hinv) Hinv
    dsimp only [CH]; linarith
  have herr := arOlsEst_sub_eq_of_isUnit θSeq lam Φ₀ ε hr_pos hP_unit hSig_unit hn1
  have herr_norm :
      ‖WithLp.toLp 2 (arOlsEst θSeq Φ₀ ε n ω - θSeq n)‖ =
        ‖WithLp.toLp 2 (fun i : Fin p ↦ ((arOlsEst θSeq Φ₀ ε n ω i - θSeq n i : ℝ) : ℂ))‖ := by
    simp only [EuclideanSpace.norm_eq, Pi.sub_apply, Real.norm_eq_abs, Complex.norm_real]
  have hbound_err : ‖WithLp.toLp 2 (arOlsEst θSeq Φ₀ ε n ω - θSeq n)‖ ≤
      K * ‖(n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω‖ := by
    rw [herr_norm, herr]
    exact norm_matrix_triple_mulVec_le (arEigenMatrix (μ n))
      ((arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map Complex.ofReal)
      (arRenormGramComplex θSeq lam Φ₀ ε n n ω) ((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω)
      hC_P hPinv_le (frobenius_norm_arRateDiagSqrt_ofReal_le hr_pos.le hr_le1) hSig_inv_le
  have hlt_δ : ‖WithLp.toLp 2 (arOlsEst θSeq Φ₀ ε n ω - θSeq n)‖ < δ := by
    calc
      ‖WithLp.toLp 2 (arOlsEst θSeq Φ₀ ε n ω - θSeq n)‖
        ≤ K * ‖(n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω‖ := hbound_err
      _ < K * (δ / K) := mul_lt_mul_of_pos_left hZ_small hK
      _ = δ := mul_div_cancel₀ δ hK.ne'
  exact not_le_of_gt hlt_δ hω

/-- **Consistency in probability toward the limiting parameter `θ`** (`\label{ConsistOLS}`,
Remark 2.2, eq. `(2.7)`): since `θSeq n → θ` under `IsHypH1`, `‖\widehat{θ}_n - θ‖ → 0` in
`P.real`-probability. -/
theorem tendsto_measureReal_norm_arOlsEst_sub_limit {p : ℕ} [NeZero p]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v)
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      P.real {ω | δ ≤ ‖WithLp.toLp 2 (arOlsEst θSeq Φ₀ ε n ω - θ)‖})
      atTop (𝓝 0) := by
  have hH1' := isHypH1_iff.mp hH1
  have hθ_norm_lim : Tendsto (fun n : ℕ ↦ ‖WithLp.toLp 2 (θSeq n - θ)‖) atTop (𝓝 0) := by
    have hsum_s : ∀ s : Finset (Fin p),
        Tendsto (fun n : ℕ ↦ ∑ i ∈ s, ‖θSeq n i - θ i‖ ^ 2) atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact tendsto_const_nhds
      | @insert a s ha ih =>
        have hcomp : Tendsto (fun n : ℕ ↦ arCompanion (θSeq n) 0 a) atTop (𝓝 (arCompanion θ 0 a)) :=
          (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hH1'.1) 0)) a
        have hdiff : Tendsto (fun n : ℕ ↦ θSeq n a - θ a) atTop (𝓝 0) := by
          simpa [arCompanion_apply_zero] using hcomp.sub_const (θ a)
        have ha_lim : Tendsto (fun n : ℕ ↦ ‖θSeq n a - θ a‖ ^ 2) atTop (𝓝 0) := by
          convert hdiff.norm.pow 2 using 1
          norm_num
        simp only [Finset.sum_insert ha]
        simpa only [add_zero] using ha_lim.add ih
    simpa [EuclideanSpace.norm_eq] using (hsum_s Finset.univ).sqrt
  have hθ_small : ∀ᶠ n : ℕ in atTop, ‖WithLp.toLp 2 (θSeq n - θ)‖ < δ / 2 :=
    hθ_norm_lim.eventually (gt_mem_nhds (by simpa using half_pos hδ))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_measureReal_norm_arOlsEst_sub hH1 hH21 hH3 hNoise (half_pos hδ))
  filter_upwards [hθ_small] with n hn_θ
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsplit :
      WithLp.toLp 2 (arOlsEst θSeq Φ₀ ε n ω - θ) =
        WithLp.toLp 2 (arOlsEst θSeq Φ₀ ε n ω - θSeq n) +
          WithLp.toLp 2 (θSeq n - θ) := by
    ext i; simp
  have htri : ‖WithLp.toLp 2 (arOlsEst θSeq Φ₀ ε n ω - θ)‖ ≤
      ‖WithLp.toLp 2 (arOlsEst θSeq Φ₀ ε n ω - θSeq n)‖ +
        ‖WithLp.toLp 2 (θSeq n - θ)‖ := by
    rw [hsplit]; exact norm_add_le _ _
  linarith

end OLSConsistency

end Papers.arxiv_2211_03385
