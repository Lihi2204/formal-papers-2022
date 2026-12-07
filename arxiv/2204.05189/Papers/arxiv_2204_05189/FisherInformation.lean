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
public import Papers.arxiv_2204_05189.JacobianDerivatives
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import PaperLib.InformationTheory.FisherInformation.Score.ProperComplexGaussian
public import PaperLib.Analysis.Matrix.SchurLoewner
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fisher Information Analysis and Constrained Cramér–Rao Bounds (Section V)

Formalizes Section V (, Eqs. (33)–(40)) of Mohammad A. Nazari,
Gonzalo Seco-Granados, Pontus Johannisson, and Henk Wymeersch, *MmWave 6D Radio Localization
with a Snapshot Observation from a Single BS* (`arXiv:2204.05189v2`), proved in Lean with
standard Lean axioms.

## Main declarations

* `ChanFullIdx`, `noiselessSignalChan`, `slepianBangsMatrix`, `properComplexGaussianScoreOp`,
  `hasLinearScoreOpAt_properComplexGaussian`, `fisherMatrix_properComplexGaussianScoreOp`,
  `slepianBangsMatrix_smul_ofReal`, `noiselessSignalChan_smul_pilot`,
  `hasLinearScoreOpAt_noiselessSignalChan`, `fisherMatrix_noiselessSignalChan`,
  `signalJacobian_fderiv_noiselessSignalChan_smul_pilot`,
  `fisherMatrix_noiselessSignalChan_of_noiseFigure`, `fisherMatrix_noiselessSignalChan_scaled`:
  channel parameter vector (Eq. (33)), Slepian–Bangs FIM (Eq. (34)), pilot-energy and UE
  noise-figure scaling, and proper complex Gaussian quadratic-mean score theorem.
* `efimChannel`, `inv_toBlocks₁₁_inv_eq_efimChannel`, `posDef_efimChannel`,
  `efimChannel_le_toBlocks₁₁`: EFIM via Schur complement (Eq. (35)).
* `locFIM`, `isSymm_locFIM`, `posSemidef_locFIM`, `fisherMatrix_comp_locJacobian`: localization
  vector `ξ` (Eq. (36)) and localization FIM `J_ξ = Υᵀ J_η Υ` (Eq. (37)).
* `so3Constraint`, `so3Constraint_eq_zero_iff`, `so3ConstraintJacobian`, `constraintJacobian`,
  `hasFDerivAt_so3Constraint_loc`, `TangentIdx`, `M0Matrix`, `ccrbTangentBasis`,
  `ccrbTangentBasis_transpose_mul_self`, `constraintJacobian_mul_ccrbTangentBasis`,
  `constraintJacobian_mulVec_eq_zero_iff`: `SO(3)` constraints, Jacobian `G(ξ)`, tangent basis `M`,
  and `range M = ker G` (Eqs. (38)–(39)).
* `ccrbMatrix`, `mseMatrix`, `stoicaNg_ccrb_of_unbiased`, `stoicaNg_ccrb`,
  `ccrbMatrix_le_mseMatrix`, `oeb`, `peb`, `ipeb`, `seb`, and RMSE lower bounds: Stoica–Ng
  CCRB (Eq. (40)) and OEB/PEB/IPEB/SEB inequalities.

## Source correspondence

* `main.tex` (Section V, Eqs. (33)–(40); Section II-B, Eq. (1)).

## Formalization notes

* **Eq. (34) UE noise figure `n₀` and pilot-energy convention (`main.tex:860`)**: In Section II-B
  (`main.tex:138`), AWGN `n_{k,n}` has covariance `n₀ N₀ I` and `‖w_k‖ = 1`, so projected noise
  `w_kᴴ n_{k,n}` has variance `σ² = n₀ N₀` (Slepian–Bangs factor `2 / (n₀ N₀)`). Eq. (34) writes
  `2 E_s / N₀`, omitting `n₀` and implicitly taking `ỹ_{k,n}` at unit-modulus `x̃_{k,n}` with
  `√E_s` factored out (as in Section VI-A `main.tex:945`, `x_{k,n} = √E_s`). Theorems
  `fisherMatrix_noiselessSignalChan_of_noiseFigure` and `fisherMatrix_noiselessSignalChan_scaled`
  prove the exact `2 / (n₀ N₀)` and `2 E_s / (n₀ N₀)` identities directly from `σ² = n₀ N₀`.
-/

@[expose] public section

namespace Papers.arxiv_2204_05189

open Filter MeasureTheory
open scoped Real Matrix MatrixOrder InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### 1. Channel Parameter Vector and Slepian–Bangs Formula (Section V-A, Eqs. (33)–(34)) -/

section SlepianBangs

/-- Index type for the `7 * (M + 1)` full channel parameters
`η_ch = [θ_A, θ_D, τ, h_R, h_I]` (Section V-A, Eq. (33)). -/
abbrev ChanFullIdx (M : ℕ) : Type := ChanIdx M ⊕ (Fin (M + 1) ⊕ Fin (M + 1))

/-- Cardinality of `ChanFullIdx M` equals `7 * (M + 1)`. -/
theorem card_chanFullIdx (M : ℕ) : Fintype.card (ChanFullIdx M) = 7 * (M + 1) := by
  simp [ChanFullIdx, Fintype.card_sum]; ring

/-- Explicit equivalence `ChanFullIdx M ≃ Fin (7 * (M + 1))`. -/
def chanFullIdxEquiv (M : ℕ) : ChanFullIdx M ≃ Fin (7 * (M + 1)) :=
  let eH : Fin (M + 1) ⊕ Fin (M + 1) ≃ Fin ((M + 1) + (M + 1)) := finSumFinEquiv
  (((chanIdxEquiv M).sumCongr eH).trans finSumFinEquiv).trans
    (finCongr (show 5 * (M + 1) + ((M + 1) + (M + 1)) = 7 * (M + 1) by ring))

/-- Extract the AoA pairs `θ_A` from `η : ChanFullIdx M → ℝ`. -/
def chanThetaA {M : ℕ} (η : ChanFullIdx M → ℝ) (m : Fin (M + 1)) : ℝ × ℝ :=
  (η (Sum.inl (Sum.inl (m, 0))), η (Sum.inl (Sum.inl (m, 1))))

/-- Extract the AoD pairs `θ_D` from `η : ChanFullIdx M → ℝ`. -/
def chanThetaD {M : ℕ} (η : ChanFullIdx M → ℝ) (m : Fin (M + 1)) : ℝ × ℝ :=
  (η (Sum.inl (Sum.inr (Sum.inl (m, 0)))), η (Sum.inl (Sum.inr (Sum.inl (m, 1)))))

/-- Extract the ToA vector `τ` from `η : ChanFullIdx M → ℝ`. -/
def chanTau {M : ℕ} (η : ChanFullIdx M → ℝ) (m : Fin (M + 1)) : ℝ :=
  η (Sum.inl (Sum.inr (Sum.inr m)))

/-- Extract the complex channel gains `h_m = h_{R,m} + j h_{I,m}` from `η : ChanFullIdx M → ℝ`. -/
def chanGain {M : ℕ} (η : ChanFullIdx M → ℝ) (m : Fin (M + 1)) : ℂ :=
  ⟨η (Sum.inr (Sum.inl m)), η (Sum.inr (Sum.inr m))⟩

@[simp, grind =] theorem chanThetaA_apply {M : ℕ} (η : ChanFullIdx M → ℝ) (m : Fin (M + 1)) :
    chanThetaA η m = (η (Sum.inl (Sum.inl (m, 0))), η (Sum.inl (Sum.inl (m, 1)))) := rfl

@[simp, grind =] theorem chanThetaD_apply {M : ℕ} (η : ChanFullIdx M → ℝ) (m : Fin (M + 1)) :
    chanThetaD η m =
      (η (Sum.inl (Sum.inr (Sum.inl (m, 0)))), η (Sum.inl (Sum.inr (Sum.inl (m, 1))))) := rfl

@[simp, grind =] theorem chanTau_apply {M : ℕ} (η : ChanFullIdx M → ℝ) (m : Fin (M + 1)) :
    chanTau η m = η (Sum.inl (Sum.inr (Sum.inr m))) := rfl

@[simp, grind =] theorem chanGain_apply {M : ℕ} (η : ChanFullIdx M → ℝ) (m : Fin (M + 1)) :
    chanGain η m = ⟨η (Sum.inr (Sum.inl m)), η (Sum.inr (Sum.inr m))⟩ := rfl

/-- Noise-free received signal `ỹ_{k,n}(η_ch)` viewed as a map from the `7(M+1)` channel
parameters `η : ChanFullIdx M → ℝ` to `Fin K × Fin Nf → ℂ`. -/
noncomputable def noiselessSignalChan {NUE NBS M K Nf : ℕ} (wavelength deltaF : ℝ)
    (deltaUE : Matrix (Fin 3) (Fin NUE) ℝ) (deltaBS : Matrix (Fin 3) (Fin NBS) ℝ)
    (w : Fin K → Fin NUE → ℂ) (f : Fin K → Fin NBS → ℂ) (x : Fin K → Fin Nf → ℂ)
    (η : ChanFullIdx M → ℝ) (p : Fin K × Fin Nf) : ℂ :=
  noiselessSignal wavelength deltaF deltaUE deltaBS w f x
    (chanGain η) (chanThetaA η) (chanThetaD η) (chanTau η) p.1 p.2

theorem noiselessSignalChan_def {NUE NBS M K Nf : ℕ} (wavelength deltaF : ℝ)
    (deltaUE : Matrix (Fin 3) (Fin NUE) ℝ) (deltaBS : Matrix (Fin 3) (Fin NBS) ℝ)
    (w : Fin K → Fin NUE → ℂ) (f : Fin K → Fin NBS → ℂ) (x : Fin K → Fin Nf → ℂ)
    (η : ChanFullIdx M → ℝ) :
    noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x η = fun p ↦ noiselessSignal
      wavelength deltaF deltaUE deltaBS w f x (chanGain η) (chanThetaA η) (chanThetaD η)
      (chanTau η) p.1 p.2 := rfl

@[simp, grind =] theorem noiselessSignalChan_apply {NUE NBS M K Nf : ℕ} (wavelength deltaF : ℝ)
    (deltaUE : Matrix (Fin 3) (Fin NUE) ℝ) (deltaBS : Matrix (Fin 3) (Fin NBS) ℝ)
    (w : Fin K → Fin NUE → ℂ) (f : Fin K → Fin NBS → ℂ) (x : Fin K → Fin Nf → ℂ)
    (η : ChanFullIdx M → ℝ) (p : Fin K × Fin Nf) :
    noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x η p = noiselessSignal wavelength
      deltaF deltaUE deltaBS w f x (chanGain η) (chanThetaA η) (chanThetaD η) (chanTau η)
      p.1 p.2 := rfl

/-- Slepian–Bangs channel Fisher information matrix (Eq. (34)):
`[J_{η_ch}]_{i,j} = snrCoeff * ∑ k n Re((∂_i ỹ_{k,n})ᴴ (∂_j ỹ_{k,n}))`. -/
noncomputable def slepianBangsMatrix {K Nf M : ℕ} (snrCoeff : ℝ)
    (dY : Matrix (Fin K × Fin Nf) (ChanFullIdx M) ℂ) :
    Matrix (ChanFullIdx M) (ChanFullIdx M) ℝ :=
  Matrix.of fun i j ↦ snrCoeff * ∑ p : Fin K × Fin Nf, (star (dY p i) * dY p j).re

theorem slepianBangsMatrix_def {K Nf M : ℕ} (snrCoeff : ℝ)
    (dY : Matrix (Fin K × Fin Nf) (ChanFullIdx M) ℂ) :
    slepianBangsMatrix snrCoeff dY =
      Matrix.of fun i j ↦ snrCoeff * ∑ p : Fin K × Fin Nf, (star (dY p i) * dY p j).re := rfl

@[simp, grind =] theorem slepianBangsMatrix_apply {K Nf M : ℕ} (snrCoeff : ℝ)
    (dY : Matrix (Fin K × Fin Nf) (ChanFullIdx M) ℂ) (i j : ChanFullIdx M) :
    slepianBangsMatrix snrCoeff dY i j =
      snrCoeff * ∑ p : Fin K × Fin Nf, (star (dY p i) * dY p j).re := rfl

/-- Symmetry of the Slepian–Bangs matrix `J_{η_ch}`. -/
theorem isSymm_slepianBangsMatrix {K Nf M : ℕ} (snrCoeff : ℝ)
    (dY : Matrix (Fin K × Fin Nf) (ChanFullIdx M) ℂ) :
    (slepianBangsMatrix snrCoeff dY).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, slepianBangsMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hc : (star (star (dY p j) * dY p i)).re = (star (dY p j) * dY p i).re :=
    Complex.conj_re _
  rw [← hc, star_mul, star_star]

/-- Positive semidefiniteness of `slepianBangsMatrix snrCoeff dY` whenever `0 ≤ snrCoeff`. -/
theorem posSemidef_slepianBangsMatrix {K Nf M : ℕ} {snrCoeff : ℝ} (hsnr : 0 ≤ snrCoeff)
    (dY : Matrix (Fin K × Fin Nf) (ChanFullIdx M) ℂ) :
    (slepianBangsMatrix snrCoeff dY).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_slepianBangsMatrix snrCoeff dY)) fun x ↦ ?_
  have hnormSq : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hnorm : ∀ p : Fin K × Fin Nf,
      ‖∑ i : ChanFullIdx M, dY p i * (x i : ℂ)‖ ^ 2 =
        ∑ i : ChanFullIdx M, ∑ j : ChanFullIdx M, x i * (star (dY p i) * dY p j).re * x j :=
    fun p ↦ by
      rw [hnormSq, star_sum, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        show (x i : ℂ) * star (dY p i) * (dY p j * (x j : ℂ)) =
          ((x i * x j : ℝ) : ℂ) * (star (dY p i) * dY p j) by push_cast; ring,
        Complex.re_ofReal_mul]
      ring
  have hsum : star x ⬝ᵥ (slepianBangsMatrix snrCoeff dY *ᵥ x) =
      snrCoeff * ∑ p : Fin K × Fin Nf, ‖∑ i : ChanFullIdx M, dY p i * (x i : ℂ)‖ ^ 2 := by
    rw [star_trivial]
    simp only [dotProduct, Matrix.mulVec, slepianBangsMatrix_apply, hnorm]
    have hswap : ∀ i : ChanFullIdx M,
        (∑ j : ChanFullIdx M, x i * (snrCoeff * ∑ p, (star (dY p i) * dY p j).re) * x j) =
          ∑ p : Fin K × Fin Nf, ∑ j : ChanFullIdx M,
            snrCoeff * (x i * (star (dY p i) * dY p j).re * x j) := fun i ↦ by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    calc (∑ i, x i * ∑ j, (snrCoeff * ∑ p, (star (dY p i) * dY p j).re) * x j)
        = ∑ i, ∑ j, x i * (snrCoeff * ∑ p, (star (dY p i) * dY p j).re) * x j :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i, ∑ p, ∑ j, snrCoeff * (x i * (star (dY p i) * dY p j).re * x j) :=
            Finset.sum_congr rfl fun i _ ↦ hswap i
      _ = ∑ p, ∑ i, ∑ j, snrCoeff * (x i * (star (dY p i) * dY p j).re * x j) := Finset.sum_comm
      _ = _ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  rw [hsum]
  exact mul_nonneg hsnr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Complex Jacobian matrix `∂μ / ∂η` extracted from a real Fréchet derivative
`dμ : (ChanFullIdx M → ℝ) →L[ℝ] (Fin K × Fin Nf → ℂ)`. -/
def signalJacobian {K Nf M : ℕ}
    (dμ : (ChanFullIdx M → ℝ) →L[ℝ] (Fin K × Fin Nf → ℂ)) :
    Matrix (Fin K × Fin Nf) (ChanFullIdx M) ℂ :=
  Matrix.of fun p j ↦ dμ (Pi.single j 1) p

@[simp, grind =] theorem signalJacobian_apply {K Nf M : ℕ}
    (dμ : (ChanFullIdx M → ℝ) →L[ℝ] (Fin K × Fin Nf → ℂ))
    (p : Fin K × Fin Nf) (j : ChanFullIdx M) :
    signalJacobian dμ p j = dμ (Pi.single j 1) p := rfl

/-- Action of `dμ` on `v : ChanFullIdx M → ℝ` via `signalJacobian dμ *ᵥ (fun j ↦ (v j : ℂ))`. -/
theorem signalJacobian_mulVec_ofReal {K Nf M : ℕ}
    (dμ : (ChanFullIdx M → ℝ) →L[ℝ] (Fin K × Fin Nf → ℂ)) (v : ChanFullIdx M → ℝ) :
    signalJacobian dμ *ᵥ (fun j ↦ (v j : ℂ)) = dμ v := by
  have hv : v = ∑ j : ChanFullIdx M, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  ext p
  simp [Matrix.mulVec, dotProduct, signalJacobian_apply, Complex.real_smul, mul_comm]

/-- Continuous linear score operator `S : (ChanFullIdx M → ℝ) →L[ℝ] Lp ℝ 2 ν` for an
isotropic proper complex Gaussian observation model `CN(m₀, σ² I)`. -/
noncomputable def properComplexGaussianScoreOp {K Nf M : ℕ}
    (m₀ : Fin K × Fin Nf → ℂ) (dY : Matrix (Fin K × Fin Nf) (ChanFullIdx M) ℂ) (σ : ℝ) :
    (ChanFullIdx M → ℝ) →L[ℝ]
      Lp ℝ 2 (TauCeti.Probability.properComplexGaussianMeasure m₀
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin K × Fin Nf) (Fin K × Fin Nf) ℂ))) :=
  ∑ j : ChanFullIdx M,
    (ContinuousLinearMap.proj (R := ℝ) j).smulRight
      (InformationTheory.properComplexGaussianScore m₀ (fun p ↦ dY p j) σ)

/-- Pointwise evaluation of `properComplexGaussianScoreOp` recovers
`InformationTheory.properComplexGaussianScore` along `dY *ᵥ (fun j ↦ (v j : ℂ))`. -/
theorem properComplexGaussianScoreOp_apply {K Nf M : ℕ}
    (m₀ : Fin K × Fin Nf → ℂ) (dY : Matrix (Fin K × Fin Nf) (ChanFullIdx M) ℂ) (σ : ℝ)
    (v : ChanFullIdx M → ℝ) :
    properComplexGaussianScoreOp m₀ dY σ v =
      InformationTheory.properComplexGaussianScore m₀ (dY *ᵥ (fun j ↦ (v j : ℂ))) σ := by
  let ν := TauCeti.Probability.properComplexGaussianMeasure m₀
    ((σ ^ 2 : ℂ) • (1 : Matrix (Fin K × Fin Nf) (Fin K × Fin Nf) ℂ))
  let g : ChanFullIdx M → Lp ℝ 2 ν := fun j ↦
    InformationTheory.properComplexGaussianScore m₀ (fun p ↦ dY p j) σ
  have hsum_ae : ∀ s : Finset (ChanFullIdx M),
      ((∑ j ∈ s, v j • g j : Lp ℝ 2 ν) : (Fin K × Fin Nf → ℂ) → ℝ) =ᵐ[ν]
        fun z ↦ ∑ j ∈ s, v j * (g j) z := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 ν] with z hz
        simp only [Finset.sum_empty]; exact hz
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (v a • g a) (∑ j ∈ s, v j • g j),
          Lp.coeFn_smul (v a) (g a), ih] with z hzadd hzsmul hzs
        rw [hzadd, Pi.add_apply, hzsmul, Pi.smul_apply, smul_eq_mul, hzs, Finset.sum_insert ha]
  have hcoord : ∀ᶠ z in ae ν, ∀ j : ChanFullIdx M,
      (g j) z = (2 / σ ^ 2) * ∑ p : Fin K × Fin Nf, (star (dY p j) * (z p - m₀ p)).re :=
    eventually_all.mpr fun j ↦ InformationTheory.coeFn_properComplexGaussianScore m₀ _ σ
  rw [Lp.ext_iff]
  have hL : ((properComplexGaussianScoreOp m₀ dY σ v : Lp ℝ 2 ν) :
      (Fin K × Fin Nf → ℂ) → ℝ) =
      ((∑ j : ChanFullIdx M, v j • g j : Lp ℝ 2 ν) : (Fin K × Fin Nf → ℂ) → ℝ) := by
    simp [properComplexGaussianScoreOp, g]
  rw [hL]
  filter_upwards [hsum_ae Finset.univ, hcoord,
    InformationTheory.coeFn_properComplexGaussianScore m₀
      (dY *ᵥ (fun j ↦ (v j : ℂ))) σ] with z hzs hzj hzr
  rw [hzs, hzr]
  have hmul : ∀ p : Fin K × Fin Nf,
      (star ((dY *ᵥ fun j ↦ (v j : ℂ)) p) * (z p - m₀ p)).re =
        ∑ j : ChanFullIdx M, v j * (star (dY p j) * (z p - m₀ p)).re := fun p ↦ by
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Complex.star_def,
      Complex.conj_ofReal, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, Complex.re_ofReal_mul]
  calc ∑ j, v j * (g j) z
      = ∑ j, (2 / σ ^ 2) * ∑ p, v j * (star (dY p j) * (z p - m₀ p)).re :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hzj j, mul_left_comm, Finset.mul_sum]
    _ = (2 / σ ^ 2) * ∑ j, ∑ p, v j * (star (dY p j) * (z p - m₀ p)).re := by
          rw [← Finset.mul_sum]
    _ = (2 / σ ^ 2) * ∑ p, ∑ j, v j * (star (dY p j) * (z p - m₀ p)).re := by
          rw [Finset.sum_comm]
    _ = (2 / σ ^ 2) * ∑ p, (star ((dY *ᵥ fun j ↦ (v j : ℂ)) p) * (z p - m₀ p)).re := by
          simp_rw [hmul]

private lemma dqmRemainderSq_congr_eq {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₂ Q : Measure Ω} (hP : P₁ = P₂) (t : ℝ)
    (u₁ : Lp ℝ 2 P₁) (u₂ : Lp ℝ 2 P₂) (hu : (u₁ : Ω → ℝ) =ᵐ[P₁] u₂) :
    MeasureTheory.dqmRemainderSq P₁ Q t u₁ = MeasureTheory.dqmRemainderSq P₂ Q t u₂ := by
  subst hP; rw [Lp.ext_iff.mpr hu]

private lemma hasDirectionalScoreAt_of_hasScoreAt {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → Measure Ω} {θ v : E}
    {u₀ : Lp ℝ 2 (P (θ + (0 : ℝ) • v))}
    (h : InformationTheory.HasScoreAt (fun t : ℝ ↦ P (θ + t • v)) 0 u₀)
    {u : Lp ℝ 2 (P θ)} (hu : (u₀ : Ω → ℝ) =ᵐ[P (θ + (0 : ℝ) • v)] u) :
    InformationTheory.HasDirectionalScoreAt P θ v u := by
  have h0 : P (θ + (0 : ℝ) • v) = P θ := by simp
  rw [InformationTheory.hasDirectionalScoreAt_iff]
  rw [InformationTheory.hasScoreAt_iff] at h
  rcases h with ⟨hprob, hev, hlim⟩
  refine ⟨h0 ▸ hprob, ?_, ?_⟩
  · filter_upwards [hev] with t ht; simpa using ht
  · refine hlim.congr' (Eventually.of_forall fun t ↦ ?_)
    simp only [zero_add]
    rw [dqmRemainderSq_congr_eq h0 t u₀ u hu]

/-- **Slepian–Bangs Score Theorem**: for any mean map
`μ : (ChanFullIdx M → ℝ) → (Fin K × Fin Nf → ℂ)` Fréchet differentiable at `η₀` with derivative
`dμ` and noise standard deviation `σ ≠ 0`,
`properComplexGaussianScoreOp (μ η₀) (signalJacobian dμ) σ` is a valid continuous linear score
operator for `η ↦ CN(μ η, σ² I)` at `η₀`. -/
theorem hasLinearScoreOpAt_properComplexGaussian {K Nf M : ℕ}
    {μ : (ChanFullIdx M → ℝ) → (Fin K × Fin Nf → ℂ)}
    {dμ : (ChanFullIdx M → ℝ) →L[ℝ] (Fin K × Fin Nf → ℂ)} {η₀ : ChanFullIdx M → ℝ}
    (hμ : HasFDerivAt μ dμ η₀) {σ : ℝ} (hσ : σ ≠ 0) :
    InformationTheory.HasLinearScoreOpAt
      (fun η ↦ TauCeti.Probability.properComplexGaussianMeasure (μ η)
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin K × Fin Nf) (Fin K × Fin Nf) ℂ)))
      η₀ (properComplexGaussianScoreOp (μ η₀) (signalJacobian dμ) σ) := by
  rw [InformationTheory.hasLinearScoreOpAt_iff]; intro v
  have hline : HasDerivAt (fun t : ℝ ↦ η₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add η₀
  have hμ0 : HasFDerivAt μ dμ (η₀ + (0 : ℝ) • v) := by simpa using hμ
  have hcomp : HasDerivAt (fun t : ℝ ↦ μ (η₀ + t • v)) (dμ v) 0 := hμ0.comp_hasDerivAt 0 hline
  have hcoord : ∀ p : Fin K × Fin Nf,
      HasDerivAt (fun t : ℝ ↦ μ (η₀ + t • v) p)
        ((signalJacobian dμ *ᵥ (fun j ↦ (v j : ℂ))) p) 0 := fun p ↦ by
    rw [signalJacobian_mulVec_ofReal]
    exact (ContinuousLinearMap.proj (R := ℝ) p).hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hscore := InformationTheory.hasScoreAt_properComplexGaussianMeasure_isotropic hcoord hσ
  have hm0 : μ (η₀ + (0 : ℝ) • v) = μ η₀ := by simp
  refine hasDirectionalScoreAt_of_hasScoreAt hscore ?_; rw [properComplexGaussianScoreOp_apply]
  let ν₀ := TauCeti.Probability.properComplexGaussianMeasure (μ (η₀ + (0 : ℝ) • v))
    ((σ ^ 2 : ℂ) • (1 : Matrix (Fin K × Fin Nf) (Fin K × Fin Nf) ℂ))
  have hae1 := InformationTheory.coeFn_properComplexGaussianScore (μ (η₀ + (0 : ℝ) • v))
    (signalJacobian dμ *ᵥ fun j ↦ (v j : ℂ)) σ
  have hae2 := InformationTheory.coeFn_properComplexGaussianScore (μ η₀)
    (signalJacobian dμ *ᵥ fun j ↦ (v j : ℂ)) σ
  have hae2' : (InformationTheory.properComplexGaussianScore (μ η₀)
      (signalJacobian dμ *ᵥ fun j ↦ (v j : ℂ)) σ : (Fin K × Fin Nf → ℂ) → ℝ) =ᵐ[ν₀]
      fun z ↦ (2 / σ ^ 2) * ∑ p, (star ((signalJacobian dμ *ᵥ fun j ↦ (v j : ℂ)) p) *
        (z p - μ η₀ p)).re := by dsimp [ν₀]; rw [hm0]; exact hae2
  filter_upwards [hae1, hae2'] with z hz1 hz2; rw [hz1, hz2, hm0]

private lemma norm_sq_properComplexGaussianScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ u : ι → ℂ) {σ : ℝ} (hσ : σ ≠ 0) :
    ‖InformationTheory.properComplexGaussianScore m₀ u σ‖ ^ 2 =
      (2 / σ ^ 2) * ∑ p : ι, ‖u p‖ ^ 2 := by
  let μ_line : ℝ → ι → ℂ := fun t p ↦ m₀ p + (t : ℂ) * u p
  have hderiv : ∀ p : ι, HasDerivAt (fun t : ℝ ↦ μ_line t p) (u p) 0 := fun p ↦ by
    have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa [μ_line] using (hofReal.mul_const (u p)).const_add (m₀ p)
  have hscore := InformationTheory.hasScoreAt_properComplexGaussianMeasure_isotropic hderiv hσ
  have hm0 : μ_line 0 = m₀ := by ext p; simp [μ_line]
  have hrew : ∀ m₁ m₂ : ι → ℂ, m₁ = m₂ →
      ‖InformationTheory.properComplexGaussianScore m₁ u σ‖ =
        ‖InformationTheory.properComplexGaussianScore m₂ u σ‖ := by rintro _ _ rfl; rfl
  have hfi := hscore.toReal_fisherInfo
  have htoReal :=
    InformationTheory.toReal_fisherInfo_properComplexGaussianMeasure_isotropic hderiv hσ
  rw [hfi, hrew (μ_line 0) m₀ hm0] at htoReal; exact htoReal

private lemma properComplexGaussianScore_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ u₁ u₂ : ι → ℂ) (σ : ℝ) :
    InformationTheory.properComplexGaussianScore m₀ (u₁ + u₂) σ =
      InformationTheory.properComplexGaussianScore m₀ u₁ σ +
        InformationTheory.properComplexGaussianScore m₀ u₂ σ := by
  rw [Lp.ext_iff]
  filter_upwards [InformationTheory.coeFn_properComplexGaussianScore m₀ (u₁ + u₂) σ,
    Lp.coeFn_add (InformationTheory.properComplexGaussianScore m₀ u₁ σ)
      (InformationTheory.properComplexGaussianScore m₀ u₂ σ),
    InformationTheory.coeFn_properComplexGaussianScore m₀ u₁ σ,
    InformationTheory.coeFn_properComplexGaussianScore m₀ u₂ σ] with z hsum hadd h1 h2
  rw [hsum, hadd, Pi.add_apply, h1, h2]
  simp only [Pi.add_apply, star_add, add_mul, Complex.add_re, Finset.sum_add_distrib, mul_add]

private lemma re_star_mul_eq_norm_sq_polar (z w : ℂ) :
    2 * (star z * w).re = ‖z + w‖ ^ 2 - ‖z‖ ^ 2 - ‖w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-- **Slepian–Bangs Fisher Matrix Identity (Eq. (34))**: for `σ ≠ 0`, the coordinate Fisher
information matrix of `properComplexGaussianScoreOp m₀ dY σ` equals
`slepianBangsMatrix (2 / σ ^ 2) dY`. -/
theorem fisherMatrix_properComplexGaussianScoreOp {K Nf M : ℕ}
    (m₀ : Fin K × Fin Nf → ℂ) (dY : Matrix (Fin K × Fin Nf) (ChanFullIdx M) ℂ)
    {σ : ℝ} (hσ : σ ≠ 0) :
    InformationTheory.fisherMatrix (properComplexGaussianScoreOp m₀ dY σ) =
      slepianBangsMatrix (2 / σ ^ 2) dY := by
  have hsingle : ∀ k : ChanFullIdx M, properComplexGaussianScoreOp m₀ dY σ (Pi.single k 1) =
      InformationTheory.properComplexGaussianScore m₀ (fun p ↦ dY p k) σ := fun k ↦ by
    rw [properComplexGaussianScoreOp_apply]; congr 1; ext p
    simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  ext i j; rw [InformationTheory.fisherMatrix_apply, hsingle i, hsingle j, slepianBangsMatrix_apply]
  set u₁ := InformationTheory.properComplexGaussianScore m₀ (fun p ↦ dY p i) σ
  set u₂ := InformationTheory.properComplexGaussianScore m₀ (fun p ↦ dY p j) σ
  have hpol : ⟪u₁, u₂⟫_ℝ = (1 / 2 : ℝ) * (‖u₁ + u₂‖ ^ 2 - ‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) := by
    have hn := norm_add_sq_real u₁ u₂; linarith
  have hadd : u₁ + u₂ = InformationTheory.properComplexGaussianScore m₀
      ((fun p ↦ dY p i) + (fun p ↦ dY p j)) σ :=
    (properComplexGaussianScore_add m₀ (fun p ↦ dY p i) (fun p ↦ dY p j) σ).symm
  rw [hpol, hadd, norm_sq_properComplexGaussianScore m₀ ((fun p ↦ dY p i) + (fun p ↦ dY p j)) hσ,
    norm_sq_properComplexGaussianScore m₀ (fun p ↦ dY p i) hσ,
    norm_sq_properComplexGaussianScore m₀ (fun p ↦ dY p j) hσ, ← mul_sub, ← mul_sub,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, mul_left_comm, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [Pi.add_apply]; linarith [re_star_mul_eq_norm_sq_polar (dY p i) (dY p j)]

/-- Scaling `dY` by a real scalar `a : ℝ` scales `slepianBangsMatrix` by `a ^ 2` (Eq. (34)). -/
theorem slepianBangsMatrix_smul_ofReal {K Nf M : ℕ} (c a : ℝ)
    (dY : Matrix (Fin K × Fin Nf) (ChanFullIdx M) ℂ) :
    slepianBangsMatrix c ((a : ℂ) • dY) = slepianBangsMatrix (c * a ^ 2) dY := by
  ext i j; simp only [slepianBangsMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ p : Fin K × Fin Nf,
      (star ((a : ℂ) * dY p i) * ((a : ℂ) * dY p j)).re =
        a ^ 2 * (star (dY p i) * dY p j).re := fun p ↦ by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      show star (dY p i) * (a : ℂ) * ((a : ℂ) * dY p j) =
        ((a ^ 2 : ℝ) : ℂ) * (star (dY p i) * dY p j) by push_cast; ring,
      Complex.re_ofReal_mul]
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- Factoring a real pilot amplitude `a` (`x_{k,n} = a x̃_{k,n}`, e.g. `a = √E_s` in
Section VI-A `main.tex:945`) scales `noiselessSignalChan` linearly by `(a : ℂ)`. -/
theorem noiselessSignalChan_smul_pilot {NUE NBS M K Nf : ℕ} (wavelength deltaF : ℝ)
    (deltaUE : Matrix (Fin 3) (Fin NUE) ℝ) (deltaBS : Matrix (Fin 3) (Fin NBS) ℝ)
    (w : Fin K → Fin NUE → ℂ) (f : Fin K → Fin NBS → ℂ) (a : ℝ)
    (xUnit : Fin K → Fin Nf → ℂ) (η : ChanFullIdx M → ℝ) :
    noiselessSignalChan wavelength deltaF deltaUE deltaBS w f
      (fun k n ↦ (a : ℂ) * xUnit k n) η =
      (a : ℂ) • noiselessSignalChan wavelength deltaF deltaUE deltaBS w f xUnit η := by
  ext ⟨k, n⟩
  simp only [noiselessSignalChan_apply, noiselessSignal_def, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

private lemma differentiable_dirVec_coord (i : Fin 3) :
    Differentiable ℝ (fun q : ℝ × ℝ ↦ dirVec q.1 q.2 i) := by
  fin_cases i
  · exact (Real.differentiable_sin.comp differentiable_snd).mul
      (Real.differentiable_cos.comp differentiable_fst)
  · exact (Real.differentiable_sin.comp differentiable_snd).mul
      (Real.differentiable_sin.comp differentiable_fst)
  · exact Real.differentiable_cos.comp differentiable_snd

private lemma differentiable_arrayResponse {N : ℕ} (wavelength : ℝ)
    (delta : Matrix (Fin 3) (Fin N) ℝ) (n : Fin N) :
    Differentiable ℝ (fun q : ℝ × ℝ ↦ arrayResponse wavelength delta q.1 q.2 n) := by
  simp_rw [arrayResponse_def]
  refine Differentiable.cexp (Differentiable.const_mul (Complex.ofRealCLM.differentiable.comp ?_) _)
  exact Differentiable.fun_sum (u := Finset.univ) fun i _ ↦
    (differentiable_dirVec_coord i).const_mul (delta i n)

/-- `noiselessSignalChan` is Fréchet differentiable everywhere w.r.t. `η_ch : ChanFullIdx M → ℝ`. -/
theorem differentiable_noiselessSignalChan {NUE NBS M K Nf : ℕ} (wavelength deltaF : ℝ)
    (deltaUE : Matrix (Fin 3) (Fin NUE) ℝ) (deltaBS : Matrix (Fin 3) (Fin NBS) ℝ)
    (w : Fin K → Fin NUE → ℂ) (f : Fin K → Fin NBS → ℂ) (x : Fin K → Fin Nf → ℂ) :
    Differentiable ℝ (noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x :
      (ChanFullIdx M → ℝ) → Fin K × Fin Nf → ℂ) := by
  rw [differentiable_pi]; intro ⟨k, n⟩
  have hfun : (fun η : ChanFullIdx M → ℝ ↦
      noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x η (k, n)) =
      fun η ↦ ∑ m : Fin (M + 1), chanGain η m *
        (∑ i : Fin NUE, star (w k i) *
          arrayResponse wavelength deltaUE (chanThetaA η m).1 (chanThetaA η m).2 i) *
        (∑ j : Fin NBS,
          arrayResponse wavelength deltaBS (chanThetaD η m).1 (chanThetaD η m).2 j * f k j) *
        x k n * Complex.exp (-Complex.I * 2 * (Real.pi : ℂ) * ((n : ℝ) : ℂ) *
          (deltaF : ℂ) * (chanTau η m : ℂ)) := by
    ext η; rw [noiselessSignalChan_apply, noiselessSignal_eq_factored]; rfl
  rw [hfun]; refine Differentiable.fun_sum fun m _ ↦ ?_
  have hA_pair : Differentiable ℝ (fun η : ChanFullIdx M → ℝ ↦ chanThetaA η m) :=
    (differentiable_apply (Sum.inl (Sum.inl (m, 0)))).prodMk
      (differentiable_apply (Sum.inl (Sum.inl (m, 1))))
  have hD_pair : Differentiable ℝ (fun η : ChanFullIdx M → ℝ ↦ chanThetaD η m) :=
    (differentiable_apply (Sum.inl (Sum.inr (Sum.inl (m, 0))))).prodMk
      (differentiable_apply (Sum.inl (Sum.inr (Sum.inl (m, 1)))))
  have hg : Differentiable ℝ (fun η : ChanFullIdx M → ℝ ↦ chanGain η m) := by
    have hre : (fun η : ChanFullIdx M → ℝ ↦ chanGain η m) = fun η ↦
        (η (Sum.inr (Sum.inl m)) : ℂ) + (η (Sum.inr (Sum.inr m)) : ℂ) * Complex.I := by
      ext η; apply Complex.ext <;> simp
    rw [hre]
    exact (Complex.ofRealCLM.differentiable.comp (differentiable_apply _)).add
      ((Complex.ofRealCLM.differentiable.comp (differentiable_apply _)).mul_const Complex.I)
  have haUE := Differentiable.fun_sum (u := Finset.univ) fun i _ ↦
    ((differentiable_arrayResponse wavelength deltaUE i).comp hA_pair).const_mul (star (w k i))
  have haBS := Differentiable.fun_sum (u := Finset.univ) fun j _ ↦
    ((differentiable_arrayResponse wavelength deltaBS j).comp hD_pair).mul_const (f k j)
  have hexp : Differentiable ℝ (fun η : ChanFullIdx M → ℝ ↦ Complex.exp
      (-Complex.I * 2 * (Real.pi : ℂ) * ((n : ℝ) : ℂ) * (deltaF : ℂ) * (chanTau η m : ℂ))) :=
    ((Complex.ofRealCLM.differentiable.comp (differentiable_apply _)).const_mul _).cexp
  exact (((hg.mul haUE).mul haBS).mul_const (x k n)).mul hexp

/-- Concrete specialization of the Slepian–Bangs score theorem to `noiselessSignalChan`. -/
theorem hasLinearScoreOpAt_noiselessSignalChan {NUE NBS M K Nf : ℕ} (wavelength deltaF : ℝ)
    (deltaUE : Matrix (Fin 3) (Fin NUE) ℝ) (deltaBS : Matrix (Fin 3) (Fin NBS) ℝ)
    (w : Fin K → Fin NUE → ℂ) (f : Fin K → Fin NBS → ℂ) (x : Fin K → Fin Nf → ℂ)
    (η₀ : ChanFullIdx M → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    InformationTheory.HasLinearScoreOpAt
      (fun η ↦ TauCeti.Probability.properComplexGaussianMeasure
        (noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x η)
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin K × Fin Nf) (Fin K × Fin Nf) ℂ)))
      η₀ (properComplexGaussianScoreOp
        (noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x η₀)
        (signalJacobian (fderiv ℝ
          (noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x) η₀)) σ) :=
  hasLinearScoreOpAt_properComplexGaussian
    (differentiable_noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x η₀).hasFDerivAt hσ

/-- Concrete specialization of Eq. (34) to `noiselessSignalChan`. -/
theorem fisherMatrix_noiselessSignalChan {NUE NBS M K Nf : ℕ} (wavelength deltaF : ℝ)
    (deltaUE : Matrix (Fin 3) (Fin NUE) ℝ) (deltaBS : Matrix (Fin 3) (Fin NBS) ℝ)
    (w : Fin K → Fin NUE → ℂ) (f : Fin K → Fin NBS → ℂ) (x : Fin K → Fin Nf → ℂ)
    (η₀ : ChanFullIdx M → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    InformationTheory.fisherMatrix (properComplexGaussianScoreOp
        (noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x η₀)
        (signalJacobian (fderiv ℝ
          (noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x) η₀)) σ) =
      slepianBangsMatrix (2 / σ ^ 2) (signalJacobian (fderiv ℝ
        (noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x) η₀)) :=
  fisherMatrix_properComplexGaussianScoreOp _ _ hσ

/-- Factoring a real pilot amplitude `a` scales `signalJacobian (fderiv ℝ ...)` by `(a : ℂ)`. -/
theorem signalJacobian_fderiv_noiselessSignalChan_smul_pilot {NUE NBS M K Nf : ℕ}
    (wavelength deltaF : ℝ) (deltaUE : Matrix (Fin 3) (Fin NUE) ℝ)
    (deltaBS : Matrix (Fin 3) (Fin NBS) ℝ) (w : Fin K → Fin NUE → ℂ)
    (f : Fin K → Fin NBS → ℂ) (a : ℝ) (xUnit : Fin K → Fin Nf → ℂ)
    (η₀ : ChanFullIdx M → ℝ) :
    signalJacobian (fderiv ℝ (noiselessSignalChan wavelength deltaF deltaUE deltaBS w f
        (fun k n ↦ (a : ℂ) * xUnit k n)) η₀) =
      (a : ℂ) • signalJacobian (fderiv ℝ
        (noiselessSignalChan wavelength deltaF deltaUE deltaBS w f xUnit) η₀) := by
  have hfun : (noiselessSignalChan (M := M) wavelength deltaF deltaUE deltaBS w f
      (fun k n ↦ (a : ℂ) * xUnit k n) : (ChanFullIdx M → ℝ) → Fin K × Fin Nf → ℂ) =
      (a : ℂ) • noiselessSignalChan wavelength deltaF deltaUE deltaBS w f xUnit :=
    funext fun η ↦ noiselessSignalChan_smul_pilot wavelength deltaF deltaUE deltaBS w f a xUnit η
  have hfd := ((differentiable_noiselessSignalChan wavelength deltaF deltaUE deltaBS
    w f xUnit η₀).hasFDerivAt).const_smul (a : ℂ)
  rw [hfun, hfd.fderiv]
  ext p j; simp only [signalJacobian_apply, smul_apply, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul]

/-- Noise-figure Slepian–Bangs specialization (Section II-B `main.tex:138`, Eq. (34)
`main.tex:860`): projected AWGN `w_kᴴ n_{k,n}` with `‖w_k‖ = 1` has variance `σ² = n₀ N₀`. -/
theorem fisherMatrix_noiselessSignalChan_of_noiseFigure {NUE NBS M K Nf : ℕ}
    (wavelength deltaF : ℝ) (deltaUE : Matrix (Fin 3) (Fin NUE) ℝ)
    (deltaBS : Matrix (Fin 3) (Fin NBS) ℝ) (w : Fin K → Fin NUE → ℂ)
    (f : Fin K → Fin NBS → ℂ) (x : Fin K → Fin Nf → ℂ) (η₀ : ChanFullIdx M → ℝ)
    {σ n0 N0 : ℝ} (hσ0 : σ ≠ 0) (hσ : σ ^ 2 = n0 * N0) :
    InformationTheory.fisherMatrix (properComplexGaussianScoreOp
        (noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x η₀)
        (signalJacobian (fderiv ℝ
          (noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x) η₀)) σ) =
      slepianBangsMatrix (2 / (n0 * N0)) (signalJacobian (fderiv ℝ
        (noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x) η₀)) := by
  rw [fisherMatrix_noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x η₀ hσ0, hσ]

/-- Pilot-energy-scaled Slepian–Bangs specialization (Section II-B `main.tex:138`, Eq. (34)
 `main.tex:860`, Section VI-A `main.tex:945`): under
`σ² = n₀ N₀` and `x_{k,n} = √E_s x̃_{k,n}` (`0 ≤ E_s`), the FIM equals
`slepianBangsMatrix (2 * Es / (n0 * N0))` at `xUnit`. Note that `main.tex:860` (Eq. (34)) omits
`n₀` and implicitly assumes unit-modulus `x̃_{k,n}` with `√E_s` factored out. -/
theorem fisherMatrix_noiselessSignalChan_scaled {NUE NBS M K Nf : ℕ}
    (wavelength deltaF : ℝ) (deltaUE : Matrix (Fin 3) (Fin NUE) ℝ)
    (deltaBS : Matrix (Fin 3) (Fin NBS) ℝ) (w : Fin K → Fin NUE → ℂ)
    (f : Fin K → Fin NBS → ℂ) {x xUnit : Fin K → Fin Nf → ℂ} (η₀ : ChanFullIdx M → ℝ)
    {σ n0 N0 Es : ℝ} (hσ0 : σ ≠ 0) (hσ : σ ^ 2 = n0 * N0)
    (hEs : 0 ≤ Es) (hx : ∀ k n, x k n = (Real.sqrt Es : ℂ) * xUnit k n) :
    InformationTheory.fisherMatrix (properComplexGaussianScoreOp
        (noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x η₀)
        (signalJacobian (fderiv ℝ
          (noiselessSignalChan wavelength deltaF deltaUE deltaBS w f x) η₀)) σ) =
      slepianBangsMatrix (2 * Es / (n0 * N0)) (signalJacobian (fderiv ℝ
        (noiselessSignalChan wavelength deltaF deltaUE deltaBS w f xUnit) η₀)) := by
  have hx_eq : x = fun k n ↦ (Real.sqrt Es : ℂ) * xUnit k n := funext₂ hx
  rw [fisherMatrix_noiselessSignalChan_of_noiseFigure wavelength deltaF deltaUE deltaBS w f x η₀
    hσ0 hσ, hx_eq, signalJacobian_fderiv_noiselessSignalChan_smul_pilot,
    slepianBangsMatrix_smul_ofReal, Real.sq_sqrt hEs, div_mul_eq_mul_div]

end SlepianBangs

/-! ### 2. Equivalent Fisher Information Matrix via Schur Complement (Eq. (35)) -/

section EFIM

/-- Equivalent Fisher Information Matrix `J_η` of the angle/delay channel parameters `[θ_A, θ_D, τ]`
obtained as the Schur complement of the channel gain block `(h_R, h_I)` in `J_{η_ch}` (Eq. (35)). -/
noncomputable def efimChannel {M : ℕ}
    (J_ch : Matrix (ChanFullIdx M) (ChanFullIdx M) ℝ) : Matrix (ChanIdx M) (ChanIdx M) ℝ :=
  Matrix.schurComplement J_ch.toBlocks₁₁ J_ch.toBlocks₁₂ J_ch.toBlocks₂₂

theorem efimChannel_def {M : ℕ} (J_ch : Matrix (ChanFullIdx M) (ChanFullIdx M) ℝ) :
    efimChannel J_ch = Matrix.schurComplement J_ch.toBlocks₁₁ J_ch.toBlocks₁₂ J_ch.toBlocks₂₂ :=
  rfl

@[simp, grind =] theorem efimChannel_apply {M : ℕ}
    (J_ch : Matrix (ChanFullIdx M) (ChanFullIdx M) ℝ) (i j : ChanIdx M) :
    efimChannel J_ch i j =
      J_ch.toBlocks₁₁ i j - (J_ch.toBlocks₁₂ * J_ch.toBlocks₂₂⁻¹ * J_ch.toBlocks₁₂ᴴ) i j := rfl

/-- Explicit real-transpose expansion `J_11 - J_12 * J_22⁻¹ * J_12ᵀ`. -/
theorem efimChannel_eq_sub_transpose {M : ℕ}
    (J_ch : Matrix (ChanFullIdx M) (ChanFullIdx M) ℝ) :
    efimChannel J_ch = J_ch.toBlocks₁₁ - J_ch.toBlocks₁₂ * J_ch.toBlocks₂₂⁻¹ * J_ch.toBlocks₁₂ᵀ :=
  Matrix.schurComplement_eq_sub_transpose _ _ _

/-- Symmetry of `efimChannel J_ch` when `J_ch` is symmetric. -/
theorem isSymm_efimChannel {M : ℕ} {J_ch : Matrix (ChanFullIdx M) (ChanFullIdx M) ℝ}
    (hJ : J_ch.IsSymm) : (efimChannel J_ch).IsSymm := by
  have h11 : J_ch.toBlocks₁₁.IsSymm := by
    ext i j; exact congrArg (fun M ↦ M (Sum.inl i) (Sum.inl j)) hJ
  have h22 : J_ch.toBlocks₂₂.IsSymm := by
    ext i j; exact congrArg (fun M ↦ M (Sum.inr i) (Sum.inr j)) hJ
  exact Matrix.isSymm_schurComplement h11 _ h22

/-- The nuisance gain block `J_ch.toBlocks₂₂` is positive definite when `J_ch` is positive
definite. -/
theorem posDef_toBlocks₂₂_of_posDef {M : ℕ}
    {J_ch : Matrix (ChanFullIdx M) (ChanFullIdx M) ℝ} (hJ : J_ch.PosDef) :
    J_ch.toBlocks₂₂.PosDef := by
  simpa only [show J_ch.submatrix Sum.inr Sum.inr = J_ch.toBlocks₂₂ from rfl] using
    hJ.submatrix Sum.inr_injective

private lemma fromBlocks_toBlocks_eq_conjTranspose {M : ℕ}
    {J_ch : Matrix (ChanFullIdx M) (ChanFullIdx M) ℝ} (hJ : J_ch.IsHermitian) :
    Matrix.fromBlocks J_ch.toBlocks₁₁ J_ch.toBlocks₁₂ J_ch.toBlocks₁₂ᴴ J_ch.toBlocks₂₂ = J_ch := by
  have h21 : J_ch.toBlocks₁₂ᴴ = J_ch.toBlocks₂₁ := by
    ext i j; have hij := congrFun (congrFun hJ (Sum.inl j)) (Sum.inr i)
    simpa [Matrix.conjTranspose_apply, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using hij.symm
  rw [h21, Matrix.fromBlocks_toBlocks]

/-- Positive definiteness of `efimChannel J_ch` whenever `J_ch.PosDef`. -/
theorem posDef_efimChannel {M : ℕ} {J_ch : Matrix (ChanFullIdx M) (ChanFullIdx M) ℝ}
    (hJ : J_ch.PosDef) : (efimChannel J_ch).PosDef := by
  have hblk : (Matrix.fromBlocks J_ch.toBlocks₁₁ J_ch.toBlocks₁₂ J_ch.toBlocks₁₂ᴴ
      J_ch.toBlocks₂₂).PosDef := by
    simpa only [fromBlocks_toBlocks_eq_conjTranspose hJ.isHermitian] using hJ
  exact Matrix.posDef_schurComplement_of_fromBlocks hblk

/-- **Eq. (35) (EFIM Inversion Identity)**: when `J_ch.PosDef`,
`((J_ch⁻¹).toBlocks₁₁)⁻¹ = efimChannel J_ch`. -/
theorem inv_toBlocks₁₁_inv_eq_efimChannel {M : ℕ}
    {J_ch : Matrix (ChanFullIdx M) (ChanFullIdx M) ℝ} (hJ : J_ch.PosDef) :
    ((J_ch⁻¹).toBlocks₁₁)⁻¹ = efimChannel J_ch := by
  have hD : J_ch.toBlocks₂₂.PosDef := posDef_toBlocks₂₂_of_posDef hJ
  have hE : (efimChannel J_ch).PosDef := posDef_efimChannel hJ
  have h21 : J_ch.toBlocks₂₁ = J_ch.toBlocks₁₂ᴴ := by
    ext i j; have hij := congrFun (congrFun hJ.isHermitian (Sum.inl j)) (Sum.inr i)
    simpa [Matrix.conjTranspose_apply, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using hij
  let _ : Invertible J_ch.toBlocks₂₂ := hD.isUnit.invertible
  let _ : Invertible (efimChannel J_ch) := hE.isUnit.invertible
  have hS_eq : J_ch.toBlocks₁₁ - J_ch.toBlocks₁₂ * ⅟J_ch.toBlocks₂₂ * J_ch.toBlocks₂₁ =
      efimChannel J_ch := by
    rw [h21, Matrix.invOf_eq_nonsing_inv, efimChannel_def, Matrix.schurComplement_def]
  let _ : Invertible (J_ch.toBlocks₁₁ - J_ch.toBlocks₁₂ * ⅟J_ch.toBlocks₂₂ * J_ch.toBlocks₂₁) :=
    Invertible.copy ‹_› _ hS_eq
  let _ : Invertible J_ch := hJ.isUnit.invertible
  let _ : Invertible (Matrix.fromBlocks J_ch.toBlocks₁₁ J_ch.toBlocks₁₂ J_ch.toBlocks₂₁
      J_ch.toBlocks₂₂) := Invertible.copy ‹_› _ (Matrix.fromBlocks_toBlocks J_ch)
  have hinv_blk := Matrix.invOf_fromBlocks₂₂_eq J_ch.toBlocks₁₁ J_ch.toBlocks₁₂ J_ch.toBlocks₂₁
    J_ch.toBlocks₂₂
  have hblk_inv : J_ch⁻¹ = ⅟(Matrix.fromBlocks J_ch.toBlocks₁₁ J_ch.toBlocks₁₂ J_ch.toBlocks₂₁
      J_ch.toBlocks₂₂) := by rw [Matrix.invOf_eq_nonsing_inv, Matrix.fromBlocks_toBlocks]
  have h11 : (J_ch⁻¹).toBlocks₁₁ = (efimChannel J_ch)⁻¹ := by
    rw [hblk_inv, hinv_blk, Matrix.toBlocks_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hS_eq]
  rw [h11]; refine Matrix.inv_eq_right_inv ?_
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hE.isUnit)

/-- Loewner information-loss inequality: `efimChannel J_ch ≤ J_ch.toBlocks₁₁`. -/
theorem efimChannel_le_toBlocks₁₁ {M : ℕ} {J_ch : Matrix (ChanFullIdx M) (ChanFullIdx M) ℝ}
    (hJ : J_ch.PosDef) : efimChannel J_ch ≤ J_ch.toBlocks₁₁ := by
  have hD : J_ch.toBlocks₂₂.PosDef := posDef_toBlocks₂₂_of_posDef hJ
  rw [Matrix.le_iff]
  have hdiff : J_ch.toBlocks₁₁ - efimChannel J_ch =
      Matrix.quadOverLin J_ch.toBlocks₁₂ᴴ J_ch.toBlocks₂₂ := by
    rw [efimChannel_def, Matrix.schurComplement_eq_sub_quadOverLin, sub_sub_cancel]
  rw [hdiff]; exact Matrix.posSemidef_quadOverLin _ hD.posSemidef

end EFIM

/-! ### 3. Localization Parameter FIM `J_ξ = Υᵀ J_η Υ` (Eqs. (36)–(37)) -/

section LocalizationFIM

/-- Localization Fisher Information Matrix `J_ξ = Υᵀ J_η Υ` (Eq. (37)). -/
def locFIM {M : ℕ} (Upsilon : Matrix (ChanIdx M) (LocIdx M) ℝ)
    (J_eta : Matrix (ChanIdx M) (ChanIdx M) ℝ) : Matrix (LocIdx M) (LocIdx M) ℝ :=
  Upsilonᵀ * J_eta * Upsilon

theorem locFIM_def {M : ℕ} (Upsilon : Matrix (ChanIdx M) (LocIdx M) ℝ)
    (J_eta : Matrix (ChanIdx M) (ChanIdx M) ℝ) :
    locFIM Upsilon J_eta = Upsilonᵀ * J_eta * Upsilon := rfl

@[simp, grind =] theorem locFIM_apply {M : ℕ} (Upsilon : Matrix (ChanIdx M) (LocIdx M) ℝ)
    (J_eta : Matrix (ChanIdx M) (ChanIdx M) ℝ) (i j : LocIdx M) :
    locFIM Upsilon J_eta i j = (Upsilonᵀ * J_eta * Upsilon) i j := rfl

/-- Symmetry of `locFIM Upsilon J_eta` when `J_eta` is symmetric. -/
theorem isSymm_locFIM {M : ℕ} (Upsilon : Matrix (ChanIdx M) (LocIdx M) ℝ)
    {J_eta : Matrix (ChanIdx M) (ChanIdx M) ℝ} (hJ : J_eta.IsSymm) :
    (locFIM Upsilon J_eta).IsSymm := by
  rw [locFIM_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hJ,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Positive semidefiniteness of `locFIM Upsilon J_eta` when `J_eta.PosSemidef`. -/
theorem posSemidef_locFIM {M : ℕ} (Upsilon : Matrix (ChanIdx M) (LocIdx M) ℝ)
    {J_eta : Matrix (ChanIdx M) (ChanIdx M) ℝ} (hJ : J_eta.PosSemidef) :
    (locFIM Upsilon J_eta).PosSemidef := by
  simpa [locFIM_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hJ.conjTranspose_mul_mul_same Upsilon

/-- **Eq. (37) Reparametrization Law**: pulling a channel score operator `S` back along the
localization Jacobian `Υ` produces Fisher information matrix `locFIM Υ (fisherMatrix S)`. -/
theorem fisherMatrix_comp_locJacobian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {M : ℕ}
    (S : (ChanIdx M → ℝ) →L[ℝ] Lp ℝ 2 μ) (Upsilon : Matrix (ChanIdx M) (LocIdx M) ℝ) :
    InformationTheory.fisherMatrix
        (S.comp (Matrix.mulVecLin Upsilon).toContinuousLinearMap) =
      locFIM Upsilon (InformationTheory.fisherMatrix S) :=
  InformationTheory.fisherMatrix_comp_mulVecLin S Upsilon

end LocalizationFIM

/-! ### 4. Orthogonality Constraints, Jacobian `G(ξ)`, and Tangent Basis `M` (Eqs. (38)–(39)) -/

section SO3ConstraintsAndTangentBasis

/-- Six orthogonality constraints `h(R) = [‖r₁‖² - 1, r₂ᵀ r₁, r₃ᵀ r₁, ‖r₂‖² - 1, r₂ᵀ r₃, ‖r₃‖² - 1]`
characterizing `Rᵀ R = I₃` (Eq. (38), `main.tex:880-883`). -/
noncomputable def so3Constraint (R : Matrix (Fin 3) (Fin 3) ℝ) : Fin 6 → ℝ :=
  ![⟪matCol R 0, matCol R 0⟫_ℝ - 1, ⟪matCol R 1, matCol R 0⟫_ℝ, ⟪matCol R 2, matCol R 0⟫_ℝ,
    ⟪matCol R 1, matCol R 1⟫_ℝ - 1, ⟪matCol R 1, matCol R 2⟫_ℝ, ⟪matCol R 2, matCol R 2⟫_ℝ - 1]

theorem so3Constraint_def (R : Matrix (Fin 3) (Fin 3) ℝ) :
    so3Constraint R =
      ![⟪matCol R 0, matCol R 0⟫_ℝ - 1, ⟪matCol R 1, matCol R 0⟫_ℝ, ⟪matCol R 2, matCol R 0⟫_ℝ,
        ⟪matCol R 1, matCol R 1⟫_ℝ - 1, ⟪matCol R 1, matCol R 2⟫_ℝ,
        ⟪matCol R 2, matCol R 2⟫_ℝ - 1] := rfl

private lemma inner_matCol_eq_transpose_mul (R : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) :
    ⟪matCol R a, matCol R b⟫_ℝ = (Rᵀ * R) a b := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply, mul_comm]

/-- `so3Constraint R = 0` holds if and only if `R ∈ O(3)` (`Matrix.orthogonalGroup (Fin 3) ℝ`). -/
theorem so3Constraint_eq_zero_iff (R : Matrix (Fin 3) (Fin 3) ℝ) :
    so3Constraint R = 0 ↔ R ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ]
  constructor
  · intro h
    have h0 : ⟪matCol R 0, matCol R 0⟫_ℝ = 1 := sub_eq_zero.mp (congrFun h 0)
    have h1 : ⟪matCol R 1, matCol R 0⟫_ℝ = 0 := congrFun h 1
    have h2 : ⟪matCol R 2, matCol R 0⟫_ℝ = 0 := congrFun h 2
    have h3 : ⟪matCol R 1, matCol R 1⟫_ℝ = 1 := sub_eq_zero.mp (congrFun h 3)
    have h4 : ⟪matCol R 1, matCol R 2⟫_ℝ = 0 := congrFun h 4
    have h5 : ⟪matCol R 2, matCol R 2⟫_ℝ = 1 := sub_eq_zero.mp (congrFun h 5)
    ext a b; rw [← inner_matCol_eq_transpose_mul]
    fin_cases a <;> fin_cases b <;> (conv_rhs => simp [Matrix.one_apply])
    · exact h0
    · rw [real_inner_comm]; exact h1
    · rw [real_inner_comm]; exact h2
    · exact h1
    · exact h3
    · exact h4
    · exact h2
    · rw [real_inner_comm]; exact h4
    · exact h5
  · intro h
    have hent : ∀ a b : Fin 3, ⟪matCol R a, matCol R b⟫_ℝ = if a = b then 1 else 0 := fun a b ↦ by
      rw [inner_matCol_eq_transpose_mul, h, Matrix.one_apply]
    have h00 : ⟪matCol R 0, matCol R 0⟫_ℝ - 1 = 0 := by rw [hent 0 0]; norm_num
    have h10 : ⟪matCol R 1, matCol R 0⟫_ℝ = 0 := by rw [hent 1 0]; norm_num
    have h20 : ⟪matCol R 2, matCol R 0⟫_ℝ = 0 := by rw [hent 2 0]; norm_num
    have h11 : ⟪matCol R 1, matCol R 1⟫_ℝ - 1 = 0 := by rw [hent 1 1]; norm_num
    have h12 : ⟪matCol R 1, matCol R 2⟫_ℝ = 0 := by rw [hent 1 2]; norm_num
    have h22 : ⟪matCol R 2, matCol R 2⟫_ℝ - 1 = 0 := by rw [hent 2 2]; norm_num
    rw [so3Constraint, h00, h10, h20, h11, h12, h22]; simp

/-- `so3Constraint` vanishes on every special orthogonal matrix `R ∈ SO(3)`. -/
theorem so3Constraint_eq_zero_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3Constraint R = 0 :=
  (so3Constraint_eq_zero_iff R).mpr (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1

/-- `6 × 9` Jacobian `∂h / ∂vec(R)` of `so3Constraint` in column-major order `(j, i)`. -/
def so3ConstraintJacobian (R : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 6) (Fin 3 × Fin 3) ℝ :=
  Matrix.of fun row (j, i) ↦
    match row with
    | 0 => if j = 0 then 2 * R i 0 else 0
    | 1 => if j = 0 then R i 1 else if j = 1 then R i 0 else 0
    | 2 => if j = 0 then R i 2 else if j = 2 then R i 0 else 0
    | 3 => if j = 1 then 2 * R i 1 else 0
    | 4 => if j = 1 then R i 2 else if j = 2 then R i 1 else 0
    | 5 => if j = 2 then 2 * R i 2 else 0

@[simp, grind =] theorem so3ConstraintJacobian_apply (R : Matrix (Fin 3) (Fin 3) ℝ)
    (row : Fin 6) (j i : Fin 3) :
    so3ConstraintJacobian R row (j, i) =
      match row with
      | 0 => if j = 0 then 2 * R i 0 else 0
      | 1 => if j = 0 then R i 1 else if j = 1 then R i 0 else 0
      | 2 => if j = 0 then R i 2 else if j = 2 then R i 0 else 0
      | 3 => if j = 1 then 2 * R i 1 else 0
      | 4 => if j = 1 then R i 2 else if j = 2 then R i 1 else 0
      | 5 => if j = 2 then 2 * R i 2 else 0 := rfl

/-- Full `6 × (3(M+1)+10)` constraint Jacobian `G(ξ) = [∂h/∂vec(R), 0]` (`main.tex:895`). -/
def constraintJacobian {M : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 6) (LocIdx M) ℝ :=
  Matrix.fromCols (so3ConstraintJacobian R) 0

theorem constraintJacobian_def {M : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) :
    constraintJacobian (M := M) R = Matrix.fromCols (so3ConstraintJacobian R) 0 := rfl

/-- Column-major vectorization linear map `Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 × Fin 3 → ℝ)`. -/
noncomputable def vecMatCLM :=
  LinearMap.mkContinuous
    ({ toFun := fun Δ p ↦ Δ p.2 p.1
       map_add' := fun _ _ ↦ by ext p; rfl
       map_smul' := fun _ _ ↦ by ext p; rfl } :
      Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] (Fin 3 × Fin 3 → ℝ)) 1
    fun Δ ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg Δ)]
      intro ⟨j, i⟩; exact Matrix.norm_apply_le_frobenius_norm Δ i j

@[simp, grind =] theorem vecMatCLM_apply (Δ : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 × Fin 3) :
    vecMatCLM Δ p = Δ p.2 p.1 := rfl

/-- Fréchet derivative of `so3Constraint` on `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem hasFDerivAt_so3Constraint (R : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt so3Constraint
      (((so3ConstraintJacobian R).mulVecLin.toContinuousLinearMap).comp vecMatCLM) R := by
  refine hasFDerivAt_pi'' fun row ↦ ?_
  have hInner : ∀ a b : Fin 3,
      HasFDerivAt (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ ⟪matCol X a, matCol X b⟫_ℝ)
        ((fderivInnerCLM ℝ (matCol R a, matCol R b)).comp
          ((matColCLM a).prod (matColCLM b))) R :=
    fun a b ↦ ((matColCLM a).hasFDerivAt (x := R)).inner ℝ ((matColCLM b).hasFDerivAt (x := R))
  fin_cases row
  · change HasFDerivAt (fun X ↦ ⟪matCol X 0, matCol X 0⟫_ℝ - 1) _ R
    refine ((hInner 0 0).sub_const 1).congr_fderiv ?_; ext Δ
    refine Eq.trans ?_
      (rfl : (∑ p : Fin 3 × Fin 3, so3ConstraintJacobian R 0 p * Δ p.2 p.1) = _)
    simp [fderivInnerCLM_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      EuclideanSpace.inner_eq_star_dotProduct]; ring
  · change HasFDerivAt (fun X ↦ ⟪matCol X 1, matCol X 0⟫_ℝ) _ R
    refine (hInner 1 0).congr_fderiv ?_; ext Δ
    refine Eq.trans ?_
      (rfl : (∑ p : Fin 3 × Fin 3, so3ConstraintJacobian R 1 p * Δ p.2 p.1) = _)
    simp [fderivInnerCLM_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      EuclideanSpace.inner_eq_star_dotProduct]; ring
  · change HasFDerivAt (fun X ↦ ⟪matCol X 2, matCol X 0⟫_ℝ) _ R
    refine (hInner 2 0).congr_fderiv ?_; ext Δ
    refine Eq.trans ?_
      (rfl : (∑ p : Fin 3 × Fin 3, so3ConstraintJacobian R 2 p * Δ p.2 p.1) = _)
    simp [fderivInnerCLM_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      EuclideanSpace.inner_eq_star_dotProduct]; ring
  · change HasFDerivAt (fun X ↦ ⟪matCol X 1, matCol X 1⟫_ℝ - 1) _ R
    refine ((hInner 1 1).sub_const 1).congr_fderiv ?_; ext Δ
    refine Eq.trans ?_
      (rfl : (∑ p : Fin 3 × Fin 3, so3ConstraintJacobian R 3 p * Δ p.2 p.1) = _)
    simp [fderivInnerCLM_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      EuclideanSpace.inner_eq_star_dotProduct]; ring
  · change HasFDerivAt (fun X ↦ ⟪matCol X 1, matCol X 2⟫_ℝ) _ R
    refine (hInner 1 2).congr_fderiv ?_; ext Δ
    refine Eq.trans ?_
      (rfl : (∑ p : Fin 3 × Fin 3, so3ConstraintJacobian R 4 p * Δ p.2 p.1) = _)
    simp [fderivInnerCLM_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      EuclideanSpace.inner_eq_star_dotProduct]; ring
  · change HasFDerivAt (fun X ↦ ⟪matCol X 2, matCol X 2⟫_ℝ - 1) _ R
    refine ((hInner 2 2).sub_const 1).congr_fderiv ?_; ext Δ
    refine Eq.trans ?_
      (rfl : (∑ p : Fin 3 × Fin 3, so3ConstraintJacobian R 5 p * Δ p.2 p.1) = _)
    simp [fderivInnerCLM_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      EuclideanSpace.inner_eq_star_dotProduct]; ring

/-- Fréchet derivative of `ξ ↦ so3Constraint (locR ξ)` equals `constraintJacobian (locR ξ)`. -/
theorem hasFDerivAt_so3Constraint_loc {M : ℕ} (ξ : LocIdx M → ℝ) :
    HasFDerivAt (fun η : LocIdx M → ℝ ↦ so3Constraint (locR η))
      ((constraintJacobian (locR ξ)).mulVecLin.toContinuousLinearMap) ξ := by
  have hcomp := (hasFDerivAt_so3Constraint (locR ξ)).comp ξ ((locRCLM M).hasFDerivAt (x := ξ))
  refine hcomp.congr_fderiv ?_
  ext Δ row
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    constraintJacobian, Matrix.fromCols_mulVec, Pi.add_apply, Matrix.zero_mulVec, Pi.zero_apply,
    add_zero]
  rfl

/-- Tangent-space index type `Fin 3 ⊕ (Fin 3 ⊕ (Fin M × Fin 3) ⊕ Unit)` of dimension
`3 * (M + 1) + 4` (`main.tex:884`). -/
abbrev TangentIdx (M : ℕ) : Type := Fin 3 ⊕ Fin 3 ⊕ (Fin M × Fin 3) ⊕ Unit

/-- Cardinality of `TangentIdx M` equals `3 * (M + 1) + 4`. -/
theorem card_tangentIdx (M : ℕ) : Fintype.card (TangentIdx M) = 3 * (M + 1) + 4 := by
  simp [TangentIdx, Fintype.card_sum, Fintype.card_prod]; ring

/-- Explicit equivalence `TangentIdx M ≃ Fin (3 * (M + 1) + 4)`. -/
def tangentIdxEquiv (M : ℕ) : TangentIdx M ≃ Fin (3 * (M + 1) + 4) :=
  let eIPB : (Fin M × Fin 3) ⊕ Unit ≃ Fin (M * 3 + 1) :=
    (finProdFinEquiv.sumCongr (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  let eRest : Fin 3 ⊕ ((Fin M × Fin 3) ⊕ Unit) ≃ Fin (3 + (M * 3 + 1)) :=
    ((Equiv.refl (Fin 3)).sumCongr eIPB).trans finSumFinEquiv
  (((Equiv.refl (Fin 3)).sumCongr eRest).trans finSumFinEquiv).trans
    (finCongr (show 3 + (3 + (M * 3 + 1)) = 3 * (M + 1) + 4 by ring))

/-- `9 × 3` tangent matrix `M₀` for `SO(3)` (Eq. (39), `main.tex:886-893`). -/
def M0Matrix (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3 × Fin 3) (Fin 3) ℝ :=
  Matrix.of fun (j, i) k ↦
    match j, k with
    | 0, 0 => -R i 2 | 0, 1 => 0     | 0, 2 => R i 1
    | 1, 0 => 0      | 1, 1 => -R i 2 | 1, 2 => -R i 0
    | 2, 0 => R i 0  | 2, 1 => R i 1  | 2, 2 => 0

@[simp, grind =] theorem M0Matrix_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (j i k : Fin 3) :
    M0Matrix R (j, i) k =
      match j, k with
      | 0, 0 => -R i 2 | 0, 1 => 0     | 0, 2 => R i 1
      | 1, 0 => 0      | 1, 1 => -R i 2 | 1, 2 => -R i 0
      | 2, 0 => R i 0  | 2, 1 => R i 1  | 2, 2 => 0 := rfl

/-- Orthonormal tangent-space basis `M = blkdiag((1/√2) M₀, I_{3(M+1)+1})`
(Eq. (39), `main.tex:884`). -/
noncomputable def ccrbTangentBasis {M : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (LocIdx M) (TangentIdx M) ℝ :=
  Matrix.fromBlocks ((1 / Real.sqrt 2) • M0Matrix R) 0 0 1

theorem ccrbTangentBasis_def {M : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ) :
    ccrbTangentBasis (M := M) R = Matrix.fromBlocks ((1 / Real.sqrt 2) • M0Matrix R) 0 0 1 := rfl

private lemma orth_col_dot {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (a b : Fin 3) :
    (∑ i : Fin 3, R i a * R i b) = if a = b then 1 else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR) a) b
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

private lemma orth_row_dot {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (i₁ i₂ : Fin 3) :
    (∑ k : Fin 3, R i₁ k * R i₂ k) = if i₁ = i₂ then 1 else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR) i₁) i₂
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- `M₀ᵀ * M₀ = 2 I₃` whenever `R ∈ O(3)`. -/
theorem M0Matrix_transpose_mul_self {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    (M0Matrix R)ᵀ * M0Matrix R = (2 : ℝ) • 1 := by
  have h00 := orth_col_dot hR 0 0; have h01 := orth_col_dot hR 0 1
  have h02 := orth_col_dot hR 0 2; have h10 := orth_col_dot hR 1 0
  have h11 := orth_col_dot hR 1 1; have h12 := orth_col_dot hR 1 2
  have h20 := orth_col_dot hR 2 0; have h21 := orth_col_dot hR 2 1
  have h22 := orth_col_dot hR 2 2
  simp only [Fin.sum_univ_three, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
    at h00 h01 h02 h10 h11 h12 h20 h21 h22
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three] <;> linarith

/-- Orthonormality `Mᵀ * M = I` of the CCRB tangent basis whenever `R ∈ O(3)`. -/
theorem ccrbTangentBasis_transpose_mul_self {M : ℕ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    (ccrbTangentBasis (M := M) R)ᵀ * ccrbTangentBasis (M := M) R = 1 := by
  rw [ccrbTangentBasis_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have hscale : ((1 / Real.sqrt 2) • M0Matrix R)ᵀ * ((1 / Real.sqrt 2) • M0Matrix R) = 1 := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      M0Matrix_transpose_mul_self hR, smul_smul]
    have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) * 2 = 1 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num),
        div_mul_cancel₀ _ two_ne_zero]
    rw [hsq, one_smul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.transpose_zero,
    Matrix.transpose_one, Matrix.one_mul, hscale, Matrix.fromBlocks_one]

/-- `so3ConstraintJacobian R * M₀ = 0` whenever `R ∈ O(3)`. -/
theorem so3ConstraintJacobian_mul_M0Matrix {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    so3ConstraintJacobian R * M0Matrix R = 0 := by
  have h00 := orth_col_dot hR 0 0; have h01 := orth_col_dot hR 0 1
  have h02 := orth_col_dot hR 0 2; have h10 := orth_col_dot hR 1 0
  have h11 := orth_col_dot hR 1 1; have h12 := orth_col_dot hR 1 2
  have h20 := orth_col_dot hR 2 0; have h21 := orth_col_dot hR 2 1
  have h22 := orth_col_dot hR 2 2
  simp only [Fin.sum_univ_three, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
    at h00 h01 h02 h10 h11 h12 h20 h21 h22
  ext row k
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases row <;> fin_cases k <;> simp [Fin.sum_univ_three] <;> linarith

/-- **Eqs. (38)–(39) Orthogonality**: `G(ξ) * M = 0` whenever `R ∈ O(3)` (`main.tex:895`). -/
theorem constraintJacobian_mul_ccrbTangentBasis {M : ℕ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    constraintJacobian (M := M) R * ccrbTangentBasis (M := M) R = 0 := by
  rw [constraintJacobian_def, ccrbTangentBasis_def, Matrix.fromCols_mul_fromBlocks,
    Matrix.mul_smul, so3ConstraintJacobian_mul_M0Matrix hR, smul_zero, Matrix.zero_mul,
    add_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.fromCols_zero]

private lemma M0Matrix_mul_transpose_mulVec_of_ker {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) {v : Fin 3 × Fin 3 → ℝ}
    (hv : so3ConstraintJacobian R *ᵥ v = 0) :
    M0Matrix R *ᵥ ((M0Matrix R)ᵀ *ᵥ v) = (2 : ℝ) • v := by
  have heq : ∀ row : Fin 6, (so3ConstraintJacobian R *ᵥ v) row = 0 := fun r ↦ congrFun hv r
  have e0 : R 0 0 * v (0, 0) + R 1 0 * v (0, 1) + R 2 0 * v (0, 2) = 0 := by
    have h := heq 0
    simp only [Matrix.mulVec, dotProduct, so3ConstraintJacobian_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.isValue, ite_true, ite_false, Fin.reduceEq, zero_mul, add_zero] at h
    linarith
  have e1 : R 0 1 * v (0, 0) + R 1 1 * v (0, 1) + R 2 1 * v (0, 2) +
      (R 0 0 * v (1, 0) + R 1 0 * v (1, 1) + R 2 0 * v (1, 2)) = 0 := by
    simpa [Matrix.mulVec, dotProduct, so3ConstraintJacobian_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three] using heq 1
  have e2 : R 0 2 * v (0, 0) + R 1 2 * v (0, 1) + R 2 2 * v (0, 2) +
      (R 0 0 * v (2, 0) + R 1 0 * v (2, 1) + R 2 0 * v (2, 2)) = 0 := by
    simpa [Matrix.mulVec, dotProduct, so3ConstraintJacobian_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three] using heq 2
  have e3 : R 0 1 * v (1, 0) + R 1 1 * v (1, 1) + R 2 1 * v (1, 2) = 0 := by
    have h := heq 3
    simp only [Matrix.mulVec, dotProduct, so3ConstraintJacobian_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.isValue, ite_true, ite_false, Fin.reduceEq, zero_mul, add_zero,
      zero_add] at h
    linarith
  have e4 : R 0 2 * v (1, 0) + R 1 2 * v (1, 1) + R 2 2 * v (1, 2) +
      (R 0 1 * v (2, 0) + R 1 1 * v (2, 1) + R 2 1 * v (2, 2)) = 0 := by
    simpa [Matrix.mulVec, dotProduct, so3ConstraintJacobian_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three] using heq 4
  have e5 : R 0 2 * v (2, 0) + R 1 2 * v (2, 1) + R 2 2 * v (2, 2) = 0 := by
    have h := heq 5
    simp only [Matrix.mulVec, dotProduct, so3ConstraintJacobian_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.isValue, ite_true, ite_false, Fin.reduceEq, zero_mul,
      zero_add] at h
    linarith
  have hrecon : ∀ (j i : Fin 3),
      2 * (∑ k : Fin 3, R i k * ∑ a : Fin 3, R a k * v (j, a)) = 2 * v (j, i) := fun j i ↦ by
    congr 1
    have hrow : ∀ a : Fin 3, (∑ k : Fin 3, R i k * R a k) * v (j, a) =
        if i = a then v (j, i) else 0 := fun a ↦ by
      rw [orth_row_dot hR i a]; split_ifs with hia <;> simp [hia]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    calc (∑ a : Fin 3, ∑ k : Fin 3, R i k * (R a k * v (j, a)))
        = ∑ a : Fin 3, (∑ k : Fin 3, R i k * R a k) * v (j, a) :=
            Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ a : Fin 3, (if i = a then v (j, i) else 0) :=
            Finset.sum_congr rfl fun a _ ↦ hrow a
      _ = v (j, i) := by simp
  ext ⟨j, i⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
    Pi.smul_apply, smul_eq_mul]
  fin_cases j <;> dsimp
  · rw [← hrecon 0 i]; simp only [Fin.sum_univ_three, Fin.isValue, zero_mul, add_zero, zero_add,
      neg_mul]; linear_combination -(2 * R i 0) * e0 - R i 1 * e1 - R i 2 * e2
  · rw [← hrecon 1 i]; simp only [Fin.sum_univ_three, Fin.isValue, zero_mul, add_zero, zero_add,
      neg_mul]; linear_combination -R i 0 * e1 - (2 * R i 1) * e3 - R i 2 * e4
  · rw [← hrecon 2 i]; simp only [Fin.sum_univ_three, Fin.isValue, zero_mul, add_zero, zero_add,
      neg_mul]; linear_combination -R i 0 * e2 - R i 1 * e4 - (2 * R i 2) * e5

/-- Exact subspace characterization `range M = ker G(ξ)` whenever `R ∈ O(3)`. -/
theorem constraintJacobian_mulVec_eq_zero_iff {M : ℕ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : LocIdx M → ℝ) :
    constraintJacobian R *ᵥ v = 0 ↔ ∃ u : TangentIdx M → ℝ, v = ccrbTangentBasis R *ᵥ u := by
  constructor
  · intro hv; refine ⟨(ccrbTangentBasis R)ᵀ *ᵥ v, ?_⟩
    have hv_ker : so3ConstraintJacobian R *ᵥ (v ∘ Sum.inl) = 0 := by
      simpa [constraintJacobian_def, Matrix.fromCols_mulVec, Matrix.zero_mulVec] using hv
    have hM0 := M0Matrix_mul_transpose_mulVec_of_ker hR hv_ker
    have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    rw [Matrix.mulVec_mulVec, ccrbTangentBasis_def, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero,
      zero_add, Matrix.transpose_one, Matrix.one_mul, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hsq]
    rw [Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.one_mulVec, Matrix.smul_mulVec]
    rw [← Matrix.mulVec_mulVec, hM0, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
      Sum.elim_comp_inl_inr]
  · rintro ⟨u, rfl⟩
    rw [Matrix.mulVec_mulVec, constraintJacobian_mul_ccrbTangentBasis hR, Matrix.zero_mulVec]

end SO3ConstraintsAndTangentBasis

/-! ### 5. Constrained Cramér–Rao Bound (Stoica–Ng Eq. (40)) and Error Bounds -/

section CCRBAndErrorBounds

/-- Stoica–Ng Constrained Cramér–Rao Bound covariance matrix (Eq. (40)):
`C_ξ^{CCRB} = M (Mᵀ J_ξ M)⁻¹ Mᵀ`. -/
noncomputable def ccrbMatrix {M : ℕ} (Mmat : Matrix (LocIdx M) (TangentIdx M) ℝ)
    (J_xi : Matrix (LocIdx M) (LocIdx M) ℝ) : Matrix (LocIdx M) (LocIdx M) ℝ :=
  Mmat * (Mmatᵀ * J_xi * Mmat)⁻¹ * Mmatᵀ

theorem ccrbMatrix_def {M : ℕ} (Mmat : Matrix (LocIdx M) (TangentIdx M) ℝ)
    (J_xi : Matrix (LocIdx M) (LocIdx M) ℝ) :
    ccrbMatrix Mmat J_xi = Mmat * (Mmatᵀ * J_xi * Mmat)⁻¹ * Mmatᵀ := rfl

/-- Symmetry of `ccrbMatrix Mmat J_xi` whenever `J_xi` is symmetric. -/
theorem isSymm_ccrbMatrix {M : ℕ} (Mmat : Matrix (LocIdx M) (TangentIdx M) ℝ)
    {J_xi : Matrix (LocIdx M) (LocIdx M) ℝ} (hJ : J_xi.IsSymm) :
    (ccrbMatrix Mmat J_xi).IsSymm := by
  rw [ccrbMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have hmid : ((Mmatᵀ * J_xi * Mmat)⁻¹)ᵀ = (Mmatᵀ * J_xi * Mmat)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hJ, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  rw [hmid, ← Matrix.mul_assoc]

/-- Positive semidefiniteness of `ccrbMatrix Mmat J_xi` whenever `J_xi.PosSemidef`. -/
theorem posSemidef_ccrbMatrix {M : ℕ} (Mmat : Matrix (LocIdx M) (TangentIdx M) ℝ)
    {J_xi : Matrix (LocIdx M) (LocIdx M) ℝ} (hJ : J_xi.PosSemidef) :
    (ccrbMatrix Mmat J_xi).PosSemidef := by
  have h1 : (Mmatᵀ * J_xi * Mmat).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hJ.conjTranspose_mul_mul_same Mmat
  simpa [ccrbMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    h1.inv.mul_mul_conjTranspose_same Mmat

/-- Second-moment error matrix `E[(T - ξ₀)(T - ξ₀)ᵀ]`. -/
noncomputable def mseMatrix {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → (ι → ℝ)) (ξ₀ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b ↦ ∫ x, (T x a - ξ₀ a) * (T x b - ξ₀ b) ∂μ

theorem isSymm_mseMatrix {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → (ι → ℝ)) (ξ₀ : ι → ℝ) : (mseMatrix μ T ξ₀).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, mseMatrix, Matrix.of_apply]
  exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

theorem dotProduct_mulVec_mseMatrix {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Fintype ι] {T : Ω → (ι → ℝ)}
    (hT : ∀ a : ι, MemLp (fun x ↦ T x a) 2 μ) (ξ₀ w : ι → ℝ) :
    w ⬝ᵥ (mseMatrix μ T ξ₀ *ᵥ w) = ∫ x, (w ⬝ᵥ (T x - ξ₀)) ^ 2 ∂μ := by
  have hint_prod : ∀ a b : ι, Integrable (fun x ↦ (T x a - ξ₀ a) * (T x b - ξ₀ b)) μ :=
    fun a b ↦ ((hT a).sub (memLp_const (ξ₀ a))).integrable_mul
      ((hT b).sub (memLp_const (ξ₀ b)))
  have hlin : w ⬝ᵥ (mseMatrix μ T ξ₀ *ᵥ w) =
      ∑ a : ι, ∑ b : ι, w a * w b * ∫ x, (T x a - ξ₀ a) * (T x b - ξ₀ b) ∂μ := by
    simp only [dotProduct, Matrix.mulVec, mseMatrix, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hlin]
  have hsum : (∑ a : ι, ∑ b : ι, w a * w b * ∫ x, (T x a - ξ₀ a) * (T x b - ξ₀ b) ∂μ) =
      ∑ a : ι, ∫ x, ∑ b : ι, w a * w b * ((T x a - ξ₀ a) * (T x b - ξ₀ b)) ∂μ :=
    Finset.sum_congr rfl fun a _ ↦ by
      simp_rw [← integral_const_mul]
      exact (integral_finsetSum Finset.univ fun b _ ↦ (hint_prod a b).const_mul _).symm
  rw [hsum, ← integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ (hint_prod a b).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [dotProduct, Pi.sub_apply, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma memLp_dot_sub {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Fintype ι] {T : Ω → (ι → ℝ)}
    (hT : ∀ a : ι, MemLp (fun x ↦ T x a) 2 μ) (w z : ι → ℝ) :
    MemLp (fun x ↦ w ⬝ᵥ (T x - z)) 2 μ := by
  have hsum : ∀ s : Finset ι, MemLp (fun x ↦ ∑ a ∈ s, w a * (T x a - z a)) 2 μ := by
    intro s; classical
    refine Finset.induction_on s (by simp) fun a s ha hs ↦ ?_
    simp_rw [Finset.sum_insert ha]; exact (((hT a).sub (memLp_const (z a))).const_mul (w a)).add hs
  exact hsum Finset.univ

/-- **Stoica–Ng CCRB Theorem (Eq. (40), unbiased form)** proved directly from
`InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral` and
`InformationTheory.fisherMatrix_comp_mulVecLin`. -/
theorem stoicaNg_ccrb_of_unbiased {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {M : ℕ} {S : (LocIdx M → ℝ) →L[ℝ] Lp ℝ 2 μ}
    {Mmat : Matrix (LocIdx M) (TangentIdx M) ℝ}
    (hS : (Mmatᵀ * InformationTheory.fisherMatrix S * Mmat).PosDef)
    {T : Ω → (LocIdx M → ℝ)} (hT : ∀ a : LocIdx M, MemLp (fun x ↦ T x a) 2 μ)
    {ξ₀ : LocIdx M → ℝ} (hmean : ∀ a : LocIdx M, ∫ y, T y a ∂μ = ξ₀ a)
    (hcov : ∀ (v : TangentIdx M → ℝ) (w : LocIdx M → ℝ),
      w ⬝ᵥ (Mmat *ᵥ v) = ∫ x, (w ⬝ᵥ (T x - ξ₀)) * (S (Mmat *ᵥ v)) x ∂μ)
    (w : LocIdx M → ℝ) :
    w ⬝ᵥ (ccrbMatrix Mmat (InformationTheory.fisherMatrix S) *ᵥ w) ≤
      ∫ x, (w ⬝ᵥ (T x - ξ₀)) ^ 2 ∂μ := by
  let S_tan : (TangentIdx M → ℝ) →L[ℝ] Lp ℝ 2 μ :=
    S.comp (Matrix.mulVecLin Mmat).toContinuousLinearMap
  have hfish : InformationTheory.fisherMatrix S_tan =
      Mmatᵀ * InformationTheory.fisherMatrix S * Mmat :=
    InformationTheory.fisherMatrix_comp_mulVecLin S Mmat
  have hS_tan : (InformationTheory.fisherMatrix S_tan).PosDef := hfish ▸ hS
  have hm : (fun a ↦ ∫ y, T y a ∂μ) = ξ₀ := funext hmean
  have hcov' : ∀ (v : TangentIdx M → ℝ) (w' : LocIdx M → ℝ),
      w' ⬝ᵥ (Mmat *ᵥ v) = ∫ x, (w' ⬝ᵥ (T x - fun a ↦ ∫ y, T y a ∂μ)) * (S_tan v) x ∂μ :=
    fun v w' ↦ by simpa [S_tan, hm] using hcov v w'
  have hcr := InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral hS_tan hT hcov' w
  rw [hm, hfish] at hcr; exact hcr

/-- **Stoica–Ng CCRB Theorem (Eq. (40))** for any tangent-unbiased estimator
`T : Ω → (LocIdx M → ℝ)`. -/
theorem stoicaNg_ccrb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : ℕ} {S : (LocIdx M → ℝ) →L[ℝ] Lp ℝ 2 μ}
    {Mmat : Matrix (LocIdx M) (TangentIdx M) ℝ}
    (hS : (Mmatᵀ * InformationTheory.fisherMatrix S * Mmat).PosDef)
    {T : Ω → (LocIdx M → ℝ)} (hT : ∀ a : LocIdx M, MemLp (fun x ↦ T x a) 2 μ)
    {ξ₀ : LocIdx M → ℝ}
    (hcov : ∀ (v : TangentIdx M → ℝ) (w : LocIdx M → ℝ),
      w ⬝ᵥ (Mmat *ᵥ v) = ∫ x, (w ⬝ᵥ (T x - ξ₀)) * (S (Mmat *ᵥ v)) x ∂μ)
    (w : LocIdx M → ℝ) :
    w ⬝ᵥ (ccrbMatrix Mmat (InformationTheory.fisherMatrix S) *ᵥ w) ≤
      ∫ x, (w ⬝ᵥ (T x - ξ₀)) ^ 2 ∂μ := by
  let S_tan : (TangentIdx M → ℝ) →L[ℝ] Lp ℝ 2 μ :=
    S.comp (Matrix.mulVecLin Mmat).toContinuousLinearMap
  have hfish : InformationTheory.fisherMatrix S_tan =
      Mmatᵀ * InformationTheory.fisherMatrix S * Mmat :=
    InformationTheory.fisherMatrix_comp_mulVecLin S Mmat
  have hS_tan : (InformationTheory.fisherMatrix S_tan).PosDef := hfish ▸ hS
  set v : TangentIdx M → ℝ := (InformationTheory.fisherMatrix S_tan)⁻¹ *ᵥ (Mmatᵀ *ᵥ w)
  have h_proj_lp : MemLp (fun x ↦ w ⬝ᵥ (T x - ξ₀)) 2 μ := memLp_dot_sub hT w ξ₀
  set h_w : Lp ℝ 2 μ := h_proj_lp.toLp (fun x ↦ w ⬝ᵥ (T x - ξ₀))
  have hI_unit : IsUnit (InformationTheory.fisherMatrix S_tan).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS_tan.isUnit
  have hIv : InformationTheory.fisherMatrix S_tan *ᵥ v = Mmatᵀ *ᵥ w := by
    dsimp [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hI_unit, Matrix.one_mulVec]
  have hquad_eq :
      w ⬝ᵥ (ccrbMatrix Mmat (InformationTheory.fisherMatrix S) *ᵥ w) = v ⬝ᵥ (Mmatᵀ *ᵥ w) := by
    calc w ⬝ᵥ (ccrbMatrix Mmat (InformationTheory.fisherMatrix S) *ᵥ w)
        = w ⬝ᵥ (Mmat *ᵥ v) := by
            dsimp [v, ccrbMatrix]; rw [← hfish, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (w ᵥ* Mmat) ⬝ᵥ v := Matrix.dotProduct_mulVec w Mmat v
      _ = (Mmatᵀ *ᵥ w) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = v ⬝ᵥ (Mmatᵀ *ᵥ w) := dotProduct_comm _ _
  have hnorm_Sv : ‖S_tan v‖ ^ 2 = v ⬝ᵥ (Mmatᵀ *ᵥ w) := by
    rw [← InformationTheory.dotProduct_mulVec_fisherMatrix_self, hIv]
  have hinner_eq : ⟪h_w, S_tan v⟫_ℝ = v ⬝ᵥ (Mmatᵀ *ᵥ w) := by
    have hint : ⟪h_w, S_tan v⟫_ℝ = ∫ x, (w ⬝ᵥ (T x - ξ₀)) * (S_tan v) x ∂μ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [h_proj_lp.coeFn_toLp] with x hx; rw [hx]; simp [mul_comm]
    have hcov_v : w ⬝ᵥ (Mmat *ᵥ v) = ∫ x, (w ⬝ᵥ (T x - ξ₀)) * (S_tan v) x ∂μ := hcov v w
    rw [hint, ← hcov_v, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
  have hnorm_hw : ‖h_w‖ ^ 2 = ∫ x, (w ⬝ᵥ (T x - ξ₀)) ^ 2 ∂μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using h_proj_lp.norm_toLp_sq
  have hexpand : ‖h_w - S_tan v‖ ^ 2 = ‖h_w‖ ^ 2 - 2 * ⟪h_w, S_tan v⟫_ℝ + ‖S_tan v‖ ^ 2 := by
    simpa [sq] using norm_sub_sq_real h_w (S_tan v)
  have hsub_nonneg : 0 ≤ ‖h_w - S_tan v‖ ^ 2 := sq_nonneg _
  rw [hexpand, hnorm_hw, hinner_eq, hnorm_Sv] at hsub_nonneg; linarith [hquad_eq]

/-- Matrix Loewner-order Stoica–Ng CCRB (Eq. (40), `main.tex:899`):
`C_ξ^{CCRB} ≤ E[(T - ξ₀)(T - ξ₀)ᵀ]`. -/
theorem ccrbMatrix_le_mseMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {M : ℕ} {S : (LocIdx M → ℝ) →L[ℝ] Lp ℝ 2 μ}
    {Mmat : Matrix (LocIdx M) (TangentIdx M) ℝ}
    (hS : (Mmatᵀ * InformationTheory.fisherMatrix S * Mmat).PosDef)
    {T : Ω → (LocIdx M → ℝ)} (hT : ∀ a : LocIdx M, MemLp (fun x ↦ T x a) 2 μ)
    {ξ₀ : LocIdx M → ℝ}
    (hcov : ∀ (v : TangentIdx M → ℝ) (w : LocIdx M → ℝ),
      w ⬝ᵥ (Mmat *ᵥ v) = ∫ x, (w ⬝ᵥ (T x - ξ₀)) * (S (Mmat *ᵥ v)) x ∂μ) :
    ccrbMatrix Mmat (InformationTheory.fisherMatrix S) ≤ mseMatrix μ T ξ₀ := by
  rw [Matrix.le_iff]
  have hHerm : (mseMatrix μ T ξ₀ -
      ccrbMatrix Mmat (InformationTheory.fisherMatrix S)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    exact (isSymm_mseMatrix μ T ξ₀).sub
      (isSymm_ccrbMatrix Mmat (InformationTheory.isSymm_fisherMatrix S))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun w ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, dotProduct_mulVec_mseMatrix hT ξ₀ w,
    sub_nonneg]
  exact stoicaNg_ccrb hS hT hcov w

/-- Orientation Error Bound `OEB = [tr(C_{R_UE})]^{1/2}` (`main.tex:903`). -/
noncomputable def oeb {M : ℕ} (C : Matrix (LocIdx M) (LocIdx M) ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin 3, ∑ i : Fin 3, C (Sum.inl (j, i)) (Sum.inl (j, i)))

/-- Position Error Bound `PEB = [tr(C_{p_UE})]^{1/2}` (`main.tex:903`). -/
noncomputable def peb {M : ℕ} (C : Matrix (LocIdx M) (LocIdx M) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 3, C (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)))

/-- Incidence-Point Position Error Bound `IPEB = [(∑_{m=1}^M tr(C_{p_m})) / M]^{1/2}`
(`main.tex:905`). -/
noncomputable def ipeb {M : ℕ} (C : Matrix (LocIdx M) (LocIdx M) ℝ) : ℝ :=
  Real.sqrt ((∑ m : Fin M, ∑ i : Fin 3,
    C (Sum.inr (Sum.inr (Sum.inl (m, i)))) (Sum.inr (Sum.inr (Sum.inl (m, i))))) / (M : ℝ))

/-- Synchronization Error Bound `SEB = [tr(C_b)]^{1/2}` (`main.tex:905`). -/
noncomputable def seb {M : ℕ} (C : Matrix (LocIdx M) (LocIdx M) ℝ) : ℝ :=
  Real.sqrt (C (Sum.inr (Sum.inr (Sum.inr ()))) (Sum.inr (Sum.inr (Sum.inr ()))))

theorem oeb_def {M : ℕ} (C : Matrix (LocIdx M) (LocIdx M) ℝ) :
    oeb C = Real.sqrt (∑ j : Fin 3, ∑ i : Fin 3, C (Sum.inl (j, i)) (Sum.inl (j, i))) := rfl

theorem peb_def {M : ℕ} (C : Matrix (LocIdx M) (LocIdx M) ℝ) :
    peb C = Real.sqrt (∑ i : Fin 3, C (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) := rfl

theorem ipeb_def {M : ℕ} (C : Matrix (LocIdx M) (LocIdx M) ℝ) :
    ipeb C = Real.sqrt ((∑ m : Fin M, ∑ i : Fin 3,
      C (Sum.inr (Sum.inr (Sum.inl (m, i)))) (Sum.inr (Sum.inr (Sum.inl (m, i))))) / (M : ℝ)) :=
  rfl

theorem seb_def {M : ℕ} (C : Matrix (LocIdx M) (LocIdx M) ℝ) :
    seb C = Real.sqrt (C (Sum.inr (Sum.inr (Sum.inr ()))) (Sum.inr (Sum.inr (Sum.inr ())))) := rfl

theorem oeb_nonneg {M : ℕ} (C : Matrix (LocIdx M) (LocIdx M) ℝ) : 0 ≤ oeb C := Real.sqrt_nonneg _
theorem peb_nonneg {M : ℕ} (C : Matrix (LocIdx M) (LocIdx M) ℝ) : 0 ≤ peb C := Real.sqrt_nonneg _
theorem ipeb_nonneg {M : ℕ} (C : Matrix (LocIdx M) (LocIdx M) ℝ) : 0 ≤ ipeb C := Real.sqrt_nonneg _
theorem seb_nonneg {M : ℕ} (C : Matrix (LocIdx M) (LocIdx M) ℝ) : 0 ≤ seb C := Real.sqrt_nonneg _

/-- Frobenius norm identity `‖R - R̂‖_F² = ‖vec(R) - vec(R̂)‖₂²` (`main.tex:908`). -/
theorem frobenius_norm_sq_locR_sub {M : ℕ} (ξ₁ ξ₂ : LocIdx M → ℝ) :
    ‖locR ξ₁ - locR ξ₂‖ ^ 2 =
      ∑ j : Fin 3, ∑ i : Fin 3, (ξ₁ (Sum.inl (j, i)) - ξ₂ (Sum.inl (j, i))) ^ 2 := by
  have hF : ‖locR ξ₁ - locR ξ₂‖ =
      Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, (locR ξ₁ i j - locR ξ₂ i j) ^ 2) := by
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_two, Matrix.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hF, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_comm]
  rfl

private lemma diag_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ} {C : Matrix (LocIdx M) (LocIdx M) ℝ}
    {T : Ω → (LocIdx M → ℝ)} {ξ₀ : LocIdx M → ℝ}
    (hC : ∀ w : LocIdx M → ℝ, w ⬝ᵥ (C *ᵥ w) ≤ ∫ x, (w ⬝ᵥ (T x - ξ₀)) ^ 2 ∂μ)
    (a : LocIdx M) :
    C a a ≤ ∫ x, (T x a - ξ₀ a) ^ 2 ∂μ := by
  have h := hC (Pi.single a 1)
  have hL : (Pi.single a (1 : ℝ)) ⬝ᵥ (C *ᵥ Pi.single a 1) = C a a := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hR : (fun x ↦ ((Pi.single a (1 : ℝ)) ⬝ᵥ (T x - ξ₀)) ^ 2) =
      fun x ↦ (T x a - ξ₀ a) ^ 2 := by
    ext x; simp [dotProduct, Pi.single_apply]
  rwa [hL, hR] at h

private lemma sq_sqrt_le_of_nonneg_rhs {a b : ℝ} (hab : a ≤ b) (hb : 0 ≤ b) :
    Real.sqrt a ^ 2 ≤ b := by
  by_cases ha : 0 ≤ a
  · rwa [Real.sq_sqrt ha]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ha), zero_pow two_ne_zero]; exact hb

/-- **OEB RMSE lower bound**: `OEB² ≤ E[‖R_UE - R̂_UE‖_F²]` (`main.tex:903, 908`). -/
theorem oeb_sq_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : ℕ} {S : (LocIdx M → ℝ) →L[ℝ] Lp ℝ 2 μ}
    {Mmat : Matrix (LocIdx M) (TangentIdx M) ℝ}
    (hS : (Mmatᵀ * InformationTheory.fisherMatrix S * Mmat).PosDef)
    {T : Ω → (LocIdx M → ℝ)} (hT : ∀ a : LocIdx M, MemLp (fun x ↦ T x a) 2 μ)
    {ξ₀ : LocIdx M → ℝ}
    (hcov : ∀ (v : TangentIdx M → ℝ) (w : LocIdx M → ℝ),
      w ⬝ᵥ (Mmat *ᵥ v) = ∫ x, (w ⬝ᵥ (T x - ξ₀)) * (S (Mmat *ᵥ v)) x ∂μ) :
    oeb (ccrbMatrix Mmat (InformationTheory.fisherMatrix S)) ^ 2 ≤
      ∫ x, ‖locR (T x) - locR ξ₀‖ ^ 2 ∂μ := by
  let C := ccrbMatrix Mmat (InformationTheory.fisherMatrix S)
  have hC := stoicaNg_ccrb hS hT hcov
  have hint : ∀ a : LocIdx M, Integrable (fun x ↦ (T x a - ξ₀ a) ^ 2) μ := fun a ↦
    ((hT a).sub (memLp_const (ξ₀ a))).integrable_sq
  have hsum : (∑ j : Fin 3, ∑ i : Fin 3, C (Sum.inl (j, i)) (Sum.inl (j, i))) ≤
      ∫ x, ‖locR (T x) - locR ξ₀‖ ^ 2 ∂μ := by
    calc (∑ j : Fin 3, ∑ i : Fin 3, C (Sum.inl (j, i)) (Sum.inl (j, i)))
        ≤ ∑ j : Fin 3, ∑ i : Fin 3, ∫ x, (T x (Sum.inl (j, i)) - ξ₀ (Sum.inl (j, i))) ^ 2 ∂μ :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
              diag_le_integral_sq hC (Sum.inl (j, i))
      _ = ∑ j : Fin 3, ∫ x, ∑ i : Fin 3, (T x (Sum.inl (j, i)) - ξ₀ (Sum.inl (j, i))) ^ 2 ∂μ :=
            Finset.sum_congr rfl fun j _ ↦
              (integral_finsetSum Finset.univ fun i _ ↦ hint (Sum.inl (j, i))).symm
      _ = ∫ x, ∑ j : Fin 3, ∑ i : Fin 3, (T x (Sum.inl (j, i)) - ξ₀ (Sum.inl (j, i))) ^ 2 ∂μ :=
            (integral_finsetSum Finset.univ fun j _ ↦
              integrable_finsetSum Finset.univ fun i _ ↦ hint (Sum.inl (j, i))).symm
      _ = ∫ x, ‖locR (T x) - locR ξ₀‖ ^ 2 ∂μ :=
            integral_congr_ae (ae_of_all _ fun x ↦ (frobenius_norm_sq_locR_sub (T x) ξ₀).symm)
  exact sq_sqrt_le_of_nonneg_rhs hsum (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **PEB RMSE lower bound**: `PEB² ≤ E[‖p_UE - p̂_UE‖²]` (`main.tex:903`). -/
theorem peb_sq_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : ℕ} {S : (LocIdx M → ℝ) →L[ℝ] Lp ℝ 2 μ}
    {Mmat : Matrix (LocIdx M) (TangentIdx M) ℝ}
    (hS : (Mmatᵀ * InformationTheory.fisherMatrix S * Mmat).PosDef)
    {T : Ω → (LocIdx M → ℝ)} (hT : ∀ a : LocIdx M, MemLp (fun x ↦ T x a) 2 μ)
    {ξ₀ : LocIdx M → ℝ}
    (hcov : ∀ (v : TangentIdx M → ℝ) (w : LocIdx M → ℝ),
      w ⬝ᵥ (Mmat *ᵥ v) = ∫ x, (w ⬝ᵥ (T x - ξ₀)) * (S (Mmat *ᵥ v)) x ∂μ) :
    peb (ccrbMatrix Mmat (InformationTheory.fisherMatrix S)) ^ 2 ≤
      ∫ x, ‖locPUE (T x) - locPUE ξ₀‖ ^ 2 ∂μ := by
  let C := ccrbMatrix Mmat (InformationTheory.fisherMatrix S)
  have hC := stoicaNg_ccrb hS hT hcov
  have hint : ∀ i : Fin 3,
      Integrable (fun x ↦ (T x (Sum.inr (Sum.inl i)) - ξ₀ (Sum.inr (Sum.inl i))) ^ 2) μ :=
    fun i ↦ ((hT _).sub (memLp_const _)).integrable_sq
  have hsum : (∑ i : Fin 3, C (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) ≤
      ∫ x, ‖locPUE (T x) - locPUE ξ₀‖ ^ 2 ∂μ := by
    calc (∑ i : Fin 3, C (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)))
        ≤ ∑ i : Fin 3, ∫ x, (T x (Sum.inr (Sum.inl i)) - ξ₀ (Sum.inr (Sum.inl i))) ^ 2 ∂μ :=
            Finset.sum_le_sum fun i _ ↦ diag_le_integral_sq hC _
      _ = ∫ x, ∑ i : Fin 3, (T x (Sum.inr (Sum.inl i)) - ξ₀ (Sum.inr (Sum.inl i))) ^ 2 ∂μ :=
            (integral_finsetSum Finset.univ fun i _ ↦ hint i).symm
      _ = ∫ x, ‖locPUE (T x) - locPUE ξ₀‖ ^ 2 ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  exact sq_sqrt_le_of_nonneg_rhs hsum (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **IPEB scaled RMSE lower bound**: `M * IPEB² ≤ E[∑ m, ‖p_m - p̂_m‖²]` for all `M : ℕ`. -/
theorem mul_ipeb_sq_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {M : ℕ} {S : (LocIdx M → ℝ) →L[ℝ] Lp ℝ 2 μ}
    {Mmat : Matrix (LocIdx M) (TangentIdx M) ℝ}
    (hS : (Mmatᵀ * InformationTheory.fisherMatrix S * Mmat).PosDef)
    {T : Ω → (LocIdx M → ℝ)} (hT : ∀ a : LocIdx M, MemLp (fun x ↦ T x a) 2 μ)
    {ξ₀ : LocIdx M → ℝ}
    (hcov : ∀ (v : TangentIdx M → ℝ) (w : LocIdx M → ℝ),
      w ⬝ᵥ (Mmat *ᵥ v) = ∫ x, (w ⬝ᵥ (T x - ξ₀)) * (S (Mmat *ᵥ v)) x ∂μ) :
    (M : ℝ) * ipeb (ccrbMatrix Mmat (InformationTheory.fisherMatrix S)) ^ 2 ≤
      ∫ x, ∑ m : Fin M, ‖locPIP (T x) m - locPIP ξ₀ m‖ ^ 2 ∂μ := by
  by_cases hM : M = 0
  · subst hM; simp [ipeb]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
  let C := ccrbMatrix Mmat (InformationTheory.fisherMatrix S)
  have hC := stoicaNg_ccrb hS hT hcov
  have hint : ∀ m : Fin M, ∀ i : Fin 3, Integrable
      (fun x ↦ (T x (Sum.inr (Sum.inr (Sum.inl (m, i)))) -
        ξ₀ (Sum.inr (Sum.inr (Sum.inl (m, i))))) ^ 2) μ :=
    fun m i ↦ ((hT _).sub (memLp_const _)).integrable_sq
  have hsum :
      (∑ m : Fin M, ∑ i : Fin 3,
        C (Sum.inr (Sum.inr (Sum.inl (m, i)))) (Sum.inr (Sum.inr (Sum.inl (m, i))))) ≤
        ∫ x, ∑ m : Fin M, ‖locPIP (T x) m - locPIP ξ₀ m‖ ^ 2 ∂μ := by
    calc (∑ m : Fin M, ∑ i : Fin 3,
            C (Sum.inr (Sum.inr (Sum.inl (m, i)))) (Sum.inr (Sum.inr (Sum.inl (m, i)))))
        ≤ ∑ m : Fin M, ∑ i : Fin 3, ∫ x, (T x (Sum.inr (Sum.inr (Sum.inl (m, i)))) -
            ξ₀ (Sum.inr (Sum.inr (Sum.inl (m, i))))) ^ 2 ∂μ :=
            Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun i _ ↦ diag_le_integral_sq hC _
      _ = ∑ m : Fin M, ∫ x, ∑ i : Fin 3, (T x (Sum.inr (Sum.inr (Sum.inl (m, i)))) -
            ξ₀ (Sum.inr (Sum.inr (Sum.inl (m, i))))) ^ 2 ∂μ :=
            Finset.sum_congr rfl fun m _ ↦
              (integral_finsetSum Finset.univ fun i _ ↦ hint m i).symm
      _ = ∫ x, ∑ m : Fin M, ∑ i : Fin 3, (T x (Sum.inr (Sum.inr (Sum.inl (m, i)))) -
            ξ₀ (Sum.inr (Sum.inr (Sum.inl (m, i))))) ^ 2 ∂μ :=
            (integral_finsetSum Finset.univ fun m _ ↦
              integrable_finsetSum Finset.univ fun i _ ↦ hint m i).symm
      _ = ∫ x, ∑ m : Fin M, ‖locPIP (T x) m - locPIP ξ₀ m‖ ^ 2 ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ Finset.sum_congr rfl fun m _ ↦ ?_)
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hrhs : 0 ≤ ∫ x, ∑ m : Fin M, ‖locPIP (T x) m - locPIP ξ₀ m‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (le_div_iff₀' hMpos).mp (sq_sqrt_le_of_nonneg_rhs
    (div_le_div_of_nonneg_right hsum hMpos.le) (div_nonneg hrhs hMpos.le))

/-- **IPEB RMSE lower bound** (`M ≠ 0`): `IPEB² ≤ E[(1/M) ∑ ‖p_m - p̂_m‖²]` (`main.tex:905`). -/
theorem ipeb_sq_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : ℕ} (hM : M ≠ 0) {S : (LocIdx M → ℝ) →L[ℝ] Lp ℝ 2 μ}
    {Mmat : Matrix (LocIdx M) (TangentIdx M) ℝ}
    (hS : (Mmatᵀ * InformationTheory.fisherMatrix S * Mmat).PosDef)
    {T : Ω → (LocIdx M → ℝ)} (hT : ∀ a : LocIdx M, MemLp (fun x ↦ T x a) 2 μ)
    {ξ₀ : LocIdx M → ℝ}
    (hcov : ∀ (v : TangentIdx M → ℝ) (w : LocIdx M → ℝ),
      w ⬝ᵥ (Mmat *ᵥ v) = ∫ x, (w ⬝ᵥ (T x - ξ₀)) * (S (Mmat *ᵥ v)) x ∂μ) :
    ipeb (ccrbMatrix Mmat (InformationTheory.fisherMatrix S)) ^ 2 ≤
      ∫ x, (∑ m : Fin M, ‖locPIP (T x) m - locPIP ξ₀ m‖ ^ 2) / (M : ℝ) ∂μ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
  rw [integral_div]
  exact (le_div_iff₀' hMpos).mpr (mul_ipeb_sq_le_integral hS hT hcov)

/-- **SEB RMSE lower bound**: `SEB² ≤ E[(b - b̂)²]` (`main.tex:905, 908`). -/
theorem seb_sq_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : ℕ} {S : (LocIdx M → ℝ) →L[ℝ] Lp ℝ 2 μ}
    {Mmat : Matrix (LocIdx M) (TangentIdx M) ℝ}
    (hS : (Mmatᵀ * InformationTheory.fisherMatrix S * Mmat).PosDef)
    {T : Ω → (LocIdx M → ℝ)} (hT : ∀ a : LocIdx M, MemLp (fun x ↦ T x a) 2 μ)
    {ξ₀ : LocIdx M → ℝ}
    (hcov : ∀ (v : TangentIdx M → ℝ) (w : LocIdx M → ℝ),
      w ⬝ᵥ (Mmat *ᵥ v) = ∫ x, (w ⬝ᵥ (T x - ξ₀)) * (S (Mmat *ᵥ v)) x ∂μ) :
    seb (ccrbMatrix Mmat (InformationTheory.fisherMatrix S)) ^ 2 ≤
      ∫ x, (locB (T x) - locB ξ₀) ^ 2 ∂μ := by
  have hdiag := diag_le_integral_sq (stoicaNg_ccrb hS hT hcov) (Sum.inr (Sum.inr (Sum.inr ())))
  exact sq_sqrt_le_of_nonneg_rhs hdiag (integral_nonneg fun _ ↦ sq_nonneg _)

end CCRBAndErrorBounds

end Papers.arxiv_2204_05189
