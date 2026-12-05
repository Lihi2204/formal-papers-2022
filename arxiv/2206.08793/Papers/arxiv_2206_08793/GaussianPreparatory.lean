module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Youssef Diouane, Selime Gürol, Alexandre Scotto Di Perrotolo, Xavier Vasseur,
"A general error analysis for randomized low-rank approximation methods",
arXiv:2206.08793 (2022-06-17 source), https://arxiv.org/abs/2206.08793v1.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2206_08793.Defs
public import TauCeti.Probability.Distributions.MatrixNormal.Basic

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import PaperLib.Probability.RandomMatrix.WishartSpectralTail
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.Matrix
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.MatrixNormal.Rank
import TauCeti.Probability.Distributions.MatrixNormal.Transforms
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Congruence
import TauCeti.Probability.Distributions.Wishart.Inverse.Basic
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Gaussian Matrix Preparatory Lemmas and Conditional Laws

Formalizes the stochastic preparatory theory of Section `\label{sec:2:sub:2:sub:1}` of Diouane,
Gürol, Scotto di Perrotolo, and Vasseur (`arXiv:2206.08793v1`), together with almost-sure full-rank
guarantees and Halko–Martinsson–Tropp Proposition 10.2 for all `1 ≤ k < p`.

## Main declarations

* `Papers.arxiv_2206_08793.ae_rank_matrixNormalMeasure_of_posSemidef`,
  `Papers.arxiv_2206_08793.ae_rank_sub_matrixNormalMeasure_of_posSemidef`, and
  `Papers.arxiv_2206_08793.ae_rank_svdLeftTop_mul_sub`: almost-sure full column rank of `Z` and
  `Z - Zhat` (when `p ≤ rank CovZ`) and full row rank of `Ω_k = U_kᵀ (Z - Zhat)` (when `Cov_k`
  is invertible).
* `Papers.arxiv_2206_08793.hasLaw_svdBlocks_sub_matrixNormalMeasure`,
  `Papers.arxiv_2206_08793.lemma_3`, and
  `Papers.arxiv_2206_08793.lemma_3_remark_cov_eq_mul_transpose`: orthogonal regression residual
  independence, regular conditional distribution
  `Ω_⊥ | Ω_k ~ N(Cov_{⊥,k} Cov_k⁻¹ Ω_k, Cov(Ω_⊥ | Ω_k))`, and the `CovZ = A Aᵀ` independence
  simplification.
* `Papers.arxiv_2206_08793.integral_spectralNorm_pinv_stdGaussianMatrix_le`:
  Halko–Martinsson–Tropp Prop. 10.2 `𝔼[‖G†‖₂] ≤ e √p / (p - k)` for `1 ≤ k < p` via
  Chen–Dongarra's Wishart smallest-eigenvalue lower tail and layer-cake integration.
* `Papers.arxiv_2206_08793.lemma_4_rect` and `Papers.arxiv_2206_08793.lemma_4`: non-standard
  Gaussian product expectation bounds in spectral norm and squared Frobenius norm.
* `Papers.arxiv_2206_08793.lemma_5_rect`, `Papers.arxiv_2206_08793.lemma_5_repaired`, and
  `Papers.arxiv_2206_08793.lemma_5_frob_first_moment`: centered Gaussian pseudoinverse product
  moments `𝔼[‖M† N‖_F²] = ‖(Nᵀ Cov(M)⁻¹ N)^{1/2}‖_F² / (p - k - 1)` and
  `𝔼[‖M† N‖₂] ≤ (e √p / (p - k)) √‖Nᵀ Cov(M)⁻¹ N‖₂`.
* `Papers.arxiv_2206_08793.lemma_6`: conditional expectation bounds
  `𝔼[‖T_k N‖₂] ≤ c_2^{tot}(CovZ, N)` and `𝔼[‖T_k N‖_F²] = c_F^{tot}(CovZ, N)`.

## Source correspondence

* `main.tex`, Section `\label{sec:2:sub:2:sub:1}`:
  `\label{lem:3}`, Remark after `\label{lem:3}`, `\label{lem:5}` (repaired), and
  `\label{lem:6}`.

## Formalization Notes

* `\label{lem:5}` (`main.tex:524, 535`) omits the square on `‖(Nᵀ Cov(M)⁻¹ N)^{1/2}‖_F` in the
  Frobenius expectation identity; `lemma_5_repaired` proves the sharp identity with `^ 2` (and for
  all `k ≥ 1`, `p > k + 1`). See `README.md#formalization-notes` and `Errata.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Kronecker MatrixOrder

namespace Papers.arxiv_2206_08793

/-- Finite/countable matrices over a standard Borel space form a standard Borel space. -/
scoped instance instStandardBorelSpaceMatrix {m n α : Type*} [Countable m] [Countable n]
    [MeasurableSpace α] [StandardBorelSpace α] : StandardBorelSpace (Matrix m n α) :=
  inferInstanceAs <| StandardBorelSpace (m → n → α)

/-! ### 1. Matrix-Normal Algebra and Almost-Sure Full Rank -/

section RankAndTransforms

private lemma measurable_matrix_add {α : Type*} [MeasurableSpace α] {m n : Type*}
    {f g : α → Matrix m n ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x + g x := by
  rw [Matrix.measurable_iff]; intro i j
  exact (Matrix.measurable_apply.comp hf).add (Matrix.measurable_apply.comp hg)

private lemma measurable_matrix_sub {α : Type*} [MeasurableSpace α] {m n : Type*}
    {f g : α → Matrix m n ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x - g x := by
  rw [Matrix.measurable_iff]; intro i j
  exact (Matrix.measurable_apply.comp hf).sub (Matrix.measurable_apply.comp hg)

private lemma measurable_matrix_const_mul {l : Type*} {m n : ℕ}
    (M : Matrix l (Fin m) ℝ) :
    Measurable fun X : Matrix (Fin m) (Fin n) ℝ ↦ M * X := by
  rw [Matrix.measurable_iff]; intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun a _ ↦ measurable_const.mul Matrix.measurable_apply

private lemma measurable_matrix_mul_sub {l : Type*} {m n : ℕ}
    (M : Matrix l (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) :
    Measurable fun X : Matrix (Fin m) (Fin n) ℝ ↦ M * (X - C) :=
  (measurable_matrix_const_mul M).comp (measurable_matrix_sub measurable_id measurable_const)

private lemma cfcSqrt_transpose_eq {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  have hH : (CFC.sqrt M).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hH.eq

private lemma cfcSqrt_mul_self_of_posSemidef {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosSemidef) : CFC.sqrt M * CFC.sqrt M = M :=
  CFC.sqrt_mul_sqrt_self M hM.nonneg

private lemma frobNorm_sq_cfcSqrt_eq_trace {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosSemidef) : frobNorm (CFC.sqrt M) ^ 2 = M.trace := by
  rw [frobNorm_sq_eq_trace_mul_transpose, cfcSqrt_transpose_eq,
    cfcSqrt_mul_self_of_posSemidef hM]

private lemma spectralNorm_cfcSqrt_eq_sqrt {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosSemidef) :
    Matrix.spectralNorm (CFC.sqrt M) = Real.sqrt (Matrix.spectralNorm M) := by
  have hsq : Matrix.spectralNorm (CFC.sqrt M) ^ 2 = Matrix.spectralNorm M := by
    rw [← Matrix.spectralNorm_mul_transpose_self, cfcSqrt_transpose_eq,
      cfcSqrt_mul_self_of_posSemidef hM]
  rw [← hsq, Real.sqrt_sq (Matrix.spectralNorm_nonneg _)]

private lemma map_sub_const_matrixNormalMeasure {n p : ℕ} (Zhat : Matrix (Fin n) (Fin p) ℝ)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef) :
    (matrixNormalMeasure Zhat CovZ 1).map (fun Z ↦ Z - Zhat) =
      matrixNormalMeasure 0 CovZ 1 := by
  have hfn : (fun Z : Matrix (Fin n) (Fin p) ℝ ↦ Z - Zhat) =
      fun Z ↦ (1 : Matrix (Fin n) (Fin n) ℝ) * Z * (1 : Matrix (Fin p) (Fin p) ℝ) + (-Zhat) := by
    funext Z; simp [sub_eq_add_neg]
  rw [hfn, map_mul_mul_add_matrixNormalMeasure Zhat hCov Matrix.PosSemidef.one 1 1 (-Zhat)]
  simp

private lemma map_const_mul_matrixNormalMeasure {l : Type*} [Fintype l] [DecidableEq l]
    {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (L : Matrix l (Fin n) ℝ) :
    (matrixNormalMeasure M CovZ 1).map (fun Z ↦ L * Z) =
      matrixNormalMeasure (L * M) (L * CovZ * Lᵀ) 1 := by
  have hfn : (fun Z : Matrix (Fin n) (Fin p) ℝ ↦ L * Z) =
      fun Z ↦ L * Z * (1 : Matrix (Fin p) (Fin p) ℝ) + 0 := by
    funext Z; simp
  rw [hfn, map_mul_mul_add_matrixNormalMeasure M hCov Matrix.PosSemidef.one L 1 0]
  simp

private lemma map_const_mul_sub_matrixNormalMeasure {l : Type*} [Fintype l] [DecidableEq l]
    {n p : ℕ} (Zhat : Matrix (Fin n) (Fin p) ℝ)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (L : Matrix l (Fin n) ℝ) :
    (matrixNormalMeasure Zhat CovZ 1).map (fun Z ↦ L * (Z - Zhat)) =
      matrixNormalMeasure 0 (L * CovZ * Lᵀ) 1 := by
  have hcomp : (fun Z : Matrix (Fin n) (Fin p) ℝ ↦ L * (Z - Zhat)) =
      (fun W : Matrix (Fin n) (Fin p) ℝ ↦ L * W) ∘ (fun Z : Matrix (Fin n) (Fin p) ℝ ↦ Z - Zhat) :=
    rfl
  have hm_sub : Measurable (fun Z : Matrix (Fin n) (Fin p) ℝ ↦ Z - Zhat) :=
    measurable_matrix_sub measurable_id measurable_const
  rw [hcomp, ← Measure.map_map (measurable_matrix_const_mul L) hm_sub,
    map_sub_const_matrixNormalMeasure Zhat hCov,
    map_const_mul_matrixNormalMeasure 0 hCov L, Matrix.mul_zero]

private lemma map_sqrt_stdGaussianMatrix {n p : ℕ} (Mhat : Matrix (Fin n) (Fin p) ℝ)
    {CovM : Matrix (Fin n) (Fin n) ℝ} (hCov : CovM.PosSemidef) :
    (stdGaussianMatrix n p).map (fun G ↦ Mhat + CFC.sqrt CovM * G) =
      matrixNormalMeasure Mhat CovM 1 := by
  have hfn : (fun G : Matrix (Fin n) (Fin p) ℝ ↦ Mhat + CFC.sqrt CovM * G) =
      fun G ↦ CFC.sqrt CovM * G * (1 : Matrix (Fin p) (Fin p) ℝ) + Mhat := by
    funext G; simp [add_comm]
  rw [stdGaussianMatrix_def, hfn,
    map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one
      (CFC.sqrt CovM) 1 Mhat]
  simp [cfcSqrt_transpose_eq, cfcSqrt_mul_self_of_posSemidef hCov]

/-- If `CovZ.PosSemidef` and `p ≤ CovZ.rank`, a Gaussian matrix `Z ~ N(Zhat, CovZ)` has full
column rank `p` almost surely. -/
theorem ae_rank_matrixNormalMeasure_of_posSemidef {n p : ℕ} (Zhat : Matrix (Fin n) (Fin p) ℝ)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef) (hp : p ≤ CovZ.rank) :
    ∀ᵐ Z ∂matrixNormalMeasure Zhat CovZ 1, Z.rank = p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · refine ae_of_all _ fun Z ↦ ?_
    exact Nat.eq_zero_of_le_zero (by simpa using Z.rank_le_card_width)
  · have hr_pos : 0 < CovZ.rank := lt_of_lt_of_le hp_pos hp
    obtain ⟨Q_r, Λ_r, hQ_orth, hΛ_ge, hCov_eq⟩ := exists_thin_eig_posSemidef hCov
    have hlam_pos : 0 < covMinNonzeroEig CovZ hCov := covMinNonzeroEig_pos hCov hr_pos
    have hΛ_pos : ∀ j, 0 < Λ_r j := fun j ↦ lt_of_lt_of_le hlam_pos (hΛ_ge j)
    have hΛ_pd : (Matrix.diagonal Λ_r).PosDef := Matrix.PosDef.diagonal hΛ_pos
    have hQ_gram : Q_rᵀ * Q_r = 1 := Matrix.isOrthonormalCols_iff.mp hQ_orth
    have hproj_cov : Q_rᵀ * CovZ * Q_r = Matrix.diagonal Λ_r := by
      have h1 := congrArg (fun M ↦ Q_rᵀ * M * Q_r) hCov_eq
      calc Q_rᵀ * CovZ * Q_r
          = Q_rᵀ * (Q_r * Matrix.diagonal Λ_r * Q_rᵀ) * Q_r := h1
        _ = (Q_rᵀ * Q_r) * Matrix.diagonal Λ_r * (Q_rᵀ * Q_r) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal Λ_r := by rw [hQ_gram, Matrix.one_mul, Matrix.mul_one]
    have hmap : (matrixNormalMeasure Zhat CovZ 1).map (fun Z ↦ Q_rᵀ * Z) =
        matrixNormalMeasure (Q_rᵀ * Zhat) (Matrix.diagonal Λ_r) 1 := by
      rw [map_const_mul_matrixNormalMeasure Zhat hCov Q_rᵀ, Matrix.transpose_transpose, hproj_cov]
    have hae_max : ∀ᵐ Y ∂matrixNormalMeasure (Q_rᵀ * Zhat) (Matrix.diagonal Λ_r) 1,
        Y.rank = min CovZ.rank p := by
      simpa only [Fintype.card_fin] using
        ae_rank_eq_min_matrixNormalMeasure_of_posDef (n := Fin p) (Q_rᵀ * Zhat) hΛ_pd
          Matrix.PosDef.one
    rw [← hmap, min_eq_right hp] at hae_max
    have hmeas : Measurable (fun Z : Matrix (Fin n) (Fin p) ℝ ↦ Q_rᵀ * Z) :=
      measurable_matrix_const_mul Q_rᵀ
    have hae_Q := (ae_map_iff hmeas.aemeasurable (Matrix.measurableSet_setOfPred_rank_eq p)).mp
      hae_max
    filter_upwards [hae_Q] with Z hZ
    have hle1 : (Q_rᵀ * Z).rank ≤ Z.rank := Matrix.rank_mul_le_right Q_rᵀ Z
    have hle2 : Z.rank ≤ p := by simpa only [Fintype.card_fin] using Z.rank_le_card_width
    omega

/-- If `CovZ.PosSemidef` and `p ≤ CovZ.rank`, then `Z - Zhat` has full column rank `p` a.s. under
`Z ~ N(Zhat, CovZ)`. -/
theorem ae_rank_sub_matrixNormalMeasure_of_posSemidef {n p : ℕ} (Zhat : Matrix (Fin n) (Fin p) ℝ)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef) (hp : p ≤ CovZ.rank) :
    ∀ᵐ Z ∂matrixNormalMeasure Zhat CovZ 1, (Z - Zhat).rank = p := by
  have hae := ae_rank_matrixNormalMeasure_of_posSemidef (0 : Matrix (Fin n) (Fin p) ℝ) hCov hp
  rw [← map_sub_const_matrixNormalMeasure Zhat hCov] at hae
  exact (ae_map_iff (measurable_matrix_sub measurable_id measurable_const).aemeasurable
    (Matrix.measurableSet_setOfPred_rank_eq p)).mp hae

/-- If `CovZ.PosSemidef`, `projCovTop` is invertible, and `k ≤ p`, then
`Ω_k = U_kᵀ * (Z - Zhat)` has full row rank `k` almost surely under `Z ~ N(Zhat, CovZ)`. -/
theorem ae_rank_svdLeftTop_mul_sub {n m p k : ℕ} (D : FullSVD n m) (hkn : k ≤ n)
    (Zhat : Matrix (Fin n) (Fin p) ℝ) {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hunit : IsUnit (projCovTop D k hkn CovZ)) (hkp : k ≤ p) :
    ∀ᵐ Z ∂matrixNormalMeasure Zhat CovZ 1,
      ((svdLeftTop D k hkn)ᵀ * (Z - Zhat)).rank = k := by
  have hpd := posDef_projCovTop D k hkn hCov hunit
  have hmap : (matrixNormalMeasure Zhat CovZ 1).map
      (fun Z ↦ (svdLeftTop D k hkn)ᵀ * (Z - Zhat)) =
      matrixNormalMeasure 0 (projCovTop D k hkn CovZ) 1 := by
    rw [map_const_mul_sub_matrixNormalMeasure Zhat hCov, Matrix.transpose_transpose, projCovTop_def]
  have hae : ∀ᵐ Ω_k ∂matrixNormalMeasure (0 : Matrix (Fin k) (Fin p) ℝ)
      (projCovTop D k hkn CovZ) 1, Ω_k.rank = min k p := by
    simpa only [Fintype.card_fin] using
      ae_rank_eq_min_matrixNormalMeasure_of_posDef (n := Fin p) 0 hpd Matrix.PosDef.one
  rw [← hmap, min_eq_left hkp] at hae
  exact (ae_map_iff (measurable_matrix_mul_sub (svdLeftTop D k hkn)ᵀ Zhat).aemeasurable
    (Matrix.measurableSet_setOfPred_rank_eq k)).mp hae

end RankAndTransforms

/-! ### 2. Lemma 3: Joint Block Regression & Conditional Gaussian Law -/

section Lemma3

private lemma block_cov_mul_svd {n m k : ℕ} (D : FullSVD n m) (hkn : k ≤ n)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hunit : IsUnit (projCovTop D k hkn CovZ)) :
    let U_k := svdLeftTop D k hkn
    let U_perp := svdLeftBot D k hkn
    let K := projCovCross D k hkn CovZ * (projCovTop D k hkn CovZ)⁻¹
    let M : Matrix (Fin k ⊕ Fin (n - k)) (Fin n) ℝ := Matrix.fromRows U_kᵀ (U_perpᵀ - K * U_kᵀ)
    M * CovZ * Mᵀ =
      Matrix.fromBlocks (projCovTop D k hkn CovZ) 0 0 (condCov D k hkn CovZ) := by
  intro U_k U_perp K M
  have hpd := posDef_projCovTop D k hkn hCov hunit
  have hdet : IsUnit (projCovTop D k hkn CovZ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hK_symm : (projCovTop D k hkn CovZ)ᵀ = projCovTop D k hkn CovZ :=
    hpd.isHermitian.isSymm.eq
  have hinv_symm : ((projCovTop D k hkn CovZ)⁻¹)ᵀ = (projCovTop D k hkn CovZ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hK_symm]
  have hK_mul : projCovTop D k hkn CovZ * (projCovTop D k hkn CovZ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hmul_K : (projCovTop D k hkn CovZ)⁻¹ * projCovTop D k hkn CovZ = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have hcross_tr : U_kᵀ * CovZ * U_perp = (projCovCross D k hkn CovZ)ᵀ := by
    rw [projCovCross_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hCov.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hKT : Kᵀ = (projCovTop D k hkn CovZ)⁻¹ * (projCovCross D k hkn CovZ)ᵀ := by
    rw [Matrix.transpose_mul, hinv_symm]
  have h12 : U_kᵀ * CovZ * (U_perp - U_k * Kᵀ) = 0 := by
    calc U_kᵀ * CovZ * (U_perp - U_k * Kᵀ)
        = U_kᵀ * CovZ * U_perp - (U_kᵀ * CovZ * U_k) * Kᵀ := by
            rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      _ = (projCovCross D k hkn CovZ)ᵀ -
            (projCovTop D k hkn CovZ * (projCovTop D k hkn CovZ)⁻¹) *
              (projCovCross D k hkn CovZ)ᵀ := by
            rw [hcross_tr, ← projCovTop_def, hKT, Matrix.mul_assoc]
      _ = 0 := by rw [hK_mul, Matrix.one_mul, sub_self]
  have h21 : (U_perpᵀ - K * U_kᵀ) * CovZ * U_k = 0 := by
    have htr := congrArg Matrix.transpose h12
    simpa only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      hCov.isHermitian.isSymm.eq, Matrix.transpose_zero, Matrix.mul_assoc] using htr
  have h22 : (U_perpᵀ - K * U_kᵀ) * CovZ * (U_perp - U_k * Kᵀ) = condCov D k hkn CovZ := by
    have hk1 : K * projCovTop D k hkn CovZ = projCovCross D k hkn CovZ := by
      dsimp [K]; rw [Matrix.mul_assoc, hmul_K, Matrix.mul_one]
    calc (U_perpᵀ - K * U_kᵀ) * CovZ * (U_perp - U_k * Kᵀ)
        = (U_perpᵀ * CovZ * U_perp - K * (U_kᵀ * CovZ * U_perp)) -
            ((U_perpᵀ * CovZ * U_k) * Kᵀ - (K * (U_kᵀ * CovZ * U_k)) * Kᵀ) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
      _ = (projCovBot D k hkn CovZ - K * (projCovCross D k hkn CovZ)ᵀ) -
            (projCovCross D k hkn CovZ * Kᵀ - (K * projCovTop D k hkn CovZ) * Kᵀ) := by
            rw [← projCovBot_def, hcross_tr, ← projCovCross_def, ← projCovTop_def]
      _ = condCov D k hkn CovZ := by
            rw [hk1, sub_self, sub_zero, condCov_def]
  have hMtr : Mᵀ = Matrix.fromCols U_k (U_perp - U_k * Kᵀ) := by
    ext i (j | j)
    · simp [M, Matrix.transpose_apply]
    · simp only [M, Matrix.transpose_apply, Matrix.fromRows_apply_inr, Matrix.sub_apply,
        Matrix.fromCols_apply_inr, Matrix.mul_apply]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hMtr]
  ext (i | i) (j | j)
  · simp [M, projCovTop_def, Matrix.mul_apply, U_k]
  · exact congrFun (congrFun h12 i) j
  · exact congrFun (congrFun h21 i) j
  · exact congrFun (congrFun h22 i) j

/-- Joint block law and residual independence for `(Ω_k, R)` where
`Ω_k = U_kᵀ (Z - Zhat)` and `R = U_⊥ᵀ (Z - Zhat) - Cov_{⊥,k} Cov_k⁻¹ Ω_k`. -/
theorem hasLaw_svdBlocks_sub_matrixNormalMeasure {n m p k : ℕ} (D : FullSVD n m) (hkn : k ≤ n)
    (Zhat : Matrix (Fin n) (Fin p) ℝ) {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hunit : IsUnit (projCovTop D k hkn CovZ)) :
    let μ := matrixNormalMeasure Zhat CovZ 1
    let K := projCovCross D k hkn CovZ * (projCovTop D k hkn CovZ)⁻¹
    let Ω_k : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin k) (Fin p) ℝ :=
      fun Z ↦ (svdLeftTop D k hkn)ᵀ * (Z - Zhat)
    let R : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin (n - k)) (Fin p) ℝ :=
      fun Z ↦ (svdLeftBot D k hkn)ᵀ * (Z - Zhat) - K * Ω_k Z
    HasLaw Ω_k (matrixNormalMeasure 0 (projCovTop D k hkn CovZ) 1) μ ∧
      HasLaw R (matrixNormalMeasure 0 (condCov D k hkn CovZ) 1) μ ∧
      IndepFun Ω_k R μ := by
  intro μ K Ω_k R
  set U_k := svdLeftTop D k hkn
  set U_perp := svdLeftBot D k hkn
  set L_R : Matrix (Fin (n - k)) (Fin n) ℝ := U_perpᵀ - K * U_kᵀ
  set M : Matrix (Fin k ⊕ Fin (n - k)) (Fin n) ℝ := Matrix.fromRows U_kᵀ L_R
  set S := M * CovZ * Mᵀ
  have hS_eq : S = Matrix.fromBlocks (projCovTop D k hkn CovZ) 0 0 (condCov D k hkn CovZ) :=
    block_cov_mul_svd D hkn hCov hunit
  have hS_psd : S.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hCov.mul_mul_conjTranspose_same M
  have hsub_meas : Measurable (fun Z : Matrix (Fin n) (Fin p) ℝ ↦ Z - Zhat) :=
    measurable_matrix_sub measurable_id measurable_const
  have hΩ_law : HasLaw Ω_k (matrixNormalMeasure 0 (projCovTop D k hkn CovZ) 1) μ := by
    refine ⟨(measurable_matrix_mul_sub U_kᵀ Zhat).aemeasurable, ?_⟩
    rw [show Ω_k = fun Z ↦ U_kᵀ * (Z - Zhat) from rfl,
      map_const_mul_sub_matrixNormalMeasure Zhat hCov, Matrix.transpose_transpose, projCovTop_def]
  have hR_eq : ∀ Z : Matrix (Fin n) (Fin p) ℝ, R Z = L_R * (Z - Zhat) := fun Z ↦ by
    dsimp [R, Ω_k, L_R, U_perp, U_k]
    simp only [Matrix.sub_mul, Matrix.mul_assoc]
  have hR_law : HasLaw R (matrixNormalMeasure 0 (condCov D k hkn CovZ) 1) μ := by
    have hR_fun : R = fun Z ↦ L_R * (Z - Zhat) := funext hR_eq
    have hcovR : L_R * CovZ * L_Rᵀ = condCov D k hkn CovZ := by
      ext i j
      simpa [S, M, Matrix.mul_apply] using congrFun (congrFun hS_eq (Sum.inr i)) (Sum.inr j)
    refine ⟨hR_fun ▸ (measurable_matrix_mul_sub L_R Zhat).aemeasurable, ?_⟩
    rw [hR_fun, map_const_mul_sub_matrixNormalMeasure Zhat hCov, hcovR]
  have hM_map : μ.map (fun Z ↦ M * (Z - Zhat)) = matrixNormalMeasure 0 S 1 := by
    simpa only [S] using map_const_mul_sub_matrixNormalMeasure Zhat hCov M
  have hW_vec_law : HasLaw (fun Z : Matrix (Fin n) (Fin p) ℝ ↦ WithLp.toLp 2 (Z - Zhat).vec)
      (multivariateGaussian 0 (1 ⊗ₖ CovZ)) μ := by
    have hm_vec : Measurable (fun W : Matrix (Fin n) (Fin p) ℝ ↦ WithLp.toLp 2 W.vec) :=
      (WithLp.measurable_toLp 2 _).comp measurable_matrix_vec
    refine ⟨(hm_vec.comp hsub_meas).aemeasurable, ?_⟩
    have hcomp : (fun Z : Matrix (Fin n) (Fin p) ℝ ↦ WithLp.toLp 2 (Z - Zhat).vec) =
        (fun W : Matrix (Fin n) (Fin p) ℝ ↦ WithLp.toLp 2 W.vec) ∘ (fun Z ↦ Z - Zhat) := rfl
    rw [hcomp, ← Measure.map_map hm_vec hsub_meas, map_sub_const_matrixNormalMeasure Zhat hCov,
      map_vec_matrixNormalMeasure 0 hCov Matrix.PosSemidef.one]
    simp
  have hgauss_vec : HasGaussianLaw
      (fun Z : Matrix (Fin n) (Fin p) ℝ ↦ WithLp.toLp 2 (Z - Zhat).vec) μ :=
    ⟨hW_vec_law.aemeasurable, by rw [hW_vec_law.map_eq]; infer_instance⟩
  let Llin : EuclideanSpace ℝ (Fin p × Fin n) →ₗ[ℝ]
      (Fin k × Fin p → ℝ) × (Fin (n - k) × Fin p → ℝ) :=
    { toFun := fun v ↦
        (fun a ↦ ((U_kᵀ * (Matrix.of fun i j ↦ v.ofLp (j, i))) a.1 a.2),
         fun b ↦ ((L_R * (Matrix.of fun i j ↦ v.ofLp (j, i))) b.1 b.2))
      map_add' := fun x y ↦ by
        ext ⟨i, j⟩ <;> simp [Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext ⟨i, j⟩ <;> simp [Matrix.mul_apply, mul_left_comm, ← Finset.mul_sum] }
  let L : EuclideanSpace ℝ (Fin p × Fin n) →L[ℝ]
      (Fin k × Fin p → ℝ) × (Fin (n - k) × Fin p → ℝ) :=
    Llin.toContinuousLinearMap
  have hL_eq : ∀ Z, L (WithLp.toLp 2 (Z - Zhat).vec) =
      (fun a : Fin k × Fin p ↦ Ω_k Z a.1 a.2, fun b : Fin (n - k) × Fin p ↦ R Z b.1 b.2) := by
    intro Z
    have hmat : (Matrix.of fun i j ↦ (WithLp.toLp 2 (Z - Zhat).vec).ofLp (j, i)) = Z - Zhat := by
      ext i j; rfl
    ext ⟨i, j⟩
    · change (U_kᵀ * (Matrix.of fun i j ↦ (WithLp.toLp 2 (Z - Zhat).vec).ofLp (j, i))) i j =
        Ω_k Z i j
      rw [hmat]
    · change (L_R * (Matrix.of fun i j ↦ (WithLp.toLp 2 (Z - Zhat).vec).ofLp (j, i))) i j =
        R Z i j
      rw [hmat, hR_eq Z]
  have hgauss_pair : HasGaussianLaw
      (fun Z ↦ (fun a : Fin k × Fin p ↦ Ω_k Z a.1 a.2,
        fun b : Fin (n - k) × Fin p ↦ R Z b.1 b.2)) μ := by
    have hLfun : (fun Z ↦ (fun a : Fin k × Fin p ↦ Ω_k Z a.1 a.2,
        fun b : Fin (n - k) × Fin p ↦ R Z b.1 b.2)) =
        L ∘ (fun Z : Matrix (Fin n) (Fin p) ℝ ↦ WithLp.toLp 2 (Z - Zhat).vec) :=
      funext fun Z ↦ (hL_eq Z).symm
    rw [hLfun]
    exact hgauss_vec.map L
  have hind_flat : IndepFun (fun Z (a : Fin k × Fin p) ↦ Ω_k Z a.1 a.2)
      (fun Z (b : Fin (n - k) × Fin p) ↦ R Z b.1 b.2) μ := by
    refine hgauss_pair.indepFun_of_covariance_eval fun a b ↦ ?_
    have hcov_eq := covariance_matrixNormalMeasure (0 : Matrix (Fin k ⊕ Fin (n - k)) (Fin p) ℝ)
      hS_psd Matrix.PosSemidef.one (Sum.inl a.1) (Sum.inr b.1) a.2 b.2
    have hma : Measurable (fun X : Matrix (Fin k ⊕ Fin (n - k)) (Fin p) ℝ ↦ X (Sum.inl a.1) a.2) :=
      Matrix.measurable_apply
    have hmb : Measurable (fun X : Matrix (Fin k ⊕ Fin (n - k)) (Fin p) ℝ ↦ X (Sum.inr b.1) b.2) :=
      Matrix.measurable_apply
    rw [← hM_map, covariance_map hma.aestronglyMeasurable hmb.aestronglyMeasurable
      (measurable_matrix_mul_sub M Zhat).aemeasurable] at hcov_eq
    have hfa : (fun X : Matrix (Fin k ⊕ Fin (n - k)) (Fin p) ℝ ↦ X (Sum.inl a.1) a.2) ∘
        (fun Z ↦ M * (Z - Zhat)) = fun Z ↦ Ω_k Z a.1 a.2 := by
      funext Z; simp [M, Ω_k, U_k, Matrix.mul_apply]
    have hfb : (fun X : Matrix (Fin k ⊕ Fin (n - k)) (Fin p) ℝ ↦ X (Sum.inr b.1) b.2) ∘
        (fun Z ↦ M * (Z - Zhat)) = fun Z ↦ R Z b.1 b.2 := by
      funext Z; simp [M, hR_eq Z, Matrix.mul_apply]
    rw [hfa, hfb] at hcov_eq; rw [hcov_eq, hS_eq]; simp
  have hind : IndepFun Ω_k R μ := by
    have hg₁ : Measurable (fun f : Fin k × Fin p → ℝ ↦ (fun i j ↦ f (i, j) : Matrix _ _ _)) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hg₂ : Measurable
        (fun f : Fin (n - k) × Fin p → ℝ ↦ (fun i j ↦ f (i, j) : Matrix _ _ _)) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    exact hind_flat.comp hg₁ hg₂
  exact ⟨hΩ_law, hR_law, hind⟩

private lemma matrixNormalMeasure_add_const_eq_map {r p : ℕ} (M : Matrix (Fin r) (Fin p) ℝ)
    {CovR : Matrix (Fin r) (Fin r) ℝ} (hCovR : CovR.PosSemidef) :
    matrixNormalMeasure M CovR 1 =
      (matrixNormalMeasure 0 CovR 1).map (fun R ↦ M + R) := by
  have hfn : (fun R : Matrix (Fin r) (Fin p) ℝ ↦ M + R) =
      fun R ↦ (1 : Matrix (Fin r) (Fin r) ℝ) * R * (1 : Matrix (Fin p) (Fin p) ℝ) + M := by
    funext R; simp [add_comm]
  rw [hfn, map_mul_mul_add_matrixNormalMeasure 0 hCovR Matrix.PosSemidef.one 1 1]
  simp

private noncomputable def affineMatrixNormalKernel {k p r : ℕ} (K : Matrix (Fin r) (Fin k) ℝ)
    {CovR : Matrix (Fin r) (Fin r) ℝ} (hCovR : CovR.PosSemidef) :
    Kernel (Matrix (Fin k) (Fin p) ℝ) (Matrix (Fin r) (Fin p) ℝ) where
  toFun ω_k := matrixNormalMeasure (K * ω_k) CovR 1
  measurable' := by
    have hker : (fun ω_k : Matrix (Fin k) (Fin p) ℝ ↦ matrixNormalMeasure (K * ω_k) CovR 1) =
        fun ω_k ↦ (matrixNormalMeasure 0 CovR 1).map (fun (R : Matrix (Fin r) (Fin p) ℝ) ↦
          K * ω_k + R) :=
      funext fun ω_k ↦ matrixNormalMeasure_add_const_eq_map (K * ω_k) hCovR
    rw [hker]
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hprod : Measurable (fun q : Matrix (Fin k) (Fin p) ℝ × Matrix (Fin r) (Fin p) ℝ ↦
        K * q.1 + q.2) :=
      measurable_matrix_add ((measurable_matrix_const_mul K).comp measurable_fst) measurable_snd
    have hm_add : ∀ ω_k : Matrix (Fin k) (Fin p) ℝ,
        Measurable (fun R : Matrix (Fin r) (Fin p) ℝ ↦ K * ω_k + R) := fun _ ↦
      measurable_matrix_add measurable_const measurable_id
    rw [show (fun ω_k ↦ ((matrixNormalMeasure 0 CovR 1).map
        (fun R : Matrix (Fin r) (Fin p) ℝ ↦ K * ω_k + R)) s) =
        fun ω_k ↦ (matrixNormalMeasure 0 CovR 1)
          (Prod.mk ω_k ⁻¹' ((fun q : Matrix (Fin k) (Fin p) ℝ × Matrix (Fin r) (Fin p) ℝ ↦
            K * q.1 + q.2) ⁻¹' s)) from
        funext fun ω_k ↦ Measure.map_apply (hm_add ω_k) hs]
    exact measurable_measure_prodMk_left (ν := matrixNormalMeasure 0 CovR 1) (hs.preimage hprod)

private instance instIsMarkovKernelAffineMatrixNormal {k p r : ℕ} (K : Matrix (Fin r) (Fin k) ℝ)
    {CovR : Matrix (Fin r) (Fin r) ℝ} (hCovR : CovR.PosSemidef) :
    IsMarkovKernel (affineMatrixNormalKernel (p := p) K hCovR) where
  isProbabilityMeasure ω_k := by
    rw [show (affineMatrixNormalKernel (p := p) K hCovR) ω_k =
        matrixNormalMeasure (K * ω_k) CovR 1 from rfl]
    infer_instance

/-- **Lemma 3**: for `Z ~ N(Zhat, CovZ)` with `Cov_k` invertible, the regular
conditional distribution of `Ω_⊥ = U_⊥ᵀ (Z - Zhat)` given `Ω_k = U_kᵀ (Z - Zhat)` is
`N(Cov_{⊥,k} Cov_k⁻¹ Ω_k, Cov(Ω_⊥ | Ω_k))`. -/
theorem lemma_3 {n m p k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (Zhat : Matrix (Fin n) (Fin p) ℝ)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hunit : IsUnit (projCovTop D k hkn CovZ)) :
    let μ := matrixNormalMeasure Zhat CovZ 1
    let K := projCovCross D k hkn CovZ * (projCovTop D k hkn CovZ)⁻¹
    let Ω_k : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin k) (Fin p) ℝ :=
      fun Z ↦ (svdLeftTop D k hkn)ᵀ * (Z - Zhat)
    let Ω_perp : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin (n - k)) (Fin p) ℝ :=
      fun Z ↦ (svdLeftBot D k hkn)ᵀ * (Z - Zhat)
    condDistrib Ω_perp Ω_k μ =ᵐ[μ.map Ω_k]
      fun ω_k ↦ matrixNormalMeasure (K * ω_k) (condCov D k hkn CovZ) 1 := by
  intro μ K Ω_k Ω_perp
  set R : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin (n - k)) (Fin p) ℝ :=
    fun Z ↦ Ω_perp Z - K * Ω_k Z
  obtain ⟨hΩ_law, hR_law, hind⟩ := hasLaw_svdBlocks_sub_matrixNormalMeasure D hkn Zhat hCov hunit
  have hcond_psd : (condCov D k hkn CovZ).PosSemidef := posSemidef_condCov D k hkn hCov hunit
  let κ := affineMatrixNormalKernel (p := p) K hcond_psd
  have hprod_law : μ.map (fun Z ↦ (Ω_k Z, R Z)) =
      (μ.map Ω_k).prod (matrixNormalMeasure 0 (condCov D k hkn CovZ) 1) := by
    have hp := (hind.hasLaw_prod hΩ_law hR_law).map_eq
    have hΩ_eq : μ.map Ω_k = matrixNormalMeasure 0 (projCovTop D k hkn CovZ) 1 := hΩ_law.map_eq
    change μ.map (fun Z ↦ (Ω_k Z, R Z)) =
        (matrixNormalMeasure 0 (projCovTop D k hkn CovZ) 1).prod
          (matrixNormalMeasure 0 (condCov D k hkn CovZ) 1) at hp
    rwa [← hΩ_eq] at hp
  have hm_Ωk : Measurable Ω_k := measurable_matrix_mul_sub _ Zhat
  have hm_Ωp : Measurable Ω_perp := measurable_matrix_mul_sub _ Zhat
  have hm_R : Measurable R :=
    measurable_matrix_sub hm_Ωp ((measurable_matrix_const_mul K).comp hm_Ωk)
  have hm_glue : Measurable (fun q : Matrix (Fin k) (Fin p) ℝ ×
      Matrix (Fin (n - k)) (Fin p) ℝ ↦ (q.1, K * q.1 + q.2)) :=
    measurable_fst.prodMk
      (measurable_matrix_add ((measurable_matrix_const_mul K).comp measurable_fst) measurable_snd)
  have hcomp_eq : μ.map (fun Z ↦ (Ω_k Z, Ω_perp Z)) = (μ.map Ω_k) ⊗ₘ κ := by
    have hsplit : (fun Z ↦ (Ω_k Z, Ω_perp Z)) =
        (fun q : Matrix (Fin k) (Fin p) ℝ × Matrix (Fin (n - k)) (Fin p) ℝ ↦
          (q.1, K * q.1 + q.2)) ∘ (fun Z ↦ (Ω_k Z, R Z)) := by
      funext Z; ext <;> simp [R]
    rw [hsplit, ← Measure.map_map hm_glue (hm_Ωk.prodMk hm_R), hprod_law]
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply hm_glue hs,
      Measure.prod_apply (hs.preimage hm_glue)]
    congr 1 with ω_k
    have hm_add : Measurable (fun r : Matrix (Fin (n - k)) (Fin p) ℝ ↦ K * ω_k + r) :=
      measurable_matrix_add measurable_const measurable_id
    have hκ_eq : κ ω_k (Prod.mk ω_k ⁻¹' s) =
        (matrixNormalMeasure 0 (condCov D k hkn CovZ) 1).map (fun r ↦ K * ω_k + r)
          (Prod.mk ω_k ⁻¹' s) :=
      congrArg (fun ν ↦ ν (Prod.mk ω_k ⁻¹' s))
        (matrixNormalMeasure_add_const_eq_map (K * ω_k) hcond_psd)
    rw [hκ_eq, Measure.map_apply hm_add (measurable_prodMk_left hs)]
    rfl
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hm_Ωk hm_Ωp hcomp_eq

/-- **Remark after Lemma 3**: when `CovZ = A * Aᵀ`, `Cov_{⊥,k}(Z) = 0`, so `Ω_k` and `Ω_⊥` are
independent (`IndepFun`), `Cov(Ω_⊥ | Ω_k) = Cov̄_k`, and the conditional mean vanishes. -/
theorem lemma_3_remark_cov_eq_mul_transpose {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {D : FullSVD n m} (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m)
    (Zhat : Matrix (Fin n) (Fin p) ℝ)
    (hunit : IsUnit (projCovTop D k (hkm.trans hnm) (A * Aᵀ))) :
    let hkn := hkm.trans hnm
    let Ω_k : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin k) (Fin p) ℝ :=
      fun Z ↦ (svdLeftTop D k hkn)ᵀ * (Z - Zhat)
    let Ω_perp : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin (n - k)) (Fin p) ℝ :=
      fun Z ↦ (svdLeftBot D k hkn)ᵀ * (Z - Zhat)
    projCovCross D k hkn (A * Aᵀ) = 0 ∧
      condCov D k hkn (A * Aᵀ) = projCovBot D k hkn (A * Aᵀ) ∧
      IndepFun Ω_k Ω_perp (matrixNormalMeasure Zhat (A * Aᵀ) 1) := by
  intro hkn Ω_k Ω_perp
  have hCov : (A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  have hU_orth1 := svdLeftBot_transpose_mul_svdLeftTop hD hkn
  have hcross : projCovCross D k hkn (A * Aᵀ) = 0 := by
    rw [projCovCross_def, mul_transpose_eq_svdTrunc_add_svdResidual hD hkm hnm,
      Matrix.mul_add, Matrix.add_mul]
    have h1 : (svdLeftBot D k hkn)ᵀ *
        (svdTrunc D k hkm hnm * (svdTrunc D k hkm hnm)ᵀ) * svdLeftTop D k hkn = 0 := by
      rw [svdTrunc_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [← Matrix.mul_assoc]
      rw [hU_orth1]; simp
    have h2 : (svdLeftBot D k hkn)ᵀ *
        (svdResidual D k hkm hnm * (svdResidual D k hkm hnm)ᵀ) * svdLeftTop D k hkn = 0 := by
      rw [svdResidual_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
      rw [hU_orth1]; simp
    rw [h1, h2, add_zero]
  have hcond : condCov D k hkn (A * Aᵀ) = projCovBot D k hkn (A * Aᵀ) := by
    rw [condCov_def, hcross]; simp
  refine ⟨hcross, hcond, ?_⟩
  obtain ⟨_, _, hind⟩ := hasLaw_svdBlocks_sub_matrixNormalMeasure D hkn Zhat hCov hunit
  simpa [hcross] using hind

end Lemma3

/-! ### 3. Halko–Martinsson–Tropp Proposition 10.2 for `1 ≤ k < p` -/

section HMTProp10_2

private lemma lintegral_inv_sqrt_wishartMinEigenvalue_le {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    ∫⁻ W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ),
        ENNReal.ofReal (Real.sqrt (wishartMinEigenvalue W))⁻¹
        ∂nonsingularWishartMeasure ((k : ℝ) + d) (1 : Matrix (Fin k) (Fin k) ℝ) ≤
      ENNReal.ofReal (Real.exp 1 * Real.sqrt ((k : ℝ) + d) / (d : ℝ)) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set ν := nonsingularWishartMeasure ((k : ℝ) + d) (1 : Matrix (Fin k) (Fin k) ℝ)
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one (by linarith)
  set c0 : ℝ := Real.exp 1 * Real.sqrt ((k : ℝ) + d) / ((d : ℝ) + 1)
  have hc0_pos : 0 < c0 := by positivity
  have hae_nn : 0 ≤ᵐ[ν] fun W ↦ (Real.sqrt (wishartMinEigenvalue W))⁻¹ :=
    ae_of_all _ fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hmeas : Measurable fun W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
      (Real.sqrt (wishartMinEigenvalue W))⁻¹ :=
    (measurable_wishartMinEigenvalue k).sqrt.inv
  rw [lintegral_eq_lintegral_meas_lt ν hae_nn hmeas.aemeasurable,
    (Set.Ioc_union_Ioi_eq_Ioi hc0_pos.le).symm,
    lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
  have hpart1 : ∫⁻ u in Set.Ioc (0 : ℝ) c0, ν {W | u < (Real.sqrt (wishartMinEigenvalue W))⁻¹} ≤
      ENNReal.ofReal c0 :=
    (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one).trans_eq
      (by simp [Real.volume_Ioc])
  have htail : ∀ u ∈ Set.Ioi c0, ν {W | u < (Real.sqrt (wishartMinEigenvalue W))⁻¹} ≤
      ENNReal.ofReal (c0 ^ (d + 1) * u ^ (-((d : ℝ) + 1))) := fun u hu ↦ by
    have hu0 : 0 < u := hc0_pos.trans hu
    have hpd_ae : ν {W | ¬ (W : Matrix (Fin k) (Fin k) ℝ).PosDef} = 0 :=
      nonsingularWishartMeasure_compl_posDef ((k : ℝ) + d) (1 : Matrix (Fin k) (Fin k) ℝ)
    have hsub : {W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) |
        u < (Real.sqrt (wishartMinEigenvalue W))⁻¹} ⊆
        {W | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧ wishartMinEigenvalue W < u⁻¹ ^ 2} ∪
          {W | ¬ (W : Matrix (Fin k) (Fin k) ℝ).PosDef} := by
      intro W hW
      by_cases hpd : (W : Matrix (Fin k) (Fin k) ℝ).PosDef
      · left; refine ⟨hpd, ?_⟩
        have hpos : 0 < wishartMinEigenvalue W := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
          exact wishartMinEigenvalue_pos hpd
        have hsqrt_pos : 0 < Real.sqrt (wishartMinEigenvalue W) := Real.sqrt_pos.mpr hpos
        have hinv : Real.sqrt (wishartMinEigenvalue W) < u⁻¹ :=
          (lt_inv_comm₀ hu0 hsqrt_pos).mp hW
        have hsq := pow_lt_pow_left₀ hinv hsqrt_pos.le two_ne_zero
        rwa [Real.sq_sqrt hpos.le] at hsq
      · exact Or.inr hpd
    have hbound := measureReal_minEigenvalue_lt_nonsingularWishartMeasure_le_pow hk
      (inv_pow u 2 ▸ pow_pos (inv_pos.mpr hu0) 2 : 0 < (u⁻¹) ^ 2) (p := d)
    rw [Real.sqrt_sq (inv_pos.mpr hu0).le] at hbound
    calc ν {W | u < (Real.sqrt (wishartMinEigenvalue W))⁻¹}
        ≤ ν ({W | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧
              wishartMinEigenvalue W < u⁻¹ ^ 2} ∪
            {W | ¬ (W : Matrix (Fin k) (Fin k) ℝ).PosDef}) := measure_mono hsub
      _ ≤ ν {W | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧ wishartMinEigenvalue W < u⁻¹ ^ 2} +
            ν {W | ¬ (W : Matrix (Fin k) (Fin k) ℝ).PosDef} := measure_union_le _ _
      _ = ENNReal.ofReal (ν.real
            {W | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧ wishartMinEigenvalue W < u⁻¹ ^ 2}) := by
            rw [hpd_ae, add_zero, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal ((c0 * u⁻¹) ^ (d + 1)) := ENNReal.ofReal_le_ofReal hbound
      _ = ENNReal.ofReal (c0 ^ (d + 1) * u ^ (-((d : ℝ) + 1))) := by
            congr 1
            rw [mul_pow, inv_pow, ← Real.rpow_natCast u (d + 1), ← Real.rpow_neg hu0.le]
            push_cast
            rfl
  have hpart2 : ∫⁻ u in Set.Ioi c0, ν {W | u < (Real.sqrt (wishartMinEigenvalue W))⁻¹} ≤
      ENNReal.ofReal (c0 / (d : ℝ)) := by
    have hexp : -((d : ℝ) + 1) < -1 := by linarith
    have hnn_u : 0 ≤ᵐ[volume.restrict (Set.Ioi c0)] fun u : ℝ ↦ u ^ (-((d : ℝ) + 1)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ Real.rpow_nonneg (hc0_pos.trans hu).le _
    calc ∫⁻ u in Set.Ioi c0, ν {W | u < (Real.sqrt (wishartMinEigenvalue W))⁻¹}
        ≤ ∫⁻ u in Set.Ioi c0, ENNReal.ofReal (c0 ^ (d + 1) * u ^ (-((d : ℝ) + 1))) :=
            setLIntegral_mono' measurableSet_Ioi htail
      _ = ENNReal.ofReal (c0 ^ (d + 1)) *
            ∫⁻ u in Set.Ioi c0, ENNReal.ofReal (u ^ (-((d : ℝ) + 1))) := by
            simp_rw [ENNReal.ofReal_mul (pow_nonneg hc0_pos.le _)]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (c0 ^ (d + 1) *
            ((-c0 ^ (-((d : ℝ) + 1) + 1)) / (-((d : ℝ) + 1) + 1))) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hexp hc0_pos)
              hnn_u, integral_Ioi_rpow_of_lt hexp hc0_pos,
              ← ENNReal.ofReal_mul (pow_nonneg hc0_pos.le _)]
      _ = ENNReal.ofReal (c0 / (d : ℝ)) := by
            congr 1
            have hpow : c0 ^ (d + 1) * c0 ^ (-(d : ℝ)) = c0 := by
              rw [← Real.rpow_natCast c0 (d + 1), ← Real.rpow_add hc0_pos]
              push_cast
              simp [Real.rpow_one]
            rw [show -((d : ℝ) + 1) + 1 = -(d : ℝ) by ring, neg_div_neg_eq,
              mul_div_assoc', hpow]
  calc (∫⁻ u in Set.Ioc 0 c0, _) + (∫⁻ u in Set.Ioi c0, _)
      ≤ ENNReal.ofReal c0 + ENNReal.ofReal (c0 / (d : ℝ)) := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (c0 + c0 / (d : ℝ)) := (ENNReal.ofReal_add hc0_pos.le (by positivity)).symm
    _ = ENNReal.ofReal (Real.exp 1 * Real.sqrt ((k : ℝ) + d) / (d : ℝ)) := by
          congr 1
          simp only [c0]
          field_simp [show (d : ℝ) ≠ 0 by linarith, show (d : ℝ) + 1 ≠ 0 by linarith]

/-- **Halko–Martinsson–Tropp Proposition 10.2** for all `1 ≤ k < p`:
`𝔼[‖G†‖₂] ≤ e √p / (p - k)` for `G ~ stdGaussianMatrix k p`. -/
theorem integral_spectralNorm_pinv_stdGaussianMatrix_le {k p : ℕ} (hk : 1 ≤ k) (hkp : k < p) :
    Integrable (fun G : Matrix (Fin k) (Fin p) ℝ ↦ Matrix.spectralNorm G.pinv)
        (stdGaussianMatrix k p) ∧
      ∫ G : Matrix (Fin k) (Fin p) ℝ, Matrix.spectralNorm G.pinv ∂(stdGaussianMatrix k p) ≤
        Real.exp 1 * Real.sqrt p / ((p : ℝ) - k) := by
  let d := p - k
  have hd : 1 ≤ d := Nat.sub_pos_of_lt hkp
  have hp_eq : k + d = p := Nat.add_sub_of_le hkp.le
  have hmeas : Measurable (fun G : Matrix (Fin k) (Fin p) ℝ ↦ Matrix.spectralNorm G.pinv) :=
    continuous_spectralNorm.measurable.comp Matrix.measurable_pinv
  have hae_pd := ae_posDef_mul_transpose_stdGaussianMatrix (k := k) (n := p) hkp.le
  have hae_eq : (fun G : Matrix (Fin k) (Fin p) ℝ ↦ Matrix.spectralNorm G.pinv) =ᵐ[
      stdGaussianMatrix k p]
      fun G ↦ (Real.sqrt (wishartMinEigenvalue (gramSym G)))⁻¹ := by
    filter_upwards [hae_pd] with G hG
    have hpinv := (pinv_eq_of_posDef_mul_transpose hG).2.2.2
    let S := CFC.sqrt ((gramSym G : Matrix (Fin k) (Fin k) ℝ)⁻¹)
    have hSS : Sᵀ * S = (G * Gᵀ)⁻¹ := by
      simpa only [S, coe_gramSym] using
        (cfcSqrt_transpose_eq (G * Gᵀ)⁻¹).symm ▸
          cfcSqrt_mul_self_of_posSemidef hG.inv.posSemidef
    have hnorm_sq : Matrix.spectralNorm G.pinv ^ 2 = Matrix.spectralNorm S ^ 2 := by
      rw [← Matrix.spectralNorm_transpose_mul_self, hpinv, ← hSS,
        Matrix.spectralNorm_transpose_mul_self]
    have hnorm : Matrix.spectralNorm G.pinv = ‖S.toEuclideanLin.toContinuousLinearMap‖ := by
      have hsq : Matrix.spectralNorm G.pinv = Matrix.spectralNorm S :=
        (sq_eq_sq₀ (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)).mp hnorm_sq
      exact hsq.trans (Matrix.spectralNorm_def S)
    exact hnorm.trans (l2_opNorm_cfcSqrt_inv_eq hk (W := gramSym G)
      (by simpa only [coe_gramSym] using hG))
  have hmap := map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (k := k) (n := p) hkp.le
  have hp_cast : (p : ℝ) = (k : ℝ) + d := by exact_mod_cast hp_eq.symm
  rw [hp_cast] at hmap
  have hlin_eq : ∫⁻ G : Matrix (Fin k) (Fin p) ℝ,
      ENNReal.ofReal (Matrix.spectralNorm G.pinv) ∂(stdGaussianMatrix k p) =
      ∫⁻ W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ),
        ENNReal.ofReal (Real.sqrt (wishartMinEigenvalue W))⁻¹
        ∂nonsingularWishartMeasure ((k : ℝ) + d) (1 : Matrix (Fin k) (Fin k) ℝ) := by
    have hae_enn : (fun G ↦ ENNReal.ofReal (Matrix.spectralNorm G.pinv)) =ᵐ[
        stdGaussianMatrix k p]
        fun G ↦ ENNReal.ofReal (Real.sqrt (wishartMinEigenvalue (gramSym G)))⁻¹ :=
      hae_eq.mono fun _ h ↦ congrArg ENNReal.ofReal h
    have hf : Measurable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) ↦
        ENNReal.ofReal (Real.sqrt (wishartMinEigenvalue W))⁻¹) :=
      (measurable_wishartMinEigenvalue k).sqrt.inv.ennreal_ofReal
    rw [lintegral_congr_ae hae_enn, ← hmap, lintegral_map hf (measurable_gramSym k p)]
  have hlin_le : ∫⁻ G, ENNReal.ofReal (Matrix.spectralNorm G.pinv) ∂(stdGaussianMatrix k p) ≤
      ENNReal.ofReal (Real.exp 1 * Real.sqrt p / ((p : ℝ) - k)) := by
    have hd_eq : ((p : ℝ) - k) = (d : ℝ) := by rw [hp_cast]; ring
    rw [hlin_eq, hd_eq, hp_cast]
    exact lintegral_inv_sqrt_wishartMinEigenvalue_le hk hd
  have hint : Integrable (fun G : Matrix (Fin k) (Fin p) ℝ ↦ Matrix.spectralNorm G.pinv)
      (stdGaussianMatrix k p) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Matrix.spectralNorm_nonneg _)]
    exact lt_of_le_of_lt hlin_le ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Matrix.spectralNorm_nonneg _)
    hmeas.aestronglyMeasurable]
  exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin_le)
    ENNReal.ofReal_ne_top).mpr hlin_le).trans_eq (ENNReal.toReal_ofReal (by
      have hk_le_p : (k : ℝ) ≤ p := by exact_mod_cast hkp.le
      exact div_nonneg (mul_nonneg (Real.exp_pos 1).le (Real.sqrt_nonneg _)) (by linarith)))

end HMTProp10_2

/-! ### 4. Lemma 4 and Lemma 5 -/

section Lemma4And5

/-- **Lemma 4 (rectangular form)**: for `M ~ N(Mhat, CovM)` with `CovM.PosSemidef` and fixed
`N : Matrix (Fin p) (Fin q) ℝ`:
1. `𝔼[‖M N‖₂] ≤ ‖Mhat N‖₂ + ‖CovM^{1/2}‖₂ ‖N‖_F + ‖CovM^{1/2}‖_F ‖N‖₂`, and
2. `𝔼[‖M N‖_F²] = ‖Mhat N‖_F² + ‖CovM^{1/2}‖_F² ‖N‖_F²`. -/
theorem lemma_4_rect {k p q : ℕ} (Mhat : Matrix (Fin k) (Fin p) ℝ)
    {CovM : Matrix (Fin k) (Fin k) ℝ} (hCov : CovM.PosSemidef) (N : Matrix (Fin p) (Fin q) ℝ) :
    let μ := matrixNormalMeasure Mhat CovM 1
    Integrable (fun M ↦ Matrix.spectralNorm (M * N)) μ ∧
      (∫ M, Matrix.spectralNorm (M * N) ∂μ ≤
        Matrix.spectralNorm (Mhat * N) +
          Matrix.spectralNorm (CFC.sqrt CovM) * frobNorm N +
          frobNorm (CFC.sqrt CovM) * Matrix.spectralNorm N) ∧
      Integrable (fun M ↦ frobNorm (M * N) ^ 2) μ ∧
      (∫ M, frobNorm (M * N) ^ 2 ∂μ =
        frobNorm (Mhat * N) ^ 2 + frobNorm (CFC.sqrt CovM) ^ 2 * frobNorm N ^ 2) := by
  intro μ
  let S := CFC.sqrt CovM
  have hmap : (stdGaussianMatrix k p).map (fun G ↦ Mhat + S * G) = μ :=
    map_sqrt_stdGaussianMatrix Mhat hCov
  have hcont_aff : Continuous (fun G : Matrix (Fin k) (Fin p) ℝ ↦ Mhat + S * G) :=
    continuous_const.add (continuous_const.matrix_mul continuous_id)
  have hmeas_aff : Measurable (fun G : Matrix (Fin k) (Fin p) ℝ ↦ Mhat + S * G) :=
    hcont_aff.measurable
  have hcont_frob_sq : Continuous (fun M : Matrix (Fin k) (Fin p) ℝ ↦ frobNorm (M * N) ^ 2) :=
    (continuous_frobNorm.comp (continuous_id.matrix_mul continuous_const)).pow 2
  have hcont_spec : Continuous (fun M : Matrix (Fin k) (Fin p) ℝ ↦ Matrix.spectralNorm (M * N)) :=
    continuous_spectralNorm.comp (continuous_id.matrix_mul continuous_const)
  have hmem_G : ∀ i j, MemLp (fun G : Matrix (Fin k) (Fin p) ℝ ↦ ((Mhat + S * G) * N) i j) 2
      (stdGaussianMatrix k p) := fun i j ↦ by
    have hexp : (fun G : Matrix (Fin k) (Fin p) ℝ ↦ ((Mhat + S * G) * N) i j) =
        fun G ↦ (Mhat * N) i j + ∑ a : Fin k, ∑ b : Fin p, (S i a * N b j) * G a b := by
      funext G; rw [Matrix.add_mul, Matrix.mul_apply]
      simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_mul]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hexp]
    refine (memLp_const _).add (memLp_finsetSum Finset.univ fun a _ ↦
      memLp_finsetSum Finset.univ fun b _ ↦ ?_)
    simpa [stdGaussianMatrix_def] using
      (memLp_apply_matrixNormalMeasure (0 : Matrix (Fin k) (Fin p) ℝ) 1 1 a b 2).const_mul _
  have hint_frob_G : Integrable (fun G : Matrix (Fin k) (Fin p) ℝ ↦
      frobNorm ((Mhat + S * G) * N) ^ 2) (stdGaussianMatrix k p) := by
    simp_rw [frobNorm_sq_eq_sum_sq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hmem_G i j).integrable_sq
  have hint_frob : Integrable (fun M ↦ frobNorm (M * N) ^ 2) μ := by
    rw [← hmap]
    exact (integrable_map_measure hcont_frob_sq.aestronglyMeasurable
      hmeas_aff.aemeasurable).mpr hint_frob_G
  have hint_spec_G : Integrable (fun G : Matrix (Fin k) (Fin p) ℝ ↦
      Matrix.spectralNorm ((Mhat + S * G) * N)) (stdGaussianMatrix k p) := by
    have hc_frob : Continuous (fun G : Matrix (Fin k) (Fin p) ℝ ↦ frobNorm ((Mhat + S * G) * N)) :=
      (continuous_frobNorm.comp (continuous_id.matrix_mul continuous_const)).comp hcont_aff
    have hmem_frob : MemLp (fun G : Matrix (Fin k) (Fin p) ℝ ↦
        frobNorm ((Mhat + S * G) * N)) 2 (stdGaussianMatrix k p) :=
      (memLp_two_iff_integrable_sq_norm hc_frob.aestronglyMeasurable).mpr
        (hint_frob_G.congr (ae_of_all _ fun G ↦ by simp [Real.norm_of_nonneg (frobNorm_nonneg _)]))
    refine (hmem_frob.integrable one_le_two).mono'
      (hcont_spec.comp hcont_aff).aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_of_nonneg (Matrix.spectralNorm_nonneg _)]
    exact spectralNorm_le_frobNorm _
  have hint_spec : Integrable (fun M ↦ Matrix.spectralNorm (M * N)) μ := by
    rw [← hmap]
    exact (integrable_map_measure hcont_spec.aestronglyMeasurable
      hmeas_aff.aemeasurable).mpr hint_spec_G
  have hspec_le : ∫ M, Matrix.spectralNorm (M * N) ∂μ ≤
      Matrix.spectralNorm (Mhat * N) + Matrix.spectralNorm S * frobNorm N +
        frobNorm S * Matrix.spectralNorm N := by
    rw [← hmap, integral_map hmeas_aff.aemeasurable hcont_spec.aestronglyMeasurable]
    have hchevet := integral_opNorm_mul_mul_stdGaussianMatrix_le S N
    have hpt : ∀ G : Matrix (Fin k) (Fin p) ℝ, Matrix.spectralNorm ((Mhat + S * G) * N) ≤
        Matrix.spectralNorm (Mhat * N) + Matrix.spectralNorm (S * G * N) := fun G ↦ by
      rw [Matrix.add_mul, Matrix.mul_assoc S G N]
      exact Matrix.spectralNorm_add_le _ _
    have hint_SGN : Integrable (fun G ↦ Matrix.spectralNorm (S * G * N))
        (stdGaussianMatrix k p) := by
      have hG_frob_sq : Integrable (fun G : Matrix (Fin k) (Fin p) ℝ ↦ frobNorm G ^ 2)
          (stdGaussianMatrix k p) := by
        simp_rw [frobNorm_sq_eq_sum_sq]
        exact integrable_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦ MemLp.integrable_sq <| by
            simpa [stdGaussianMatrix_def] using
              memLp_apply_matrixNormalMeasure (0 : Matrix (Fin k) (Fin p) ℝ) 1 1 a b 2
      have hG_int : Integrable (fun G : Matrix (Fin k) (Fin p) ℝ ↦ frobNorm G)
          (stdGaussianMatrix k p) :=
        ((memLp_two_iff_integrable_sq_norm continuous_frobNorm.aestronglyMeasurable).mpr
          (hG_frob_sq.congr (ae_of_all _ fun _ ↦
            by simp [Real.norm_of_nonneg (frobNorm_nonneg _)]))).integrable one_le_two
      refine (hG_int.const_mul (Matrix.spectralNorm S * Matrix.spectralNorm N)).mono'
        (continuous_spectralNorm.comp
          ((continuous_const.matrix_mul continuous_id).matrix_mul
            continuous_const)).aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
      rw [Real.norm_of_nonneg (Matrix.spectralNorm_nonneg _)]
      exact (spectralNorm_mul_mul_le S G N).trans <| by
        linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (spectralNorm_le_frobNorm G)
          (Matrix.spectralNorm_nonneg S)) (Matrix.spectralNorm_nonneg N)]
    have hnorm_SGN : ∫ G, Matrix.spectralNorm (S * G * N) ∂(stdGaussianMatrix k p) ≤
        Matrix.spectralNorm S * frobNorm N + frobNorm S * Matrix.spectralNorm N := by
      simpa only [← Matrix.spectralNorm_def, ← frobNorm_eq_sqrt_trace_transpose_mul, mul_comm
        (Matrix.spectralNorm N) (frobNorm S)] using hchevet
    calc ∫ G, Matrix.spectralNorm ((Mhat + S * G) * N) ∂(stdGaussianMatrix k p)
        ≤ ∫ G, (Matrix.spectralNorm (Mhat * N) + Matrix.spectralNorm (S * G * N))
            ∂(stdGaussianMatrix k p) :=
          integral_mono hint_spec_G ((integrable_const _).add hint_SGN) hpt
      _ = Matrix.spectralNorm (Mhat * N) +
            ∫ G, Matrix.spectralNorm (S * G * N) ∂(stdGaussianMatrix k p) := by
          rw [integral_add (integrable_const _) hint_SGN, integral_const, probReal_univ, one_smul]
      _ ≤ Matrix.spectralNorm (Mhat * N) + Matrix.spectralNorm S * frobNorm N +
            frobNorm S * Matrix.spectralNorm N := by linarith
  have hfrob_eq : ∫ M, frobNorm (M * N) ^ 2 ∂μ =
      frobNorm (Mhat * N) ^ 2 + frobNorm S ^ 2 * frobNorm N ^ 2 := by
    rw [← hmap, integral_map hmeas_aff.aemeasurable hcont_frob_sq.aestronglyMeasurable]
    let L : Fin k → Fin q → Matrix (Fin k) (Fin p) ℝ → ℝ :=
      fun i j G ↦ ∑ r : Fin k × Fin p, (S i r.1 * N r.2 j) * G r.1 r.2
    have hL_eq : ∀ i j G, ((Mhat + S * G) * N) i j = (Mhat * N) i j + L i j G := fun i j G ↦ by
      rw [Matrix.add_mul, Matrix.add_apply, Matrix.mul_apply]; congr 1
      simp only [Matrix.mul_apply, Finset.sum_mul, L, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hG_mem : ∀ r : Fin k × Fin p,
        MemLp (fun G : Matrix (Fin k) (Fin p) ℝ ↦ G r.1 r.2) 2 (stdGaussianMatrix k p) :=
      fun r ↦ by simpa [stdGaussianMatrix_def] using
        memLp_apply_matrixNormalMeasure (0 : Matrix (Fin k) (Fin p) ℝ) 1 1 r.1 r.2 2
    have hL_mem : ∀ i j, MemLp (L i j) 2 (stdGaussianMatrix k p) := fun i j ↦
      memLp_finsetSum Finset.univ fun r _ ↦ (hG_mem r).const_mul _
    have hG_mean0 : ∀ a b, ∫ G : Matrix (Fin k) (Fin p) ℝ, G a b ∂(stdGaussianMatrix k p) = 0 :=
      fun a b ↦ by simp [stdGaussianMatrix_def]
    have hG_prod : ∀ r₁ r₂ : Fin k × Fin p,
        ∫ G : Matrix (Fin k) (Fin p) ℝ, G r₁.1 r₁.2 * G r₂.1 r₂.2 ∂(stdGaussianMatrix k p) =
          if r₁ = r₂ then 1 else 0 := fun r₁ r₂ ↦ by
      have hcov := covariance_matrixNormalMeasure (0 : Matrix (Fin k) (Fin p) ℝ)
        Matrix.PosSemidef.one Matrix.PosSemidef.one r₁.1 r₂.1 r₁.2 r₂.2
      rw [← stdGaussianMatrix_def, covariance, hG_mean0, hG_mean0] at hcov
      simp only [sub_zero] at hcov; rw [hcov]
      by_cases h : r₁ = r₂
      · subst h; simp
      · have hne : r₁.1 ≠ r₂.1 ∨ r₁.2 ≠ r₂.2 := by
          by_contra hcon; push Not at hcon; exact h (Prod.ext hcon.1 hcon.2)
        rcases hne with h1 | h2
        · simp [h, Matrix.one_apply_ne h1]
        · simp [h, Matrix.one_apply_ne h2]
    have hent_int : ∀ i j,
        ∫ G, ((Mhat + S * G) * N) i j ^ 2 ∂(stdGaussianMatrix k p) =
          (Mhat * N) i j ^ 2 + (∑ a : Fin k, S i a ^ 2) * ∑ b : Fin p, N b j ^ 2 := fun i j ↦ by
      have hlin_int : Integrable (fun G ↦ 2 * (Mhat * N) i j * L i j G) (stdGaussianMatrix k p) :=
        ((hL_mem i j).integrable one_le_two).const_mul _
      have hsq_int : Integrable (fun G ↦ L i j G ^ 2) (stdGaussianMatrix k p) :=
        (hL_mem i j).integrable_sq
      have h1_int : Integrable (fun G ↦ (Mhat * N) i j ^ 2 + 2 * (Mhat * N) i j * L i j G)
          (stdGaussianMatrix k p) := (integrable_const _).add hlin_int
      have hpt_sq : (fun G ↦ ((Mhat + S * G) * N) i j ^ 2) =
          fun G ↦ ((Mhat * N) i j ^ 2 + 2 * (Mhat * N) i j * L i j G) + L i j G ^ 2 :=
        funext fun G ↦ by rw [hL_eq i j G]; ring
      have hsum_int : ∫ G, ((Mhat * N) i j ^ 2 + 2 * (Mhat * N) i j * L i j G) + L i j G ^ 2
          ∂(stdGaussianMatrix k p) =
          ((Mhat * N) i j ^ 2 + ∫ G, 2 * (Mhat * N) i j * L i j G ∂(stdGaussianMatrix k p)) +
            ∫ G, L i j G ^ 2 ∂(stdGaussianMatrix k p) := by
        rw [integral_add h1_int hsq_int, integral_add (integrable_const _) hlin_int,
          integral_const, probReal_univ, one_smul]
      rw [hpt_sq, hsum_int]
      have hmean_L : ∫ G, L i j G ∂(stdGaussianMatrix k p) = 0 := by
        rw [integral_finsetSum Finset.univ fun r _ ↦ ((hG_mem r).const_mul _).integrable one_le_two]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [integral_const_mul, hG_mean0, mul_zero]
      have hexp2 : (fun G ↦ L i j G ^ 2) = fun G ↦ ∑ r₁ : Fin k × Fin p, ∑ r₂ : Fin k × Fin p,
          (S i r₁.1 * N r₁.2 j) * (S i r₂.1 * N r₂.2 j) * (G r₁.1 r₁.2 * G r₂.1 r₂.2) :=
        funext fun G ↦ by
          simp only [L, sq, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hmem_G2 : ∀ r₁ r₂ : Fin k × Fin p, Integrable (fun G : Matrix (Fin k) (Fin p) ℝ ↦
            (S i r₁.1 * N r₁.2 j) * (S i r₂.1 * N r₂.2 j) *
              (G r₁.1 r₁.2 * G r₂.1 r₂.2)) (stdGaussianMatrix k p) :=
        fun r₁ r₂ ↦ ((hG_mem r₁).integrable_mul (hG_mem r₂)).const_mul _
      have hL_sq_int : ∫ G, L i j G ^ 2 ∂(stdGaussianMatrix k p) =
          (∑ a : Fin k, S i a ^ 2) * ∑ b : Fin p, N b j ^ 2 := by
        rw [hexp2, integral_finsetSum Finset.univ fun r₁ _ ↦
          integrable_finsetSum Finset.univ fun r₂ _ ↦ hmem_G2 r₁ r₂]
        simp_rw [fun r₁ ↦ integral_finsetSum Finset.univ fun r₂ _ ↦ hmem_G2 r₁ r₂]
        have hdiag : ∀ r₁ : Fin k × Fin p, (∑ r₂ : Fin k × Fin p,
            ∫ G, (S i r₁.1 * N r₁.2 j) * (S i r₂.1 * N r₂.2 j) *
              (G r₁.1 r₁.2 * G r₂.1 r₂.2) ∂(stdGaussianMatrix k p)) =
            (S i r₁.1 * N r₁.2 j) ^ 2 := fun r₁ ↦ by
          rw [Finset.sum_eq_single r₁]
          · rw [integral_const_mul, hG_prod r₁ r₁, ite_eq_left rfl, mul_one, sq]
          · intro r₂ _ hr₂; rw [integral_const_mul, hG_prod r₁ r₂, ite_eq_right hr₂.symm, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hdiag, Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [integral_const_mul, hmean_L, mul_zero, add_zero, hL_sq_int]
    simp_rw [frobNorm_sq_eq_sum_sq]
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (hmem_G i j).integrable_sq]
    simp_rw [fun i ↦ integral_finsetSum Finset.univ fun j _ ↦ (hmem_G i j).integrable_sq,
      hent_int, Finset.sum_add_distrib]
    congr 1
    calc ∑ i : Fin k, ∑ j : Fin q, (∑ a : Fin k, S i a ^ 2) * ∑ b : Fin p, N b j ^ 2
        = (∑ i : Fin k, ∑ a : Fin k, S i a ^ 2) * ∑ j : Fin q, ∑ b : Fin p, N b j ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i : Fin k, ∑ a : Fin k, S i a ^ 2) * ∑ b : Fin p, ∑ j : Fin q, N b j ^ 2 := by
            congr 1; exact Finset.sum_comm
  exact ⟨hint_spec, hspec_le, hint_frob, hfrob_eq⟩

/-- **Lemma 4** (`\label{lem:4}`, square `N ∈ ℝ^{p × p}` form): for `M ~ N(Mhat, CovM)` with
`CovM.PosSemidef`:
`𝔼[‖M N‖₂] ≤ ‖Mhat N‖₂ + ‖CovM^{1/2}‖₂ ‖N‖_F + ‖CovM^{1/2}‖_F ‖N‖₂` and
`𝔼[‖M N‖_F²] = ‖Mhat N‖_F² + ‖CovM^{1/2}‖_F² ‖N‖_F²`. -/
theorem lemma_4 {k p : ℕ} (Mhat : Matrix (Fin k) (Fin p) ℝ)
    {CovM : Matrix (Fin k) (Fin k) ℝ} (hCov : CovM.PosSemidef) (N : Matrix (Fin p) (Fin p) ℝ) :
    let μ := matrixNormalMeasure Mhat CovM 1
    Integrable (fun M ↦ Matrix.spectralNorm (M * N)) μ ∧
      (∫ M, Matrix.spectralNorm (M * N) ∂μ ≤
        Matrix.spectralNorm (Mhat * N) +
          Matrix.spectralNorm (CFC.sqrt CovM) * frobNorm N +
          frobNorm (CFC.sqrt CovM) * Matrix.spectralNorm N) ∧
      Integrable (fun M ↦ frobNorm (M * N) ^ 2) μ ∧
      (∫ M, frobNorm (M * N) ^ 2 ∂μ =
        frobNorm (Mhat * N) ^ 2 + frobNorm (CFC.sqrt CovM) ^ 2 * frobNorm N ^ 2) :=
  lemma_4_rect Mhat hCov N

/-- **Lemma 5 (rectangular form, repaired)**: for `M ~ N(0, CovM)` with
`CovM.PosSemidef`, `CovM` invertible, and `k + 1 < p`, and for any `N : Matrix (Fin k) (Fin q) ℝ`:
1. `𝔼[‖M† N‖_F²] = ‖(Nᵀ CovM⁻¹ N)^{1/2}‖_F² / (p - k - 1)`, and
2. `𝔼[‖M† N‖₂] ≤ (e √p / (p - k)) √‖Nᵀ CovM⁻¹ N‖₂`. -/
theorem lemma_5_rect {k p q : ℕ} (hkp : k + 1 < p) {CovM : Matrix (Fin k) (Fin k) ℝ}
    (hCov : CovM.PosSemidef) (hunit : IsUnit CovM) (N : Matrix (Fin k) (Fin q) ℝ) :
    let μ := matrixNormalMeasure (0 : Matrix (Fin k) (Fin p) ℝ) CovM 1
    Integrable (fun M ↦ frobNorm (M.pinv * N) ^ 2) μ ∧
      (∫ M, frobNorm (M.pinv * N) ^ 2 ∂μ =
        frobNorm (CFC.sqrt (Nᵀ * CovM⁻¹ * N)) ^ 2 / ((p : ℝ) - k - 1)) ∧
      Integrable (fun M ↦ Matrix.spectralNorm (M.pinv * N)) μ ∧
      (∫ M, Matrix.spectralNorm (M.pinv * N) ∂μ ≤
        (Real.exp 1 * Real.sqrt p / ((p : ℝ) - k)) *
          Real.sqrt (Matrix.spectralNorm (Nᵀ * CovM⁻¹ * N))) := by
  intro μ
  have hpd : CovM.PosDef := hCov.posDef_iff_isUnit.mpr hunit
  have hp_gt : (k : ℝ) + 1 < p := by exact_mod_cast hkp
  have hk_le_p : k ≤ p := by omega
  have hmeas_pinv : Measurable (Matrix.pinv : Matrix (Fin k) (Fin p) ℝ → _) :=
    Matrix.measurable_pinv
  have hmeas_frob : Measurable (fun M : Matrix (Fin k) (Fin p) ℝ ↦ frobNorm (M.pinv * N) ^ 2) :=
    ((continuous_frobNorm.comp (continuous_id.matrix_mul continuous_const)).measurable.comp
      hmeas_pinv).pow_const 2
  have hmeas_spec : Measurable (fun M : Matrix (Fin k) (Fin p) ℝ ↦
      Matrix.spectralNorm (M.pinv * N)) :=
    (continuous_spectralNorm.comp (continuous_id.matrix_mul continuous_const)).measurable.comp
      hmeas_pinv
  obtain ⟨C, hC⟩ := hpd.exists_generalLinearGroup_mul_transpose_eq
  have hmap_M : (stdGaussianMatrix k p).map (fun G ↦ (C : Matrix (Fin k) (Fin k) ℝ) * G) = μ := by
    rw [stdGaussianMatrix_def,
      map_const_mul_matrixNormalMeasure 0 Matrix.PosSemidef.one (C : Matrix (Fin k) (Fin k) ℝ),
      Matrix.mul_zero, Matrix.mul_one, hC]
  have hgram_eq : ∀ G : Matrix (Fin k) (Fin p) ℝ,
      gramSym ((C : Matrix (Fin k) (Fin k) ℝ) * G) =
        Matrix.GeneralLinearGroup.symmetricCongruence C (gramSym G) := fun G ↦ by
    refine Subtype.ext ?_
    simp [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply, Matrix.transpose_mul,
      Matrix.mul_assoc]
  have hmap_gram : μ.map (gramSym (k := k) (n := p)) = nonsingularWishartMeasure p CovM := by
    have hcomp : gramSym ∘ (fun G : Matrix (Fin k) (Fin p) ℝ ↦
        (C : Matrix (Fin k) (Fin k) ℝ) * G) =
        ⇑(Matrix.GeneralLinearGroup.symmetricCongruence C) ∘ gramSym := funext hgram_eq
    rw [← hmap_M, Measure.map_map (f := fun G ↦ (C : Matrix (Fin k) (Fin k) ℝ) * G)
        (measurable_gramSym k p) (measurable_matrix_const_mul _),
      hcomp, ← Measure.map_map
        (Matrix.GeneralLinearGroup.symmetricCongruence C).continuous.measurable
        (measurable_gramSym k p),
      map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure hk_le_p,
      map_symmetricCongruence_nonsingularWishartMeasure]
    simp only [Matrix.mul_one, hC]
  have hmap_inv : μ.map (fun M ↦ symmetricInv (gramSym M)) =
      inverseWishartMeasure (p : ℝ) CovM⁻¹ := by
    change μ.map (symmetricInv ∘ gramSym) = _
    rw [← Measure.map_map (f := gramSym) measurable_symmetricInv (measurable_gramSym k p),
      hmap_gram, inverseWishartMeasure_def, Matrix.nonsing_inv_nonsing_inv CovM
        ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit)]
  have hae_pd : ∀ᵐ M ∂μ, (M * Mᵀ).PosDef := by
    have hae_w := ae_posDef_nonsingularWishartMeasure (p : ℝ) CovM
    rw [← hmap_gram] at hae_w
    have hae2 := (ae_map_iff (measurable_gramSym k p).aemeasurable
      (isOpen_posDefMatrix k).measurableSet).mp hae_w
    exact hae2.mono fun M hM ↦ by simpa only [coe_gramSym] using hM
  have hfn_ae : (fun M : Matrix (Fin k) (Fin p) ℝ ↦ frobNorm (M.pinv * N) ^ 2) =ᵐ[μ]
      fun M ↦ (Nᵀ * (symmetricInv (gramSym M) : Matrix (Fin k) (Fin k) ℝ) * N).trace := by
    filter_upwards [hae_pd] with M hM
    have hpinv := (pinv_eq_of_posDef_mul_transpose hM).2.2.2
    rw [frobNorm_sq_eq_trace_transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc M.pinvᵀ M.pinv N, hpinv, coe_symmetricInv, coe_gramSym, Matrix.mul_assoc]
  let Llin : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun B ↦ (Nᵀ * (B : Matrix (Fin k) (Fin k) ℝ) * N).trace
      map_add' := fun A B ↦ by
        simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c A ↦ by
        simp only [Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul, RingHom.id_apply] }
  let L : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) →L[ℝ] ℝ :=
    Llin.toContinuousLinearMap
  have hint_iw : Integrable (fun B ↦ L B) (inverseWishartMeasure (p : ℝ) CovM⁻¹) :=
    L.integrable_comp (integrable_id_inverseWishartMeasure hpd.inv hp_gt)
  have hint_frob : Integrable (fun M ↦ frobNorm (M.pinv * N) ^ 2) μ := by
    have h1 : Integrable (fun M ↦ L (symmetricInv (gramSym M))) μ := by
      rw [← hmap_inv] at hint_iw
      exact (integrable_map_measure L.continuous.aestronglyMeasurable
        (measurable_symmetricInv.comp (measurable_gramSym k p)).aemeasurable).mp hint_iw
    exact h1.congr (hfn_ae.mono fun _ h ↦ h.symm)
  have hfrob_eq : ∫ M, frobNorm (M.pinv * N) ^ 2 ∂μ =
      frobNorm (CFC.sqrt (Nᵀ * CovM⁻¹ * N)) ^ 2 / ((p : ℝ) - k - 1) := by
    have hBN : (Nᵀ * CovM⁻¹ * N).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hpd.inv.posSemidef.conjTranspose_mul_mul_same N
    have h1 : ∫ M, frobNorm (M.pinv * N) ^ 2 ∂μ =
        ∫ B, L B ∂(inverseWishartMeasure (p : ℝ) CovM⁻¹) := by
      rw [integral_congr_ae hfn_ae]
      change ∫ M, L (symmetricInv (gramSym M)) ∂μ = _
      rw [← hmap_inv,
        integral_map (f := L) (φ := fun M ↦ symmetricInv (gramSym M))
          (measurable_symmetricInv.comp (measurable_gramSym k p)).aemeasurable
          L.continuous.aestronglyMeasurable]
    rw [h1, L.integral_comp_comm (integrable_id_inverseWishartMeasure hpd.inv hp_gt),
      integral_id_inverseWishartMeasure hpd.inv hp_gt]
    simp only [L, Llin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      frobNorm_sq_cfcSqrt_eq_trace hBN]
    ring
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hzero_mat : ∀ M : Matrix (Fin 0) (Fin p) ℝ, M.pinv * N = 0 := fun M ↦ by
      ext i j; simp [Matrix.mul_apply]
    have hzero : ∀ M : Matrix (Fin 0) (Fin p) ℝ, Matrix.spectralNorm (M.pinv * N) = 0 := fun M ↦ by
      rw [hzero_mat M, Matrix.spectralNorm_zero]
    have hint_spec : Integrable (fun M ↦ Matrix.spectralNorm (M.pinv * N)) μ :=
      (integrable_zero _ _ _).congr (ae_of_all _ fun M ↦ (hzero M).symm)
    have hspec_le : ∫ M, Matrix.spectralNorm (M.pinv * N) ∂μ ≤
        (Real.exp 1 * Real.sqrt p / ((p : ℝ) - (0 : ℕ))) *
          Real.sqrt (Matrix.spectralNorm (Nᵀ * CovM⁻¹ * N)) := by
      simp_rw [hzero]
      rw [integral_zero]
      simp only [Nat.cast_zero, sub_zero]
      positivity
    exact ⟨hint_frob, hfrob_eq, hint_spec, hspec_le⟩
  · let S := CFC.sqrt CovM
    have hS_symm : Sᵀ = S := cfcSqrt_transpose_eq CovM
    have hSS : S * S = CovM := cfcSqrt_mul_self_of_posSemidef hCov
    have hS_unit : IsUnit S := hpd.isStrictlyPositive.isUnit_cfcSqrt _
    have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
    have hmap_S : (stdGaussianMatrix k p).map (fun G ↦ S * G) = μ := by
      rw [stdGaussianMatrix_def, map_const_mul_matrixNormalMeasure 0 Matrix.PosSemidef.one S,
        Matrix.mul_zero, Matrix.mul_one, hS_symm, hSS]
    have hmeas_S : Measurable (fun G : Matrix (Fin k) (Fin p) ℝ ↦ S * G) :=
      measurable_matrix_const_mul S
    have hae_G : ∀ᵐ G ∂stdGaussianMatrix k p, (G * Gᵀ).PosDef :=
      ae_posDef_mul_transpose_stdGaussianMatrix hk_le_p
    have hS_inv_symm : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_symm]
    have hS_inv_sq : S⁻¹ * S⁻¹ = CovM⁻¹ := by
      rw [← hSS, Matrix.mul_inv_rev]
    have hnorm_SN : Matrix.spectralNorm (S⁻¹ * N) =
        Real.sqrt (Matrix.spectralNorm (Nᵀ * CovM⁻¹ * N)) := by
      have hsq : Matrix.spectralNorm (S⁻¹ * N) ^ 2 = Matrix.spectralNorm (Nᵀ * CovM⁻¹ * N) := by
        rw [← Matrix.spectralNorm_transpose_mul_self, Matrix.transpose_mul, hS_inv_symm]
        calc Matrix.spectralNorm ((Nᵀ * S⁻¹) * (S⁻¹ * N))
            = Matrix.spectralNorm (Nᵀ * (S⁻¹ * S⁻¹) * N) := by simp only [Matrix.mul_assoc]
          _ = Matrix.spectralNorm (Nᵀ * CovM⁻¹ * N) := by rw [hS_inv_sq]
      rw [← hsq, Real.sqrt_sq (Matrix.spectralNorm_nonneg _)]
    have hae_pinv_mul : ∀ᵐ G ∂stdGaussianMatrix k p,
        (S * G).pinv * N = G.pinv * (S⁻¹ * N) := by
      filter_upwards [hae_G] with G hG
      have hSG_pd : ((S * G) * (S * G)ᵀ).PosDef := by
        have hfac : (S * G) * (S * G)ᵀ = S * (G * Gᵀ) * Sᴴ := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
        rw [hfac]
        exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hS_unit).mpr hG
      have hpinv1 := (pinv_eq_of_posDef_mul_transpose hG).2.1
      have hpinv2 := (pinv_eq_of_posDef_mul_transpose hSG_pd).2.1
      have hSG_inv : ((S * G) * (S * G)ᵀ)⁻¹ = S⁻¹ * (G * Gᵀ)⁻¹ * S⁻¹ := by
        calc ((S * G) * (S * G)ᵀ)⁻¹
            = (S * ((G * Gᵀ) * Sᵀ))⁻¹ := by
                rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = ((G * Gᵀ) * Sᵀ)⁻¹ * S⁻¹ := Matrix.mul_inv_rev _ _
          _ = (Sᵀ⁻¹ * (G * Gᵀ)⁻¹) * S⁻¹ := by rw [Matrix.mul_inv_rev]
          _ = S⁻¹ * (G * Gᵀ)⁻¹ * S⁻¹ := by rw [hS_symm]
      calc (S * G).pinv * N
          = (S * G)ᵀ * ((S * G) * (S * G)ᵀ)⁻¹ * N := by rw [hpinv2]
        _ = (Gᵀ * S) * (S⁻¹ * (G * Gᵀ)⁻¹ * S⁻¹) * N := by
              rw [hSG_inv, Matrix.transpose_mul, hS_symm]
        _ = Gᵀ * (S * S⁻¹) * (G * Gᵀ)⁻¹ * S⁻¹ * N := by simp only [Matrix.mul_assoc]
        _ = (Gᵀ * (G * Gᵀ)⁻¹) * (S⁻¹ * N) := by
              rw [Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = G.pinv * (S⁻¹ * N) := by rw [hpinv1]
    have hpt_le : ∀ᵐ G ∂stdGaussianMatrix k p,
        Matrix.spectralNorm ((S * G).pinv * N) ≤
          Matrix.spectralNorm G.pinv * Real.sqrt (Matrix.spectralNorm (Nᵀ * CovM⁻¹ * N)) := by
      filter_upwards [hae_pinv_mul] with G hG
      rw [hG, ← hnorm_SN]
      exact Matrix.spectralNorm_mul_le G.pinv (S⁻¹ * N)
    obtain ⟨hint_G, hbound_G⟩ :=
      integral_spectralNorm_pinv_stdGaussianMatrix_le hk_pos (by omega : k < p)
    have hmeas_SG : Measurable (fun G : Matrix (Fin k) (Fin p) ℝ ↦
        Matrix.spectralNorm ((S * G).pinv * N)) := hmeas_spec.comp hmeas_S
    have hint_SG : Integrable (fun G : Matrix (Fin k) (Fin p) ℝ ↦
        Matrix.spectralNorm ((S * G).pinv * N)) (stdGaussianMatrix k p) := by
      refine (hint_G.mul_const (Real.sqrt (Matrix.spectralNorm (Nᵀ * CovM⁻¹ * N)))).mono'
        hmeas_SG.aestronglyMeasurable ?_
      filter_upwards [hpt_le] with G hG
      rwa [Real.norm_of_nonneg (Matrix.spectralNorm_nonneg _)]
    have hint_spec : Integrable (fun M ↦ Matrix.spectralNorm (M.pinv * N)) μ := by
      rw [← hmap_S]
      exact (integrable_map_measure hmeas_spec.aestronglyMeasurable
        hmeas_S.aemeasurable).mpr hint_SG
    have hspec_le : ∫ M, Matrix.spectralNorm (M.pinv * N) ∂μ ≤
        (Real.exp 1 * Real.sqrt p / ((p : ℝ) - k)) *
          Real.sqrt (Matrix.spectralNorm (Nᵀ * CovM⁻¹ * N)) := by
      rw [← hmap_S, integral_map hmeas_S.aemeasurable hmeas_spec.aestronglyMeasurable]
      calc ∫ G, Matrix.spectralNorm ((S * G).pinv * N) ∂(stdGaussianMatrix k p)
          ≤ ∫ G, Matrix.spectralNorm G.pinv *
              Real.sqrt (Matrix.spectralNorm (Nᵀ * CovM⁻¹ * N)) ∂(stdGaussianMatrix k p) :=
            integral_mono_ae hint_SG (hint_G.mul_const _) hpt_le
        _ = (∫ G, Matrix.spectralNorm G.pinv ∂(stdGaussianMatrix k p)) *
              Real.sqrt (Matrix.spectralNorm (Nᵀ * CovM⁻¹ * N)) :=
            integral_mul_const _ _
        _ ≤ (Real.exp 1 * Real.sqrt p / ((p : ℝ) - k)) *
              Real.sqrt (Matrix.spectralNorm (Nᵀ * CovM⁻¹ * N)) :=
            mul_le_mul_of_nonneg_right hbound_G (Real.sqrt_nonneg _)
    exact ⟨hint_frob, hfrob_eq, hint_spec, hspec_le⟩

/-- **Lemma 5 (square `N ∈ ℝ^{k × k}` form, repaired)**:
for `M ~ N(0, CovM)` with `CovM.PosSemidef`, `CovM` invertible, and `k + 1 < p`, and for any
`N : Matrix (Fin k) (Fin k) ℝ`:
`𝔼[‖M† N‖_F²] = ‖(Nᵀ CovM⁻¹ N)^{1/2}‖_F² / (p - k - 1)` and
`𝔼[‖M† N‖₂] ≤ (e √p / (p - k)) √‖Nᵀ CovM⁻¹ N‖₂`. -/
theorem lemma_5_repaired {k p : ℕ} (hkp : k + 1 < p) {CovM : Matrix (Fin k) (Fin k) ℝ}
    (hCov : CovM.PosSemidef) (hunit : IsUnit CovM) (N : Matrix (Fin k) (Fin k) ℝ) :
    let μ := matrixNormalMeasure (0 : Matrix (Fin k) (Fin p) ℝ) CovM 1
    Integrable (fun M ↦ frobNorm (M.pinv * N) ^ 2) μ ∧
      (∫ M, frobNorm (M.pinv * N) ^ 2 ∂μ =
        frobNorm (CFC.sqrt (Nᵀ * CovM⁻¹ * N)) ^ 2 / ((p : ℝ) - k - 1)) ∧
      Integrable (fun M ↦ Matrix.spectralNorm (M.pinv * N)) μ ∧
      (∫ M, Matrix.spectralNorm (M.pinv * N) ∂μ ≤
        (Real.exp 1 * Real.sqrt p / ((p : ℝ) - k)) *
          Real.sqrt (Matrix.spectralNorm (Nᵀ * CovM⁻¹ * N))) :=
  lemma_5_rect hkp hCov hunit N

/-- First-moment Frobenius consequence of Lemma 5:
`𝔼[‖M† N‖_F] ≤ ‖(Nᵀ CovM⁻¹ N)^{1/2}‖_F / √(p - k - 1)`. -/
theorem lemma_5_frob_first_moment {k p q : ℕ} (hkp : k + 1 < p) {CovM : Matrix (Fin k) (Fin k) ℝ}
    (hCov : CovM.PosSemidef) (hunit : IsUnit CovM) (N : Matrix (Fin k) (Fin q) ℝ) :
    let μ := matrixNormalMeasure (0 : Matrix (Fin k) (Fin p) ℝ) CovM 1
    Integrable (fun M ↦ frobNorm (M.pinv * N)) μ ∧
      (∫ M, frobNorm (M.pinv * N) ∂μ ≤
        frobNorm (CFC.sqrt (Nᵀ * CovM⁻¹ * N)) / Real.sqrt ((p : ℝ) - k - 1)) := by
  intro μ
  obtain ⟨hint_sq, hsq_eq, -, -⟩ := lemma_5_rect hkp hCov hunit N
  have hmeas : Measurable (fun M : Matrix (Fin k) (Fin p) ℝ ↦ frobNorm (M.pinv * N)) :=
    (continuous_frobNorm.comp (continuous_id.matrix_mul continuous_const)).measurable.comp
      Matrix.measurable_pinv
  have hmem : MemLp (fun M : Matrix (Fin k) (Fin p) ℝ ↦ frobNorm (M.pinv * N)) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
      (hint_sq.congr (ae_of_all _ fun M ↦ by simp [Real.norm_of_nonneg (frobNorm_nonneg _)]))
  have hint := hmem.integrable one_le_two
  have hv := variance_nonneg (fun M : Matrix (Fin k) (Fin p) ℝ ↦ frobNorm (M.pinv * N)) μ
  rw [variance_eq_sub hmem] at hv
  simp only [Pi.pow_apply] at hv
  have hp_gt : (k : ℝ) + 1 < p := by exact_mod_cast hkp
  have hsub_pos : 0 < (p : ℝ) - k - 1 := by linarith
  have hsq_le : (∫ M, frobNorm (M.pinv * N) ∂μ) ^ 2 ≤
      (frobNorm (CFC.sqrt (Nᵀ * CovM⁻¹ * N)) / Real.sqrt ((p : ℝ) - k - 1)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hsub_pos.le, ← hsq_eq]
    linarith
  exact ⟨hint, (sq_le_sq₀ (integral_nonneg fun _ ↦ frobNorm_nonneg _)
    (div_nonneg (frobNorm_nonneg _) (Real.sqrt_nonneg _))).mp hsq_le⟩

end Lemma4And5

/-! ### 5. Lemma 6: Conditional Total Expectation Bounds for `T_k N` -/

section Lemma6

private lemma frobNorm_add_mul_sq_le {n k q : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) (C : Matrix (Fin q) (Fin k) ℝ) :
    frobNorm (A + B * C) ^ 2 ≤ 2 * frobNorm A ^ 2 + 2 * (frobNorm C ^ 2 * frobNorm B ^ 2) := by
  have htri : frobNorm (A + B * C) ≤ frobNorm A + frobNorm B * frobNorm C :=
    (frobNorm_add_le _ _).trans <| add_le_add le_rfl <|
      (frobNorm_mul_le_mul_spectralNorm B C).trans <|
        mul_le_mul_of_nonneg_left (spectralNorm_le_frobNorm C) (frobNorm_nonneg B)
  have hsq : frobNorm (A + B * C) ^ 2 ≤ (frobNorm A + frobNorm B * frobNorm C) ^ 2 :=
    pow_le_pow_left₀ (frobNorm_nonneg _) htri 2
  nlinarith [sq_nonneg (frobNorm A - frobNorm B * frobNorm C)]

private lemma spectralNorm_add_mul_le {n k q : ℕ} (A : Matrix (Fin n) (Fin k) ℝ)
    (B : Matrix (Fin n) (Fin q) ℝ) (C : Matrix (Fin q) (Fin k) ℝ) :
    Matrix.spectralNorm (A + B * C) ≤ Matrix.spectralNorm A + frobNorm C * frobNorm B := by
  calc Matrix.spectralNorm (A + B * C)
      ≤ Matrix.spectralNorm A + Matrix.spectralNorm (B * C) := Matrix.spectralNorm_add_le _ _
    _ ≤ Matrix.spectralNorm A + Matrix.spectralNorm B * Matrix.spectralNorm C :=
          add_le_add le_rfl (Matrix.spectralNorm_mul_le B C)
    _ ≤ Matrix.spectralNorm A + frobNorm B * frobNorm C :=
          add_le_add le_rfl (mul_le_mul (spectralNorm_le_frobNorm B) (spectralNorm_le_frobNorm C)
            (Matrix.spectralNorm_nonneg _) (frobNorm_nonneg _))
    _ = Matrix.spectralNorm A + frobNorm C * frobNorm B := by ring

private lemma measurable_lemma6_prod {n k p : ℕ}
    (K : Matrix (Fin (n - k)) (Fin k) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) :
    Measurable (fun q : Matrix (Fin k) (Fin p) ℝ × Matrix (Fin (n - k)) (Fin p) ℝ ↦
      K * (q.1 * q.1.pinv) * N + q.2 * (q.1.pinv * N)) := by
  have hmp : Measurable (fun q : Matrix (Fin k) (Fin p) ℝ × Matrix (Fin (n - k)) (Fin p) ℝ ↦
      q.1.pinv) := Matrix.measurable_pinv.comp measurable_fst
  have hm1 : Measurable (fun q : Matrix (Fin k) (Fin p) ℝ × Matrix (Fin (n - k)) (Fin p) ℝ ↦
      q.1 * q.1.pinv) := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun a _ ↦
      (Matrix.measurable_apply.comp measurable_fst).mul (Matrix.measurable_apply.comp hmp)
  have hm2 : Measurable (fun q : Matrix (Fin k) (Fin p) ℝ × Matrix (Fin (n - k)) (Fin p) ℝ ↦
      K * (q.1 * q.1.pinv) * N) := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun a _ ↦
      (Finset.measurable_sum _ fun b _ ↦ measurable_const.mul
        (Matrix.measurable_apply.comp hm1)).mul measurable_const
  have hm3 : Measurable (fun q : Matrix (Fin k) (Fin p) ℝ × Matrix (Fin (n - k)) (Fin p) ℝ ↦
      q.2 * (q.1.pinv * N)) := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun a _ ↦
      (Matrix.measurable_apply.comp measurable_snd).mul
        (Finset.measurable_sum _ fun b _ ↦ (Matrix.measurable_apply.comp hmp).mul measurable_const)
  exact measurable_matrix_add hm2 hm3

private lemma ae_mul_pinv_eq_one_of_ae_rank {k p : ℕ} (μ : Measure (Matrix (Fin k) (Fin p) ℝ))
    (hae : ∀ᵐ ω ∂μ, ω.rank = k) : ∀ᵐ ω ∂μ, ω * ω.pinv = 1 := by
  filter_upwards [hae] with ω hω
  have hinj : Function.Injective ω.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective ω).mp
      ((Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card ω).mpr
        (by simpa only [Fintype.card_fin] using hω))
  have hu : IsUnit (ω * ωᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp <| by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective ω).mpr hinj
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu]

private lemma lemma_4_rect_shift {r p q : ℕ} (Mhat : Matrix (Fin r) (Fin p) ℝ)
    {CovR : Matrix (Fin r) (Fin r) ℝ} (hCov : CovR.PosSemidef) (N : Matrix (Fin p) (Fin q) ℝ) :
    let μ₀ := matrixNormalMeasure (0 : Matrix (Fin r) (Fin p) ℝ) CovR 1
    (∫ R, Matrix.spectralNorm ((Mhat + R) * N) ∂μ₀ ≤
      Matrix.spectralNorm (Mhat * N) + Matrix.spectralNorm (CFC.sqrt CovR) * frobNorm N +
        frobNorm (CFC.sqrt CovR) * Matrix.spectralNorm N) ∧
      (∫ R, frobNorm ((Mhat + R) * N) ^ 2 ∂μ₀ =
        frobNorm (Mhat * N) ^ 2 + frobNorm (CFC.sqrt CovR) ^ 2 * frobNorm N ^ 2) := by
  intro μ₀
  have hmap := matrixNormalMeasure_add_const_eq_map Mhat hCov
  have hm : Measurable (fun R : Matrix (Fin r) (Fin p) ℝ ↦ Mhat + R) :=
    measurable_matrix_add measurable_const measurable_id
  have h1 := (lemma_4_rect Mhat hCov N).2.1
  have h2 := (lemma_4_rect Mhat hCov N).2.2.2
  have hc1 : Continuous (fun M : Matrix (Fin r) (Fin p) ℝ ↦ Matrix.spectralNorm (M * N)) :=
    continuous_spectralNorm.comp (continuous_id.matrix_mul continuous_const)
  have hc2 : Continuous (fun M : Matrix (Fin r) (Fin p) ℝ ↦ frobNorm (M * N) ^ 2) :=
    (continuous_frobNorm.comp (continuous_id.matrix_mul continuous_const)).pow 2
  rw [hmap, integral_map (f := fun M : Matrix (Fin r) (Fin p) ℝ ↦ Matrix.spectralNorm (M * N))
    hm.aemeasurable hc1.aestronglyMeasurable] at h1
  rw [hmap, integral_map (f := fun M : Matrix (Fin r) (Fin p) ℝ ↦ frobNorm (M * N) ^ 2)
    hm.aemeasurable hc2.aestronglyMeasurable] at h2
  exact ⟨h1, h2⟩

/-- **Lemma 6**: for `Z ~ N(Zhat, CovZ)` with `CovZ.PosSemidef`, `Cov_k`
invertible, and `k + 1 < p`, setting `T_k = (U_⊥ᵀ (Z - Zhat)) (U_kᵀ (Z - Zhat))†`, for any
`N : Matrix (Fin k) (Fin k) ℝ`:
1. `𝔼[‖T_k N‖₂] ≤ c_2^{tot}(CovZ, N)`, and
2. `𝔼[‖T_k N‖_F²] = c_F^{tot}(CovZ, N)`. -/
theorem lemma_6 {n m p k : ℕ} (D : FullSVD n m) (hkn : k ≤ n) (hkp : k + 1 < p)
    (Zhat : Matrix (Fin n) (Fin p) ℝ) {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hunit : IsUnit (projCovTop D k hkn CovZ)) (N : Matrix (Fin k) (Fin k) ℝ) :
    let μ := matrixNormalMeasure Zhat CovZ 1
    let T_k : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin (n - k)) (Fin k) ℝ := fun Z ↦
      tangentMatrix ((svdLeftTop D k hkn)ᵀ * (Z - Zhat)) ((svdLeftBot D k hkn)ᵀ * (Z - Zhat))
    Integrable (fun Z ↦ Matrix.spectralNorm (T_k Z * N)) μ ∧
      (∫ Z, Matrix.spectralNorm (T_k Z * N) ∂μ ≤ cTotSp D hkn p CovZ N) ∧
      Integrable (fun Z ↦ frobNorm (T_k Z * N) ^ 2) μ ∧
      (∫ Z, frobNorm (T_k Z * N) ^ 2 ∂μ = cTotF D hkn p CovZ N) := by
  intro μ T_k
  set K := projCovCross D k hkn CovZ * (projCovTop D k hkn CovZ)⁻¹
  set Ω_k : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin k) (Fin p) ℝ :=
    fun Z ↦ (svdLeftTop D k hkn)ᵀ * (Z - Zhat)
  set R : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin (n - k)) (Fin p) ℝ :=
    fun Z ↦ (svdLeftBot D k hkn)ᵀ * (Z - Zhat) - K * Ω_k Z
  obtain ⟨hΩ_law, hR_law, hind⟩ := hasLaw_svdBlocks_sub_matrixNormalMeasure D hkn Zhat hCov hunit
  let μ₁ := matrixNormalMeasure (0 : Matrix (Fin k) (Fin p) ℝ) (projCovTop D k hkn CovZ) 1
  let μ₂ := matrixNormalMeasure (0 : Matrix (Fin (n - k)) (Fin p) ℝ) (condCov D k hkn CovZ) 1
  have hprod_law : μ.map (fun Z ↦ (Ω_k Z, R Z)) = μ₁.prod μ₂ := by
    simpa only [hΩ_law.map_eq, hR_law.map_eq] using (hind.hasLaw_prod hΩ_law hR_law).map_eq
  have hCovTop_psd : (projCovTop D k hkn CovZ).PosSemidef := posSemidef_projCovTop D k hkn hCov
  have hcond_psd : (condCov D k hkn CovZ).PosSemidef := posSemidef_condCov D k hkn hCov hunit
  have hk_le_p : k ≤ p := by omega
  have hae_id : ∀ᵐ ω₁ ∂μ₁, ω₁ * ω₁.pinv = 1 :=
    ae_mul_pinv_eq_one_of_ae_rank μ₁ <| by
      simpa only [Fintype.card_fin] using
        ae_rank_eq_min_matrixNormalMeasure_of_posDef (n := Fin p) 0
          (posDef_projCovTop D k hkn hCov hunit) Matrix.PosDef.one |>.mono fun ω₁ h ↦ by
          simpa [min_eq_left hk_le_p] using h
  have hT_eq : ∀ Z, T_k Z * N = K * (Ω_k Z * (Ω_k Z).pinv) * N + R Z * ((Ω_k Z).pinv * N) := by
    intro Z; dsimp [T_k, R]; rw [tangentMatrix_def]
    calc ((svdLeftBot D k hkn)ᵀ * (Z - Zhat)) * (Ω_k Z).pinv * N
        = (K * Ω_k Z + ((svdLeftBot D k hkn)ᵀ * (Z - Zhat) - K * Ω_k Z)) *
            (Ω_k Z).pinv * N := by simp [add_sub_cancel]
      _ = K * (Ω_k Z * (Ω_k Z).pinv) * N +
            ((svdLeftBot D k hkn)ᵀ * (Z - Zhat) - K * Ω_k Z) * ((Ω_k Z).pinv * N) := by
          rw [Matrix.add_mul, Matrix.add_mul]; simp only [Matrix.mul_assoc]
  have hm_Ωk : Measurable Ω_k := measurable_matrix_mul_sub _ Zhat
  have hm_Ωp : Measurable fun Z : Matrix (Fin n) (Fin p) ℝ ↦ (svdLeftBot D k hkn)ᵀ * (Z - Zhat) :=
    measurable_matrix_mul_sub _ Zhat
  have hmeas_ΩR : Measurable (fun Z ↦ (Ω_k Z, R Z)) :=
    hm_Ωk.prodMk (measurable_matrix_sub hm_Ωp ((measurable_matrix_const_mul K).comp hm_Ωk))
  have hm_prod := measurable_lemma6_prod (p := p) K N
  let f_frob : Matrix (Fin k) (Fin p) ℝ × Matrix (Fin (n - k)) (Fin p) ℝ → ℝ :=
    fun q ↦ frobNorm (K * (q.1 * q.1.pinv) * N + q.2 * (q.1.pinv * N)) ^ 2
  let f_spec : Matrix (Fin k) (Fin p) ℝ × Matrix (Fin (n - k)) (Fin p) ℝ → ℝ :=
    fun q ↦ Matrix.spectralNorm (K * (q.1 * q.1.pinv) * N + q.2 * (q.1.pinv * N))
  have hm_frob : Measurable f_frob := (continuous_frobNorm.measurable.comp hm_prod).pow_const 2
  have hm_spec : Measurable f_spec := continuous_spectralNorm.measurable.comp hm_prod
  have hf_frob : (fun Z ↦ frobNorm (T_k Z * N) ^ 2) = fun Z ↦ f_frob (Ω_k Z, R Z) :=
    funext fun Z ↦ congrArg (fun M ↦ frobNorm M ^ 2) (hT_eq Z)
  have hf_spec : (fun Z ↦ Matrix.spectralNorm (T_k Z * N)) = fun Z ↦ f_spec (Ω_k Z, R Z) :=
    funext fun Z ↦ congrArg Matrix.spectralNorm (hT_eq Z)
  have hR_frob_sq : Integrable (fun ω₂ : Matrix (Fin (n - k)) (Fin p) ℝ ↦ frobNorm ω₂ ^ 2) μ₂ := by
    simpa [Matrix.mul_one] using (lemma_4_rect 0 hcond_psd (1 : Matrix (Fin p) (Fin p) ℝ)).2.2.1
  have hR_frob : Integrable (fun ω₂ : Matrix (Fin (n - k)) (Fin p) ℝ ↦ frobNorm ω₂) μ₂ :=
    ((memLp_two_iff_integrable_sq_norm continuous_frobNorm.aestronglyMeasurable).mpr
      (hR_frob_sq.congr (ae_of_all _ fun _ ↦
        by simp [Real.norm_of_nonneg (frobNorm_nonneg _)]))).integrable one_le_two
  obtain ⟨hint_L5_sq, hL5_sq_eq, hint_L5_sp, hL5_sp_le⟩ := lemma_5_rect hkp hCovTop_psd hunit N
  obtain ⟨hint_L5_frob1, hL5_frob1_le⟩ := lemma_5_frob_first_moment hkp hCovTop_psd hunit N
  have hae_prod_id : ∀ᵐ q ∂(μ₁.prod μ₂), q.1 * q.1.pinv = 1 := by
    rw [MeasureTheory.ae_iff]
    refine measure_mono_null (t := {ω₁ : Matrix (Fin k) (Fin p) ℝ | ω₁ * ω₁.pinv ≠ 1} ×ˢ Set.univ)
      (fun q hq ↦ ⟨hq, Set.mem_univ _⟩) ?_
    rw [Measure.prod_prod, MeasureTheory.ae_iff.mp hae_id, zero_mul]
  have hint_prod_frob : Integrable f_frob (μ₁.prod μ₂) := by
    refine ((integrable_const (2 * frobNorm (K * N) ^ 2)).add
      ((hint_L5_sq.mul_prod hR_frob_sq).const_mul 2)).mono' hm_frob.aestronglyMeasurable ?_
    filter_upwards [hae_prod_id] with q hq
    dsimp only [f_frob]; rw [Real.norm_of_nonneg (sq_nonneg _), hq, Matrix.mul_one]
    exact frobNorm_add_mul_sq_le (K * N) q.2 (q.1.pinv * N)
  have hint_prod_spec : Integrable f_spec (μ₁.prod μ₂) := by
    refine ((integrable_const (Matrix.spectralNorm (K * N))).add
      (hint_L5_frob1.mul_prod hR_frob)).mono' hm_spec.aestronglyMeasurable ?_
    filter_upwards [hae_prod_id] with q hq
    dsimp only [f_spec]; rw [Real.norm_of_nonneg (Matrix.spectralNorm_nonneg _), hq, Matrix.mul_one]
    exact spectralNorm_add_mul_le (K * N) q.2 (q.1.pinv * N)
  have hint_frob : Integrable (fun Z ↦ frobNorm (T_k Z * N) ^ 2) μ :=
    hf_frob ▸ (integrable_map_measure (g := f_frob) hm_frob.aestronglyMeasurable
      hmeas_ΩR.aemeasurable).mp (hprod_law ▸ hint_prod_frob)
  have hint_spec : Integrable (fun Z ↦ Matrix.spectralNorm (T_k Z * N)) μ :=
    hf_spec ▸ (integrable_map_measure (g := f_spec) hm_spec.aestronglyMeasurable
      hmeas_ΩR.aemeasurable).mp (hprod_law ▸ hint_prod_spec)
  have hsplit_eq : ∀ q : Matrix (Fin k) (Fin p) ℝ × Matrix (Fin (n - k)) (Fin p) ℝ,
      K * (q.1 * q.1.pinv) * N + q.2 * (q.1.pinv * N) = (K * q.1 + q.2) * (q.1.pinv * N) :=
    fun q ↦ by rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
  have hKω : ∀ᵐ ω₁ ∂μ₁, (K * ω₁) * (ω₁.pinv * N) = K * N := by
    filter_upwards [hae_id] with ω₁ hω₁
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc ω₁, hω₁, Matrix.one_mul]
  have hspec_le : ∫ Z, Matrix.spectralNorm (T_k Z * N) ∂μ ≤ cTotSp D hkn p CovZ N := by
    rw [hf_spec, ← integral_map (f := f_spec) hmeas_ΩR.aemeasurable hm_spec.aestronglyMeasurable,
      hprod_law, integral_prod _ hint_prod_spec]
    have hinner : ∀ᵐ ω₁ ∂μ₁, ∫ ω₂, f_spec (ω₁, ω₂) ∂μ₂ ≤ Matrix.spectralNorm (K * N) +
        Matrix.spectralNorm (CFC.sqrt (condCov D k hkn CovZ)) * frobNorm (ω₁.pinv * N) +
        frobNorm (CFC.sqrt (condCov D k hkn CovZ)) * Matrix.spectralNorm (ω₁.pinv * N) := by
      filter_upwards [hKω] with ω₁ h1
      simpa only [f_spec, hsplit_eq (ω₁, _), h1] using
        (lemma_4_rect_shift (K * ω₁) hcond_psd (ω₁.pinv * N)).1
    have hrhs1 : Integrable (fun ω₁ : Matrix (Fin k) (Fin p) ℝ ↦ Matrix.spectralNorm (K * N) +
        Matrix.spectralNorm (CFC.sqrt (condCov D k hkn CovZ)) * frobNorm (ω₁.pinv * N)) μ₁ :=
      (integrable_const _).add (hint_L5_frob1.const_mul _)
    have hrhs2 : Integrable (fun ω₁ : Matrix (Fin k) (Fin p) ℝ ↦
        frobNorm (CFC.sqrt (condCov D k hkn CovZ)) * Matrix.spectralNorm (ω₁.pinv * N)) μ₁ :=
      hint_L5_sp.const_mul _
    have hadd1 := integral_add hrhs1 hrhs2
    have hadd2 := integral_add (integrable_const (μ := μ₁) (Matrix.spectralNorm (K * N)))
      (hint_L5_frob1.const_mul (Matrix.spectralNorm (CFC.sqrt (condCov D k hkn CovZ))))
    rw [integral_const, probReal_univ, one_smul, integral_const_mul] at hadd2
    calc ∫ ω₁, ∫ ω₂, f_spec (ω₁, ω₂) ∂μ₂ ∂μ₁
        ≤ ∫ ω₁, (Matrix.spectralNorm (K * N) +
              Matrix.spectralNorm (CFC.sqrt (condCov D k hkn CovZ)) * frobNorm (ω₁.pinv * N) +
              frobNorm (CFC.sqrt (condCov D k hkn CovZ)) *
                Matrix.spectralNorm (ω₁.pinv * N)) ∂μ₁ :=
          integral_mono_ae hint_prod_spec.integral_prod_left (hrhs1.add hrhs2) hinner
      _ = Matrix.spectralNorm (K * N) + Matrix.spectralNorm (CFC.sqrt (condCov D k hkn CovZ)) *
            (∫ ω₁, frobNorm (ω₁.pinv * N) ∂μ₁) + frobNorm (CFC.sqrt (condCov D k hkn CovZ)) *
            (∫ ω₁, Matrix.spectralNorm (ω₁.pinv * N) ∂μ₁) := by
          rw [hadd1, hadd2, integral_const_mul]
      _ ≤ Matrix.spectralNorm (K * N) + Matrix.spectralNorm (CFC.sqrt (condCov D k hkn CovZ)) *
            (frobNorm (CFC.sqrt (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N)) /
              Real.sqrt ((p : ℝ) - k - 1)) + frobNorm (CFC.sqrt (condCov D k hkn CovZ)) *
            ((Real.exp 1 * Real.sqrt p / ((p : ℝ) - k)) *
              Real.sqrt (Matrix.spectralNorm (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N))) :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hL5_frob1_le
            (Matrix.spectralNorm_nonneg _))) (mul_le_mul_of_nonneg_left hL5_sp_le
            (frobNorm_nonneg _))
      _ = cTotSp D hkn p CovZ N := by
          have hBN : (Nᵀ * (projCovTop D k hkn CovZ)⁻¹ * N).PosSemidef := by
            simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
              (posDef_projCovTop D k hkn hCov hunit).inv.posSemidef.conjTranspose_mul_mul_same N
          rw [← spectralNorm_cfcSqrt_eq_sqrt hBN, cTotSp_def, cDepSp_def, cSp_def]
          simp only [K, Matrix.mul_assoc]; ring
  have hfrob_eq : ∫ Z, frobNorm (T_k Z * N) ^ 2 ∂μ = cTotF D hkn p CovZ N := by
    rw [hf_frob, ← integral_map (f := f_frob) hmeas_ΩR.aemeasurable hm_frob.aestronglyMeasurable,
      hprod_law, integral_prod _ hint_prod_frob]
    have hinner : ∀ᵐ ω₁ ∂μ₁, ∫ ω₂, f_frob (ω₁, ω₂) ∂μ₂ = frobNorm (K * N) ^ 2 +
        frobNorm (CFC.sqrt (condCov D k hkn CovZ)) ^ 2 * frobNorm (ω₁.pinv * N) ^ 2 := by
      filter_upwards [hKω] with ω₁ h1
      simpa only [f_frob, hsplit_eq (ω₁, _), h1] using
        (lemma_4_rect_shift (K * ω₁) hcond_psd (ω₁.pinv * N)).2
    rw [integral_congr_ae hinner,
      integral_add (integrable_const _) (hint_L5_sq.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hL5_sq_eq]
    have hp_sub : 0 ≤ (p : ℝ) - k - 1 := by
      have : (k : ℝ) + 1 < p := by exact_mod_cast hkp
      linarith
    rw [cTotF_def, cDepF_def, cF_def, div_pow, mul_pow, Real.sq_sqrt hp_sub]
    simp only [K, Matrix.mul_assoc]; ring
  exact ⟨hint_spec, hspec_le, hint_frob, hfrob_eq⟩

end Lemma6

end Papers.arxiv_2206_08793
