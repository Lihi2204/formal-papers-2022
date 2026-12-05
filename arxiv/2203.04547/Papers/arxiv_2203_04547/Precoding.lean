module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiamin Li, Qijun Pan, Zhenggang Wu,
   Pengcheng Zhu, Dongming Wang, Xiaohu You, "Spectral Efficiency of Unicast and Multigroup
   Multicast Transmission in Cell-free Distributed Massive MIMO Systems", arXiv:2203.04547 (v1),
   https://arxiv.org/abs/2203.04547. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04547.MulticastMoments
import Mathlib.Analysis.Matrix.PosDef

/-!
# Downlink Precoding Vectors (MRT, ZF, MMSE), Power Normalization, and MMSE Norm Disproof

Formalization of `JUAM.tex` Section III.A (Eqs. (8)--(14)):

* Estimated channel matrix `\hat{Q} = [\hat{C}, \hat{T}] ∈ ℂ^{NL × (U + M)}`.
* Unnormalized MRT, ZF, and MMSE precoding directions and Eq. (8) average-power-normalized
  precoding vectors `v_u^pre`, `w_m^pre`.
* Exact MRT norm identities and literal Eq. (10) equivalence.
* Literal Eq. (12) (ZF) and Eq. (14) (MMSE) precoding formulas.
* Exact MMSE regularization `PosDef`, pointwise PSD squared-norm bound
  `sqNorm₂ (a_j^MMSE) ≤ σ_dl^{-4} sqNorm₂ (col_j \hat{Q})`, strict positivity of the expected
  MMSE squared norm, exact Eq. (8) MMSE power normalization, and formal refutations of
  `JUAM.tex` Eqs. (13) and (14).

## Main declarations

* `Papers.arxiv_2203_04547.hatQ`, `Papers.arxiv_2203_04547.matrixCol`: composite channel
  estimate matrix `\hat{Q}` and column extractor.
* `Papers.arxiv_2203_04547.precodeDirMRT`, `Papers.arxiv_2203_04547.precodeDirZF`,
  `Papers.arxiv_2203_04547.precodeDirMMSE`, `Papers.arxiv_2203_04547.precodeDir`:
  unnormalized precoding directions.
* `Papers.arxiv_2203_04547.normalizedPrecoder`,
  `Papers.arxiv_2203_04547.unicastPrecode`,
  `Papers.arxiv_2203_04547.multicastPrecode`: Eq. (8) average-power-normalized precoders.
* `Papers.arxiv_2203_04547.sqNorm₂_precodeDirMMSE_le`,
  `Papers.arxiv_2203_04547.integral_sqNorm₂_unicastPrecodeDir_mmse_pos`,
  `Papers.arxiv_2203_04547.integral_sqNorm₂_multicastPrecodeDir_mmse_pos`: MMSE norm bounds.
* `Papers.arxiv_2203_04547.disproof_eq13_mmseNorm`,
  `Papers.arxiv_2203_04547.disproof_eq14_mmseLiteralPower`: formal disproofs of `JUAM.tex`
  Eqs. (13) and (14).

## Source correspondence

* `JUAM.tex` Section III.A (`\label{wgpre}` at lines 584--597, MRT at lines 603--621, ZF at
  lines 623--658, MMSE at lines 660--703).

## Formalization Notes

* `JUAM.tex:663, 674, 677, 691, 1453, 1562` write `\hat{Q}^H \hat{Q} + σ_dl^2 ⊗ I_{NL}`,
  which is dimensionally ill-typed whenever `NL ≠ M + U`; `precodeDirMMSE` uses the intended
  `(U + M) × (U + M)` Tikhonov regularization `\hat{Q}^H \hat{Q} + σ_dl^2 I_{U + M}`. Even under
  this well-typed regularization, Eqs. (13) and (14) are mathematically false (`disproof_eq13_*`,
  `disproof_eq14_*`).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2203_04547

/-! ### 1. Matrix Column Extractor and Composite Channel Estimate Matrix `hatQ` -/

/-- Column vector `[X]_j : Fin d → ℂ` of a matrix `X : Matrix (Fin d) (Fin k) ℂ`
(`JUAM.tex:631`). -/
@[expose] def matrixCol {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℂ) (j : Fin k) : Fin d → ℂ :=
  fun i ↦ X i j

lemma matrixCol_def {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℂ) (j : Fin k) (i : Fin d) :
    matrixCol X j i = X i j := rfl

lemma sqNorm₂_matrixCol_eq_re_conjTranspose_mul {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℂ)
    (j : Fin k) :
    sqNorm₂ (matrixCol X j) = ((Xᴴ * X) j j).re := by
  rw [sqNorm₂_eq_re_dotProduct]
  congr 1

lemma matrixCol_eq_mulVec_single {d k : ℕ} (X : Matrix (Fin d) (Fin k) ℂ) (j : Fin k) :
    matrixCol X j = X *ᵥ Pi.single j (1 : ℂ) := by
  ext i
  simp [matrixCol, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Composite estimated channel matrix `\hat{Q} = [\hat{C}, \hat{T}] ∈ ℂ^{NL × (U + M)}`
(`JUAM.tex:626-632`). -/
@[expose] noncomputable def hatQ {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
    (ω : UplinkSampleSpace N L U M K tau) : Matrix (Fin (N * L)) (Fin (U + M)) ℂ :=
  Matrix.of fun i j ↦
    (finSumFinEquiv.symm j).elim
      (fun u ↦ unicastChannelHat beta pUl sigmaUlSq Phi u ω i)
      (fun m ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i)

lemma hatQ_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ)
    (ω : UplinkSampleSpace N L U M K tau) :
    hatQ beta eta pUl qUl sigmaUlSq Phi ω =
      Matrix.of fun i j ↦
        (finSumFinEquiv.symm j).elim
          (fun u ↦ unicastChannelHat beta pUl sigmaUlSq Phi u ω i)
          (fun m ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i) := rfl

@[simp]
theorem hatQ_apply_castAdd {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (ω : UplinkSampleSpace N L U M K tau)
    (i : Fin (N * L)) (u : Fin U) :
    hatQ beta eta pUl qUl sigmaUlSq Phi ω i (Fin.castAdd M u) =
      unicastChannelHat beta pUl sigmaUlSq Phi u ω i := by
  simp [hatQ, finSumFinEquiv_symm_apply_castAdd]

@[simp]
theorem hatQ_apply_natAdd {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (ω : UplinkSampleSpace N L U M K tau)
    (i : Fin (N * L)) (m : Fin M) :
    hatQ beta eta pUl qUl sigmaUlSq Phi ω i (Fin.natAdd U m) =
      multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω i := by
  simp [hatQ, finSumFinEquiv_symm_apply_natAdd]

@[simp]
theorem matrixCol_hatQ_castAdd {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (ω : UplinkSampleSpace N L U M K tau)
    (u : Fin U) :
    matrixCol (hatQ beta eta pUl qUl sigmaUlSq Phi ω) (Fin.castAdd M u) =
      unicastChannelHat beta pUl sigmaUlSq Phi u ω := by
  ext i
  exact hatQ_apply_castAdd beta eta pUl qUl sigmaUlSq Phi ω i u

@[simp]
theorem matrixCol_hatQ_natAdd {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (ω : UplinkSampleSpace N L U M K tau)
    (m : Fin M) :
    matrixCol (hatQ beta eta pUl qUl sigmaUlSq Phi ω) (Fin.natAdd U m) =
      multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω := by
  ext i
  exact hatQ_apply_natAdd beta eta pUl qUl sigmaUlSq Phi ω i m

/-- Reconstruction of `\hat{Q}` as a measurable function of `(\hat{c}, \hat{t})`. -/
@[expose] noncomputable def hatQOfHatChannels {N L U M : ℕ}
    (p : (Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ)) :
    Matrix (Fin (N * L)) (Fin (U + M)) ℂ :=
  Matrix.of fun i j ↦ (finSumFinEquiv.symm j).elim (fun u ↦ p.1 u i) (fun m ↦ p.2 m i)

@[fun_prop]
theorem measurable_hatQOfHatChannels {N L U M : ℕ} :
    Measurable (hatQOfHatChannels (N := N) (L := L) (U := U) (M := M)) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  cases h : finSumFinEquiv.symm j with
  | inl u =>
    simp only [hatQOfHatChannels, Matrix.of_apply, h, Sum.elim_inl]
    exact (measurable_pi_apply i).comp ((measurable_pi_apply u).comp measurable_fst)
  | inr m =>
    simp only [hatQOfHatChannels, Matrix.of_apply, h, Sum.elim_inr]
    exact (measurable_pi_apply i).comp ((measurable_pi_apply m).comp measurable_snd)

theorem hatQ_eq_hatQOfHatChannels {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (ω : UplinkSampleSpace N L U M K tau) :
    hatQ beta eta pUl qUl sigmaUlSq Phi ω =
      hatQOfHatChannels
        (fun u ↦ unicastChannelHat beta pUl sigmaUlSq Phi u ω,
          fun m ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω) :=
  rfl

@[fun_prop]
theorem measurable_hatQ {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) :
    Measurable (hatQ (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq Phi) := by
  change Measurable (hatQOfHatChannels ∘ fun ω ↦
    (fun u ↦ unicastChannelHat beta pUl sigmaUlSq Phi u ω,
      fun m ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω))
  refine measurable_hatQOfHatChannels.comp ?_
  exact (Measurable.of_eval fun u ↦ measurable_unicastChannelHat beta pUl sigmaUlSq Phi u).prodMk
    (Measurable.of_eval fun m ↦ measurable_multicastGroupChannelHat eta qUl sigmaUlSq Phi m)

/-! ### 2. Unnormalized Precoding Directions and Eq. (8) Average-Power Normalization -/

/-- Unnormalized MRT precoding direction `\hat{a}_j^MRT = [\hat{Q}]_j` (`JUAM.tex:603`). -/
@[expose] def precodeDirMRT {d k : ℕ} (Q : Matrix (Fin d) (Fin k) ℂ) (j : Fin k) : Fin d → ℂ :=
  matrixCol Q j

lemma precodeDirMRT_def {d k : ℕ} (Q : Matrix (Fin d) (Fin k) ℂ) (j : Fin k) :
    precodeDirMRT Q j = matrixCol Q j := rfl

/-- Unnormalized ZF precoding direction `\hat{a}_j^ZF = [\hat{Q} (\hat{Q}^H \hat{Q})^{-1}]_j`
(`JUAM.tex:623-625`). -/
@[expose] noncomputable def precodeDirZF {d k : ℕ} (Q : Matrix (Fin d) (Fin k) ℂ) (j : Fin k) :
    Fin d → ℂ :=
  matrixCol (Q * (Qᴴ * Q)⁻¹) j

lemma precodeDirZF_def {d k : ℕ} (Q : Matrix (Fin d) (Fin k) ℂ) (j : Fin k) :
    precodeDirZF Q j = matrixCol (Q * (Qᴴ * Q)⁻¹) j := rfl

/-- Unnormalized MMSE precoding direction
`\hat{a}_j^MMSE = [\hat{Q} (\hat{Q}^H \hat{Q} + σ_dl^2 I)^{-1}]_j` (`JUAM.tex:661-664`,
using the intended `(U + M) × (U + M)` identity matrix). -/
@[expose] noncomputable def precodeDirMMSE {d k : ℕ} (sigmaDlSq : ℝ)
    (Q : Matrix (Fin d) (Fin k) ℂ) (j : Fin k) : Fin d → ℂ :=
  matrixCol (Q * (Qᴴ * Q + (sigmaDlSq : ℂ) • 1)⁻¹) j

lemma precodeDirMMSE_def {d k : ℕ} (sigmaDlSq : ℝ)
    (Q : Matrix (Fin d) (Fin k) ℂ) (j : Fin k) :
    precodeDirMMSE sigmaDlSq Q j = matrixCol (Q * (Qᴴ * Q + (sigmaDlSq : ℂ) • 1)⁻¹) j := rfl

/-- Dispatch of unnormalized precoding direction across `PrecodingScheme`. -/
@[expose] noncomputable def precodeDir (scheme : PrecodingScheme) {d k : ℕ} (sigmaDlSq : ℝ)
    (Q : Matrix (Fin d) (Fin k) ℂ) (j : Fin k) : Fin d → ℂ :=
  match scheme with
  | .mrt => precodeDirMRT Q j
  | .zf => precodeDirZF Q j
  | .mmse => precodeDirMMSE sigmaDlSq Q j

@[simp]
lemma precodeDir_mrt {d k : ℕ} (sigmaDlSq : ℝ) (Q : Matrix (Fin d) (Fin k) ℂ) (j : Fin k) :
    precodeDir .mrt sigmaDlSq Q j = precodeDirMRT Q j := rfl

@[simp]
lemma precodeDir_zf {d k : ℕ} (sigmaDlSq : ℝ) (Q : Matrix (Fin d) (Fin k) ℂ) (j : Fin k) :
    precodeDir .zf sigmaDlSq Q j = precodeDirZF Q j := rfl

@[simp]
lemma precodeDir_mmse {d k : ℕ} (sigmaDlSq : ℝ) (Q : Matrix (Fin d) (Fin k) ℂ) (j : Fin k) :
    precodeDir .mmse sigmaDlSq Q j = precodeDirMMSE sigmaDlSq Q j := rfl

@[fun_prop]
private lemma measurable_matrixCol_apply {d k : ℕ} (j : Fin k) :
    Measurable (fun Q : Matrix (Fin d) (Fin k) ℂ ↦ matrixCol Q j) :=
  Measurable.of_eval fun _ ↦ Matrix.measurable_apply

private lemma measurable_matrix_inv_local {k : ℕ} :
    Measurable (fun W : Matrix (Fin k) (Fin k) ℂ ↦ W⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

private lemma measurable_matrix_mul_local {d k : ℕ} :
    Measurable (fun p : Matrix (Fin d) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ ↦ p.1 * p.2) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun r _ ↦
    (Matrix.measurable_apply.comp measurable_fst).mul (Matrix.measurable_apply.comp measurable_snd)

private lemma measurable_conjTranspose_mul_local {d k : ℕ} :
    Measurable (fun Q : Matrix (Fin d) (Fin k) ℂ ↦ Qᴴ * Q) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.measurable_sum Finset.univ fun r _ ↦
    (continuous_star.measurable.comp Matrix.measurable_apply).mul Matrix.measurable_apply

@[fun_prop]
theorem measurable_precodeDir (scheme : PrecodingScheme) {d k : ℕ} (sigmaDlSq : ℝ)
    (j : Fin k) :
    Measurable (fun Q : Matrix (Fin d) (Fin k) ℂ ↦ precodeDir scheme sigmaDlSq Q j) := by
  cases scheme with
  | mrt => exact measurable_matrixCol_apply j
  | zf =>
    exact (measurable_matrixCol_apply j).comp (measurable_matrix_mul_local.comp
      (measurable_id.prodMk (measurable_matrix_inv_local.comp measurable_conjTranspose_mul_local)))
  | mmse =>
    have hadd : Measurable (fun W : Matrix (Fin k) (Fin k) ℂ ↦ W + (sigmaDlSq : ℂ) • 1) :=
      Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply.add measurable_const
    exact (measurable_matrixCol_apply j).comp (measurable_matrix_mul_local.comp
      (measurable_id.prodMk
        (measurable_matrix_inv_local.comp (hadd.comp measurable_conjTranspose_mul_local))))

/-- Unnormalized unicast precoding direction `\hat{a}_u^pre` (`JUAM.tex` Section III.A). -/
@[expose] noncomputable def unicastPrecodeDir (scheme : PrecodingScheme) {N L U M tau : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pUl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  precodeDir scheme sigmaDlSq (hatQ beta eta pUl qUl sigmaUlSq Phi ω) (Fin.castAdd M u)

lemma unicastPrecodeDir_def (scheme : PrecodingScheme) {N L U M tau : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pUl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) :
    unicastPrecodeDir scheme beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω =
      precodeDir scheme sigmaDlSq (hatQ beta eta pUl qUl sigmaUlSq Phi ω) (Fin.castAdd M u) :=
  rfl

/-- Unnormalized multicast precoding direction `\hat{a}_m^pre` (`JUAM.tex` Section III.A). -/
@[expose] noncomputable def multicastPrecodeDir (scheme : PrecodingScheme) {N L U M tau : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pUl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  precodeDir scheme sigmaDlSq (hatQ beta eta pUl qUl sigmaUlSq Phi ω) (Fin.natAdd U m)

lemma multicastPrecodeDir_def (scheme : PrecodingScheme) {N L U M tau : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pUl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) :
    multicastPrecodeDir scheme beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω =
      precodeDir scheme sigmaDlSq (hatQ beta eta pUl qUl sigmaUlSq Phi ω) (Fin.natAdd U m) :=
  rfl

@[fun_prop]
theorem measurable_unicastPrecodeDir (scheme : PrecodingScheme) {N L U M tau : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pUl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U) :
    Measurable (unicastPrecodeDir scheme (N := N) (L := L) (U := U) (M := M) (K := K)
      (tau := tau) beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u) :=
  (measurable_precodeDir scheme sigmaDlSq (Fin.castAdd M u)).comp
    (measurable_hatQ beta eta pUl qUl sigmaUlSq Phi)

@[fun_prop]
theorem measurable_multicastPrecodeDir (scheme : PrecodingScheme) {N L U M tau : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pUl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) :
    Measurable (multicastPrecodeDir scheme (N := N) (L := L) (U := U) (M := M) (K := K)
      (tau := tau) beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m) :=
  (measurable_precodeDir scheme sigmaDlSq (Fin.natAdd U m)).comp
    (measurable_hatQ beta eta pUl qUl sigmaUlSq Phi)

/-- Eq. (8) average-power-normalized precoding vector
`√P_dl * â(ω) / √𝔼[‖â‖₂²]` (`JUAM.tex` Eq. (8)). -/
@[expose] noncomputable def normalizedPrecoder {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (pPower : ℝ) (a : Ω → Fin d → ℂ) (μ : Measure Ω) (ω : Ω) : Fin d → ℂ :=
  ((Real.sqrt pPower / Real.sqrt (∫ ω', sqNorm₂ (a ω') ∂μ) : ℝ) : ℂ) • a ω

lemma normalizedPrecoder_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (pPower : ℝ) (a : Ω → Fin d → ℂ) (μ : Measure Ω) (ω : Ω) :
    normalizedPrecoder pPower a μ ω =
      ((Real.sqrt pPower / Real.sqrt (∫ ω', sqNorm₂ (a ω') ∂μ) : ℝ) : ℂ) • a ω := rfl

@[fun_prop]
theorem measurable_normalizedPrecoder {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (pPower : ℝ)
    {a : Ω → Fin d → ℂ} (ha : Measurable a) (μ : Measure Ω) :
    Measurable (normalizedPrecoder pPower a μ) := by
  unfold normalizedPrecoder
  exact ha.const_smul ((Real.sqrt pPower / Real.sqrt (∫ ω', sqNorm₂ (a ω') ∂μ) : ℝ) : ℂ)

theorem integral_sqNorm₂_normalizedPrecoder {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {pPower : ℝ} (hp : 0 ≤ pPower) {a : Ω → Fin d → ℂ} {μ : Measure Ω}
    (ha_pos : 0 < ∫ ω, sqNorm₂ (a ω) ∂μ) :
    ∫ ω, sqNorm₂ (normalizedPrecoder pPower a μ ω) ∂μ = pPower := by
  let denom := ∫ ω, sqNorm₂ (a ω) ∂μ
  have hden_ne : denom ≠ 0 := ha_pos.ne'
  have hnorm : ‖((Real.sqrt pPower / Real.sqrt denom : ℝ) : ℂ)‖ ^ 2 = pPower / denom := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hp,
      Real.sq_sqrt ha_pos.le]
  simp only [normalizedPrecoder, sqNorm₂_smul, integral_const_mul]
  rw [hnorm]
  exact div_mul_cancel₀ pPower hden_ne

/-- Eq. (8)-normalized unicast precoder `v_u^pre` (`JUAM.tex:584-597`). -/
@[expose] noncomputable def unicastPrecode (scheme : PrecodingScheme) {N L U M tau : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pUl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ) (pDl : Fin U → ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  normalizedPrecoder (pDl u)
    (unicastPrecodeDir scheme beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u)
    (uplinkMeasure N L U M tau K sigmaUlSq) ω

lemma unicastPrecode_def (scheme : PrecodingScheme) {N L U M tau : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pUl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ) (pDl : Fin U → ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) :
    unicastPrecode scheme beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω =
      normalizedPrecoder (pDl u)
        (unicastPrecodeDir scheme beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u)
        (uplinkMeasure N L U M tau K sigmaUlSq) ω := rfl

/-- Eq. (8)-normalized multicast precoder `w_m^pre` (`JUAM.tex:584-595`). -/
@[expose] noncomputable def multicastPrecode (scheme : PrecodingScheme) {N L U M tau : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pUl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ) (qDl : Fin M → ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  normalizedPrecoder (qDl m)
    (multicastPrecodeDir scheme beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m)
    (uplinkMeasure N L U M tau K sigmaUlSq) ω

lemma multicastPrecode_def (scheme : PrecodingScheme) {N L U M tau : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pUl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ) (qDl : Fin M → ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) :
    multicastPrecode scheme beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m ω =
      normalizedPrecoder (qDl m)
        (multicastPrecodeDir scheme beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m)
        (uplinkMeasure N L U M tau K sigmaUlSq) ω := rfl

@[fun_prop]
theorem measurable_unicastPrecode (scheme : PrecodingScheme) {N L U M tau : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pUl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ) (pDl : Fin U → ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U) :
    Measurable (unicastPrecode scheme (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u) :=
  measurable_normalizedPrecoder (pDl u)
    (measurable_unicastPrecodeDir scheme beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u)
    (uplinkMeasure N L U M tau K sigmaUlSq)

@[fun_prop]
theorem measurable_multicastPrecode (scheme : PrecodingScheme) {N L U M tau : ℕ}
    {K : Fin M → ℕ} (beta : Fin N → Fin U → ℝ)
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (pUl : Fin U → ℝ)
    (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ) (qDl : Fin M → ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) :
    Measurable (multicastPrecode scheme (N := N) (L := L) (U := U) (M := M) (K := K)
      (tau := tau) beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m) :=
  measurable_normalizedPrecoder (qDl m)
    (measurable_multicastPrecodeDir scheme beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m)
    (uplinkMeasure N L U M tau K sigmaUlSq)

/-! ### 3. MRT Precoders and Exact Eq. (9)--(10) Identities -/

@[simp]
theorem unicastPrecodeDir_mrt_eq {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) :
    unicastPrecodeDir .mrt beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω =
      unicastChannelHat beta pUl sigmaUlSq Phi u ω := by
  simp [unicastPrecodeDir, precodeDir, precodeDirMRT]

@[simp]
theorem multicastPrecodeDir_mrt_eq {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) :
    multicastPrecodeDir .mrt beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω =
      multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω := by
  simp [multicastPrecodeDir, precodeDir, precodeDirMRT]

/-- `JUAM.tex` Eq. (9) (unicast): `𝔼[‖â_u^MRT‖²] = L θ_u`. -/
theorem integral_sqNorm₂_unicastPrecodeDir_mrt {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {sigmaUlSq : ℝ} (sigmaDlSq : ℝ)
    (hβ : ∀ n u, 0 ≤ beta n u) (hp : ∀ u, 0 ≤ pUl u) (hσ : 0 < sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (u : Fin U) :
    ∫ ω, sqNorm₂ (unicastPrecodeDir .mrt (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω)
        ∂uplinkMeasure N L U M tau K sigmaUlSq =
      (L : ℝ) * thetaSum tau pUl sigmaUlSq beta u := by
  simp_rw [unicastPrecodeDir_mrt_eq]
  exact integral_sqNorm₂_unicastChannelHat hβ hp hσ hPhi u

/-- `JUAM.tex` Eq. (9) (multicast): `𝔼[‖â_m^MRT‖²] = L υ_m`. -/
theorem integral_sqNorm₂_multicastPrecodeDir_mrt {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {sigmaUlSq : ℝ} (sigmaDlSq : ℝ)
    (hη : ∀ m k n, 0 ≤ eta m k n) (hq : ∀ m k, 0 ≤ qUl m k) (hσ : 0 < sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (m : Fin M) :
    ∫ ω, sqNorm₂ (multicastPrecodeDir .mrt (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω)
        ∂uplinkMeasure N L U M tau K sigmaUlSq =
      (L : ℝ) * upsilonSum tau qUl sigmaUlSq eta m := by
  simp_rw [multicastPrecodeDir_mrt_eq]
  exact integral_sqNorm₂_multicastGroupChannelHat hη hq hσ hPhi m

/-- `JUAM.tex` Eq. (10) (unicast): `v_u^MRT = √(p_{dl,u} / (L θ_u)) \hat{c}_u`. -/
theorem unicastPrecode_mrt_eq {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {sigmaUlSq : ℝ}
    (sigmaDlSq : ℝ) {pDl : Fin U → ℝ} (hpDl : ∀ u, 0 ≤ pDl u)
    (hβ : ∀ n u, 0 ≤ beta n u) (hp : ∀ u, 0 ≤ pUl u) (hσ : 0 < sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) :
    unicastPrecode .mrt beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω =
      (Real.sqrt (pDl u / ((L : ℝ) * thetaSum tau pUl sigmaUlSq beta u)) : ℂ) •
        unicastChannelHat beta pUl sigmaUlSq Phi u ω := by
  rw [unicastPrecode, normalizedPrecoder,
    integral_sqNorm₂_unicastPrecodeDir_mrt sigmaDlSq hβ hp hσ hPhi u,
    unicastPrecodeDir_mrt_eq, Real.sqrt_div (hpDl u)]

/-- `JUAM.tex` Eq. (10) (multicast): `w_m^MRT = √(q_{dl,m} / (L υ_m)) \hat{t}_m`. -/
theorem multicastPrecode_mrt_eq {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {sigmaUlSq : ℝ}
    (sigmaDlSq : ℝ) {qDl : Fin M → ℝ} (hqDl : ∀ m, 0 ≤ qDl m)
    (hη : ∀ m k n, 0 ≤ eta m k n) (hq : ∀ m k, 0 ≤ qUl m k) (hσ : 0 < sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) :
    multicastPrecode .mrt beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m ω =
      (Real.sqrt (qDl m / ((L : ℝ) * upsilonSum tau qUl sigmaUlSq eta m)) : ℂ) •
        multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω := by
  rw [multicastPrecode, normalizedPrecoder,
    integral_sqNorm₂_multicastPrecodeDir_mrt sigmaDlSq hη hq hσ hPhi m,
    multicastPrecodeDir_mrt_eq, Real.sqrt_div (hqDl m)]

theorem integral_sqNorm₂_unicastPrecode_mrt {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (u : Fin U) :
    ∫ ω, sqNorm₂ (unicastPrecode .mrt (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω)
        ∂uplinkMeasure N L U M tau K sigmaUlSq =
      pDl u := by
  rcases hH with ⟨hN, hL, _, _, _, htau_ge, _, _, hβ, _, hpUl, hpDl, _, _, hσUl, _, hPhi⟩
  have htau : 0 < tau := by omega
  have hθ_pos : 0 < (L : ℝ) * thetaSum tau pUl sigmaUlSq beta u :=
    mul_pos (Nat.cast_pos.mpr hL)
      (thetaSum_pos hN htau hpUl hσUl (fun n u ↦ hβ n u) u)
  refine integral_sqNorm₂_normalizedPrecoder (hpDl u).le ?_
  rw [integral_sqNorm₂_unicastPrecodeDir_mrt sigmaDlSq (fun n u ↦ (hβ n u).le)
    (fun u ↦ (hpUl u).le) hσUl hPhi u]
  exact hθ_pos

theorem integral_sqNorm₂_multicastPrecode_mrt {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (m : Fin M) :
    ∫ ω, sqNorm₂ (multicastPrecode .mrt (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m ω)
        ∂uplinkMeasure N L U M tau K sigmaUlSq =
      qDl m := by
  rcases hH with ⟨hN, hL, _, _, hK, htau_ge, _, _, _, hη, _, _, hqUl, hqDl, hσUl, _, hPhi⟩
  have htau : 0 < tau := by omega
  have hυ_pos : 0 < (L : ℝ) * upsilonSum tau qUl sigmaUlSq eta m :=
    mul_pos (Nat.cast_pos.mpr hL)
      (upsilonSum_pos hN htau hK hqUl hσUl (fun m k n ↦ hη m k n) m)
  refine integral_sqNorm₂_normalizedPrecoder (hqDl m).le ?_
  rw [integral_sqNorm₂_multicastPrecodeDir_mrt sigmaDlSq (fun m k n ↦ (hη m k n).le)
    (fun m k ↦ (hqUl m k).le) hσUl hPhi m]
  exact hυ_pos

/-! ### 4. Paper's Literal Eq. (12) (ZF) and Eq. (14) (MMSE) Precoders -/

/-- Literal Eq. (12) unicast ZF precoder from `JUAM.tex:653-658`:
`√(A p_{dl,u} θ_u) [\hat{Q} (\hat{Q}^H \hat{Q})^{-1}]_u`, where `A = NL - M - U`. -/
@[expose] noncomputable def unicastPrecodeZFLit {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (pDl : Fin U → ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  (Real.sqrt (((N * L - M - U : ℕ) : ℝ) * pDl u * thetaSum tau pUl sigmaUlSq beta u) : ℂ) •
    unicastPrecodeDir .zf beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω

lemma unicastPrecodeZFLit_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (pDl : Fin U → ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) :
    unicastPrecodeZFLit beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω =
      (Real.sqrt (((N * L - M - U : ℕ) : ℝ) * pDl u *
          thetaSum tau pUl sigmaUlSq beta u) : ℂ) •
        unicastPrecodeDir .zf beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω := rfl

/-- Literal Eq. (12) multicast ZF precoder from `JUAM.tex:653-658`:
`√(A q_{dl,m} υ_m) [\hat{Q} (\hat{Q}^H \hat{Q})^{-1}]_{U+m}`. -/
@[expose] noncomputable def multicastPrecodeZFLit {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (qDl : Fin M → ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  (Real.sqrt (((N * L - M - U : ℕ) : ℝ) * qDl m * upsilonSum tau qUl sigmaUlSq eta m) : ℂ) •
    multicastPrecodeDir .zf beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω

lemma multicastPrecodeZFLit_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (qDl : Fin M → ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) :
    multicastPrecodeZFLit beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m ω =
      (Real.sqrt (((N * L - M - U : ℕ) : ℝ) * qDl m *
          upsilonSum tau qUl sigmaUlSq eta m) : ℂ) •
        multicastPrecodeDir .zf beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω := rfl

/-- Literal Eq. (14) unicast MMSE precoder from `JUAM.tex:687-703`:
`√(p_{dl,u} (A θ_u + σ_dl^2)^2 / (A θ_u)) [\hat{Q} (\hat{Q}^H \hat{Q} + σ_dl^2 I)^{-1}]_u`. -/
@[expose] noncomputable def unicastPrecodeMMSELit {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (pDl : Fin U → ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  let A : ℝ := (N * L - M - U : ℕ)
  let θu := thetaSum tau pUl sigmaUlSq beta u
  (Real.sqrt (pDl u * (A * θu + sigmaDlSq) ^ 2 / (A * θu)) : ℂ) •
    unicastPrecodeDir .mmse beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω

lemma unicastPrecodeMMSELit_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (pDl : Fin U → ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) :
    unicastPrecodeMMSELit beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω =
      (Real.sqrt (pDl u * (((N * L - M - U : ℕ) : ℝ) *
          thetaSum tau pUl sigmaUlSq beta u + sigmaDlSq) ^ 2 /
        (((N * L - M - U : ℕ) : ℝ) * thetaSum tau pUl sigmaUlSq beta u)) : ℂ) •
        unicastPrecodeDir .mmse beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω := rfl

/-- Literal Eq. (14) multicast MMSE precoder from `JUAM.tex:687-693`:
`√(q_{dl,m} (A υ_m + σ_dl^2)^2 / (A υ_m)) [\hat{Q} (\hat{Q}^H \hat{Q} + σ_dl^2 I)^{-1}]_{U+m}`. -/
@[expose] noncomputable def multicastPrecodeMMSELit {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (qDl : Fin M → ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  let A : ℝ := (N * L - M - U : ℕ)
  let υm := upsilonSum tau qUl sigmaUlSq eta m
  (Real.sqrt (qDl m * (A * υm + sigmaDlSq) ^ 2 / (A * υm)) : ℂ) •
    multicastPrecodeDir .mmse beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω

lemma multicastPrecodeMMSELit_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (qDl : Fin M → ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) :
    multicastPrecodeMMSELit beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m ω =
      (Real.sqrt (qDl m * (((N * L - M - U : ℕ) : ℝ) *
          upsilonSum tau qUl sigmaUlSq eta m + sigmaDlSq) ^ 2 /
        (((N * L - M - U : ℕ) : ℝ) * upsilonSum tau qUl sigmaUlSq eta m)) : ℂ) •
        multicastPrecodeDir .mmse beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω := rfl

@[fun_prop]
theorem measurable_unicastPrecodeZFLit {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (pDl : Fin U → ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U) :
    Measurable (unicastPrecodeZFLit (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u) := by
  unfold unicastPrecodeZFLit
  exact (measurable_unicastPrecodeDir (L := L) .zf beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u
    ).const_smul (Real.sqrt (((N * L - M - U : ℕ) : ℝ) * pDl u *
      thetaSum tau pUl sigmaUlSq beta u) : ℂ)

@[fun_prop]
theorem measurable_multicastPrecodeZFLit {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (qDl : Fin M → ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) :
    Measurable (multicastPrecodeZFLit (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m) := by
  unfold multicastPrecodeZFLit
  exact (measurable_multicastPrecodeDir (L := L) .zf beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m
    ).const_smul (Real.sqrt (((N * L - M - U : ℕ) : ℝ) * qDl m *
      upsilonSum tau qUl sigmaUlSq eta m) : ℂ)

@[fun_prop]
theorem measurable_unicastPrecodeMMSELit {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (pDl : Fin U → ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U) :
    Measurable (unicastPrecodeMMSELit (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u) := by
  unfold unicastPrecodeMMSELit
  exact (measurable_unicastPrecodeDir (L := L) .mmse beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u
    ).const_smul (Real.sqrt (pDl u * (((N * L - M - U : ℕ) : ℝ) *
      thetaSum tau pUl sigmaUlSq beta u + sigmaDlSq) ^ 2 /
      (((N * L - M - U : ℕ) : ℝ) * thetaSum tau pUl sigmaUlSq beta u)) : ℂ)

@[fun_prop]
theorem measurable_multicastPrecodeMMSELit {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    (pUl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (sigmaUlSq sigmaDlSq : ℝ)
    (qDl : Fin M → ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) :
    Measurable (multicastPrecodeMMSELit (N := N) (L := L) (U := U) (M := M) (K := K)
      (tau := tau) beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m) := by
  unfold multicastPrecodeMMSELit
  exact (measurable_multicastPrecodeDir (L := L) .mmse beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m
    ).const_smul (Real.sqrt (qDl m * (((N * L - M - U : ℕ) : ℝ) *
      upsilonSum tau qUl sigmaUlSq eta m + sigmaDlSq) ^ 2 /
      (((N * L - M - U : ℕ) : ℝ) * upsilonSum tau qUl sigmaUlSq eta m)) : ℂ)

/-! ### 5. Algebraic ZF Norm Identity and MMSE PSD Norm Analysis -/

/-- When `(Qᴴ * Q).det` is a unit, the Gram matrix product `Qᴴ * (Q * (Qᴴ * Q)⁻¹)` is `1`
and `sqNorm₂ (precodeDirZF Q j) = ((Qᴴ * Q)⁻¹ j j).re`. -/
theorem conjTranspose_mul_precodeDirZF {d k : ℕ} {Q : Matrix (Fin d) (Fin k) ℂ}
    (hdet : IsUnit (Qᴴ * Q).det) (j j' : Fin k) :
    star (matrixCol Q j) ⬝ᵥ precodeDirZF Q j' = if j = j' then 1 else 0 := by
  have hid : Qᴴ * (Q * (Qᴴ * Q)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]
  have hent := congrFun (congrFun hid j) j'
  simpa [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, matrixCol,
    precodeDirZF] using hent

theorem sqNorm₂_precodeDirZF_eq {d k : ℕ} {Q : Matrix (Fin d) (Fin k) ℂ}
    (hdet : IsUnit (Qᴴ * Q).det) (j : Fin k) :
    sqNorm₂ (precodeDirZF Q j) = ((Qᴴ * Q)⁻¹ j j).re := by
  let G := Qᴴ * Q
  have hG_herm : Gᴴ = G := (Matrix.posSemidef_conjTranspose_mul_self Q).isHermitian.eq
  have hGi_herm : (G⁻¹)ᴴ = G⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hG_herm]
  have hprod : (Q * G⁻¹)ᴴ * (Q * G⁻¹) = G⁻¹ := by
    calc (Q * G⁻¹)ᴴ * (Q * G⁻¹) = (G⁻¹)ᴴ * Qᴴ * (Q * G⁻¹) := by rw [Matrix.conjTranspose_mul]
      _ = (G⁻¹)ᴴ * (Qᴴ * Q) * G⁻¹ := by simp only [Matrix.mul_assoc]
      _ = G⁻¹ * G * G⁻¹ := by rw [hGi_herm]
      _ = G⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  calc sqNorm₂ (precodeDirZF Q j) = (((Q * G⁻¹)ᴴ * (Q * G⁻¹)) j j).re :=
        sqNorm₂_matrixCol_eq_re_conjTranspose_mul (Q * G⁻¹) j
    _ = ((Qᴴ * Q)⁻¹ j j).re := by rw [hprod]

theorem posDef_gram_add_sigma {d k : ℕ} (Q : Matrix (Fin d) (Fin k) ℂ)
    {sigmaDlSq : ℝ} (hσ : 0 < sigmaDlSq) :
    (Qᴴ * Q + (sigmaDlSq : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).PosDef := by
  have hG : (Qᴴ * Q).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Q
  have hσ_eq : (sigmaDlSq : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) =
      sigmaDlSq • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    ext i j; simp [Complex.real_smul]
  rw [hσ_eq]
  exact Matrix.PosDef.posSemidef_add hG (Matrix.PosDef.one.smul hσ)

theorem isUnit_det_gram_add_sigma {d k : ℕ} (Q : Matrix (Fin d) (Fin k) ℂ)
    {sigmaDlSq : ℝ} (hσ : 0 < sigmaDlSq) :
    IsUnit (Qᴴ * Q + (sigmaDlSq : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_gram_add_sigma Q hσ).isUnit

/-- Pointwise PSD upper bound on the MMSE precoding direction:
`‖a_j^MMSE‖₂² ≤ σ_dl^{-4} ‖[\hat{Q}]_j‖₂²` for every realization `Q`. -/
theorem sqNorm₂_precodeDirMMSE_le {d k : ℕ} {sigmaDlSq : ℝ} (hσ : 0 < sigmaDlSq)
    (Q : Matrix (Fin d) (Fin k) ℂ) (j : Fin k) :
    sqNorm₂ (precodeDirMMSE sigmaDlSq Q j) ≤ (sigmaDlSq⁻¹) ^ 2 * sqNorm₂ (matrixCol Q j) := by
  let G := Qᴴ * Q
  let R := G + (sigmaDlSq : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)
  have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Q
  have hG_herm : Gᴴ = G := hG.isHermitian.eq
  have hR : R.PosDef := posDef_gram_add_sigma Q hσ
  have hR_det : IsUnit R.det := isUnit_det_gram_add_sigma Q hσ
  have hR_herm : Rᴴ = R := hR.isHermitian.eq
  have hRi_herm : (R⁻¹)ᴴ = R⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hR_herm]
  have hRRi : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hR_det
  have hRiR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hR_det
  have hMMSE_sq : sqNorm₂ (precodeDirMMSE sigmaDlSq Q j) = ((R⁻¹ * G * R⁻¹) j j).re := by
    have hprod : (Q * R⁻¹)ᴴ * (Q * R⁻¹) = R⁻¹ * G * R⁻¹ := by
      calc (Q * R⁻¹)ᴴ * (Q * R⁻¹) = (R⁻¹)ᴴ * Qᴴ * (Q * R⁻¹) := by rw [Matrix.conjTranspose_mul]
        _ = (R⁻¹)ᴴ * (Qᴴ * Q) * R⁻¹ := by simp only [Matrix.mul_assoc]
        _ = R⁻¹ * G * R⁻¹ := by rw [hRi_herm]
    calc sqNorm₂ (precodeDirMMSE sigmaDlSq Q j) = (((Q * R⁻¹)ᴴ * (Q * R⁻¹)) j j).re :=
          sqNorm₂_matrixCol_eq_re_conjTranspose_mul (Q * R⁻¹) j
      _ = ((R⁻¹ * G * R⁻¹) j j).re := by rw [hprod]
  let c : ℝ := (sigmaDlSq⁻¹) ^ 2
  let D : Matrix (Fin k) (Fin k) ℂ := c • G - R⁻¹ * G * R⁻¹
  let M : Matrix (Fin k) (Fin k) ℂ := R * D * R
  have hM_eq : M = (c • (G * G * G)) + ((2 * sigmaDlSq⁻¹ : ℝ) • (G * G)) := by
    have hc_mul : ((c : ℂ) * (sigmaDlSq : ℂ) ^ 2) = 1 := by
      dsimp only [c]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
      exact_mod_cast (by field_simp [hσ.ne'] : (sigmaDlSq⁻¹) ^ 2 * sigmaDlSq ^ 2 = 1)
    have hc2_mul : ((c : ℂ) * ((2 : ℂ) * (sigmaDlSq : ℂ))) = ((2 * sigmaDlSq⁻¹ : ℝ) : ℂ) := by
      dsimp only [c]
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      exact_mod_cast (by field_simp [hσ.ne'] :
        (sigmaDlSq⁻¹) ^ 2 * (2 * sigmaDlSq) = 2 * sigmaDlSq⁻¹)
    have hsmul_c : ∀ X : Matrix (Fin k) (Fin k) ℂ, c • X = (c : ℂ) • X := fun X ↦ by
      ext a b; simp [Complex.real_smul]
    have hsmul_2 : ∀ X : Matrix (Fin k) (Fin k) ℂ,
        (2 * sigmaDlSq⁻¹ : ℝ) • X = ((2 * sigmaDlSq⁻¹ : ℝ) : ℂ) • X := fun X ↦ by
      ext a b; simp [Complex.real_smul]
    have hRGR : R * G * R = G * G * G + ((2 : ℂ) * (sigmaDlSq : ℂ)) • (G * G) +
        ((sigmaDlSq : ℂ) ^ 2) • G := by
      simp only [R, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    calc M = R * (c • G - R⁻¹ * G * R⁻¹) * R := rfl
      _ = (c : ℂ) • (R * G * R) - (R * R⁻¹) * G * (R⁻¹ * R) := by
          rw [hsmul_c]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]
      _ = (c : ℂ) • (R * G * R) - G := by
          rw [hRRi, hRiR, Matrix.one_mul, Matrix.mul_one]
      _ = (c : ℂ) • (G * G * G) + ((c : ℂ) * ((2 : ℂ) * (sigmaDlSq : ℂ))) • (G * G) +
            ((c : ℂ) * (sigmaDlSq : ℂ) ^ 2) • G - G := by
          rw [hRGR, smul_add, smul_add, smul_smul, smul_smul]
      _ = c • (G * G * G) + (2 * sigmaDlSq⁻¹ : ℝ) • (G * G) := by
          rw [hc_mul, hc2_mul, one_smul, add_sub_cancel_right, hsmul_c, hsmul_2]
  have hG3 : (G * G * G).PosSemidef := by
    simpa [hG_herm] using hG.conjTranspose_mul_mul_same G
  have hG2 : (G * G).PosSemidef := by
    simpa [hG_herm] using Matrix.posSemidef_conjTranspose_mul_self G
  have hM : M.PosSemidef := by
    rw [hM_eq]
    exact (hG3.smul (sq_nonneg _)).add (hG2.smul (by positivity))
  have hD : D.PosSemidef := by
    have hDeq : D = (R⁻¹)ᴴ * M * R⁻¹ := by
      calc D = (R⁻¹ * R) * D * (R * R⁻¹) := by rw [hRiR, hRRi, Matrix.one_mul, Matrix.mul_one]
        _ = (R⁻¹)ᴴ * M * R⁻¹ := by rw [hRi_herm]; simp only [M, Matrix.mul_assoc]
    rw [hDeq]
    exact hM.conjTranspose_mul_mul_same R⁻¹
  have hdiag : 0 ≤ (D j j).re := (RCLike.nonneg_iff.mp (hD.diag_nonneg (i := j))).1
  have hDre : (D j j).re = c * (G j j).re - ((R⁻¹ * G * R⁻¹) j j).re := by
    simp [D, Complex.real_smul]
  rw [hMMSE_sq, sqNorm₂_matrixCol_eq_re_conjTranspose_mul]
  linarith

private lemma precodeDirMMSE_eq_zero_imp_col_eq_zero {d k : ℕ} {sigmaDlSq : ℝ} (hσ : 0 < sigmaDlSq)
    {Q : Matrix (Fin d) (Fin k) ℂ} {j : Fin k} (hzero : precodeDirMMSE sigmaDlSq Q j = 0) :
    matrixCol Q j = 0 := by
  let G := Qᴴ * Q
  let R := G + (sigmaDlSq : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)
  let v : Fin k → ℂ := fun r ↦ R⁻¹ r j
  have hR_det : IsUnit R.det := isUnit_det_gram_add_sigma Q hσ
  have hQv : Q *ᵥ v = 0 := by
    ext i
    have hi := congrFun hzero i
    simpa [precodeDirMMSE, matrixCol, Matrix.mul_apply, Matrix.mulVec, dotProduct, v, G, R]
      using hi
  have hGv : G *ᵥ v = 0 := by
    calc G *ᵥ v = Qᴴ *ᵥ (Q *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hQv, Matrix.mulVec_zero]
  have hRv : R *ᵥ v = Pi.single j (1 : ℂ) := by
    ext i
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv R hR_det) i) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, v,
      eq_comm] using hmul
  have hcv : (sigmaDlSq : ℂ) • v = Pi.single j (1 : ℂ) := by
    calc (sigmaDlSq : ℂ) • v = G *ᵥ v + (sigmaDlSq : ℂ) • v := by rw [hGv, zero_add]
      _ = R *ᵥ v := by
          ext i
          simp [R, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = Pi.single j (1 : ℂ) := hRv
  have hσc : (sigmaDlSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hv_eq : v = ((sigmaDlSq : ℂ)⁻¹) • Pi.single j (1 : ℂ) := by
    calc v = ((sigmaDlSq : ℂ)⁻¹ * (sigmaDlSq : ℂ)) • v := by rw [inv_mul_cancel₀ hσc, one_smul]
      _ = (sigmaDlSq : ℂ)⁻¹ • ((sigmaDlSq : ℂ) • v) := (smul_smul _ _ _).symm
      _ = (sigmaDlSq : ℂ)⁻¹ • Pi.single j (1 : ℂ) := by rw [hcv]
  have hsmul_col : (sigmaDlSq : ℂ)⁻¹ • matrixCol Q j = 0 := by
    rw [matrixCol_eq_mulVec_single, ← Matrix.mulVec_smul, ← hv_eq]
    exact hQv
  exact (smul_eq_zero.mp hsmul_col).resolve_left (inv_ne_zero hσc)

theorem integrable_sqNorm₂_unicastPrecodeDir_mmse {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    {pUl : Fin U → ℝ} (qUl : (m : Fin M) → Fin (K m) → ℝ) {sigmaUlSq sigmaDlSq : ℝ}
    (hβ : ∀ n u, 0 ≤ beta n u) (hp : ∀ u, 0 ≤ pUl u) (hσUl : 0 < sigmaUlSq)
    (hσDl : 0 < sigmaDlSq) {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1)
    (u : Fin U) :
    Integrable (fun ω ↦ sqNorm₂ (unicastPrecodeDir .mmse (N := N) (L := L) (U := U) (M := M)
      (K := K) (tau := tau) beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  have hint_hat : Integrable (fun ω ↦ sqNorm₂ (unicastChannelHat (N := N) (L := L) (U := U)
      (M := M) (K := K) (tau := tau) beta pUl sigmaUlSq Phi u ω))
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
    integrable_sqNorm₂_of_hasLaw_properComplexGaussianMeasure
      (hasLaw_unicastChannelHat hβ hp hσUl hPhi u)
  refine Integrable.mono' (hint_hat.const_mul ((sigmaDlSq⁻¹) ^ 2))
    (measurable_sqNorm₂.comp
      (measurable_unicastPrecodeDir .mmse beta eta pUl qUl sigmaUlSq
        sigmaDlSq Phi u)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sqNorm₂_nonneg _)]
  have hle := sqNorm₂_precodeDirMMSE_le hσDl (hatQ beta eta pUl qUl sigmaUlSq Phi ω)
    (Fin.castAdd M u)
  simpa [unicastPrecodeDir, precodeDir, matrixCol_hatQ_castAdd] using hle

theorem integrable_sqNorm₂_multicastPrecodeDir_mmse {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    (pUl : Fin U → ℝ) {qUl : (m : Fin M) → Fin (K m) → ℝ} {sigmaUlSq sigmaDlSq : ℝ}
    (hη : ∀ m k n, 0 ≤ eta m k n) (hq : ∀ m k, 0 ≤ qUl m k) (hσUl : 0 < sigmaUlSq)
    (hσDl : 0 < sigmaDlSq) {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1)
    (m : Fin M) :
    Integrable (fun ω ↦ sqNorm₂ (multicastPrecodeDir .mmse (N := N) (L := L) (U := U) (M := M)
      (K := K) (tau := tau) beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  have hint_hat : Integrable (fun ω ↦ sqNorm₂ (multicastGroupChannelHat (N := N) (L := L) (U := U)
      (M := M) (K := K) (tau := tau) eta qUl sigmaUlSq Phi m ω))
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
    integrable_sqNorm₂_of_hasLaw_properComplexGaussianMeasure
      (hasLaw_multicastGroupChannelHat hη hq hσUl hPhi m)
  refine Integrable.mono' (hint_hat.const_mul ((sigmaDlSq⁻¹) ^ 2))
    (measurable_sqNorm₂.comp
      (measurable_multicastPrecodeDir .mmse beta eta pUl qUl sigmaUlSq
        sigmaDlSq Phi m)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sqNorm₂_nonneg _)]
  have hle := sqNorm₂_precodeDirMMSE_le hσDl (hatQ beta eta pUl qUl sigmaUlSq Phi ω)
    (Fin.natAdd U m)
  simpa [multicastPrecodeDir, precodeDir, matrixCol_hatQ_natAdd] using hle

theorem integral_sqNorm₂_unicastPrecodeDir_mmse_le {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
    {pUl : Fin U → ℝ} (qUl : (m : Fin M) → Fin (K m) → ℝ) {sigmaUlSq sigmaDlSq : ℝ}
    (hβ : ∀ n u, 0 ≤ beta n u) (hp : ∀ u, 0 ≤ pUl u) (hσUl : 0 < sigmaUlSq)
    (hσDl : 0 < sigmaDlSq) {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1)
    (u : Fin U) :
    ∫ ω, sqNorm₂ (unicastPrecodeDir .mmse (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω)
        ∂uplinkMeasure N L U M tau K sigmaUlSq ≤
      (sigmaDlSq⁻¹) ^ 2 * ((L : ℝ) * thetaSum tau pUl sigmaUlSq beta u) := by
  have hint_hat : Integrable (fun ω ↦ sqNorm₂ (unicastChannelHat (N := N) (L := L) (U := U)
      (M := M) (K := K) (tau := tau) beta pUl sigmaUlSq Phi u ω))
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
    integrable_sqNorm₂_of_hasLaw_properComplexGaussianMeasure
      (hasLaw_unicastChannelHat hβ hp hσUl hPhi u)
  have hint_dir := integrable_sqNorm₂_unicastPrecodeDir_mmse (L := L) eta qUl hβ hp hσUl hσDl
    hPhi u
  have hmono : ∫ ω, sqNorm₂ (unicastPrecodeDir .mmse (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω) ∂uplinkMeasure N L U M tau K sigmaUlSq ≤
      ∫ ω, (sigmaDlSq⁻¹) ^ 2 * sqNorm₂ (unicastChannelHat beta pUl sigmaUlSq Phi u ω)
        ∂uplinkMeasure N L U M tau K sigmaUlSq := by
    refine integral_mono hint_dir (hint_hat.const_mul _) fun ω ↦ ?_
    have hle := sqNorm₂_precodeDirMMSE_le hσDl (hatQ beta eta pUl qUl sigmaUlSq Phi ω)
      (Fin.castAdd M u)
    simpa [unicastPrecodeDir, precodeDir, matrixCol_hatQ_castAdd] using hle
  rw [integral_const_mul, integral_sqNorm₂_unicastChannelHat hβ hp hσUl hPhi u] at hmono
  exact hmono

theorem integral_sqNorm₂_multicastPrecodeDir_mmse_le {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    (pUl : Fin U → ℝ) {qUl : (m : Fin M) → Fin (K m) → ℝ} {sigmaUlSq sigmaDlSq : ℝ}
    (hη : ∀ m k n, 0 ≤ eta m k n) (hq : ∀ m k, 0 ≤ qUl m k) (hσUl : 0 < sigmaUlSq)
    (hσDl : 0 < sigmaDlSq) {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1)
    (m : Fin M) :
    ∫ ω, sqNorm₂ (multicastPrecodeDir .mmse (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω)
        ∂uplinkMeasure N L U M tau K sigmaUlSq ≤
      (sigmaDlSq⁻¹) ^ 2 * ((L : ℝ) * upsilonSum tau qUl sigmaUlSq eta m) := by
  have hint_hat : Integrable (fun ω ↦ sqNorm₂ (multicastGroupChannelHat (N := N) (L := L) (U := U)
      (M := M) (K := K) (tau := tau) eta qUl sigmaUlSq Phi m ω))
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
    integrable_sqNorm₂_of_hasLaw_properComplexGaussianMeasure
      (hasLaw_multicastGroupChannelHat hη hq hσUl hPhi m)
  have hint_dir := integrable_sqNorm₂_multicastPrecodeDir_mmse (L := L) beta pUl hη hq hσUl hσDl
    hPhi m
  have hmono : ∫ ω, sqNorm₂ (multicastPrecodeDir .mmse (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω) ∂uplinkMeasure N L U M tau K sigmaUlSq ≤
      ∫ ω, (sigmaDlSq⁻¹) ^ 2 * sqNorm₂ (multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω)
        ∂uplinkMeasure N L U M tau K sigmaUlSq := by
    refine integral_mono hint_dir (hint_hat.const_mul _) fun ω ↦ ?_
    have hle := sqNorm₂_precodeDirMMSE_le hσDl (hatQ beta eta pUl qUl sigmaUlSq Phi ω)
      (Fin.natAdd U m)
    simpa [multicastPrecodeDir, precodeDir, matrixCol_hatQ_natAdd] using hle
  rw [integral_const_mul, integral_sqNorm₂_multicastGroupChannelHat hη hq hσUl hPhi m] at hmono
  exact hmono

theorem integral_sqNorm₂_unicastPrecodeDir_mmse_pos {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (u : Fin U) :
    0 < ∫ ω, sqNorm₂ (unicastPrecodeDir .mmse (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω)
        ∂uplinkMeasure N L U M tau K sigmaUlSq := by
  rcases hH with ⟨hN, hL, _, _, _, htau_ge, _, _, hβ, _, hpUl, _, _, _, hσUl, hσDl, hPhi⟩
  have htau : 0 < tau := by omega
  have hnonneg : 0 ≤ᵐ[uplinkMeasure N L U M tau K sigmaUlSq] fun ω ↦
      sqNorm₂ (unicastPrecodeDir .mmse beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω) :=
    Filter.Eventually.of_forall fun ω ↦ sqNorm₂_nonneg _
  have hint := integrable_sqNorm₂_unicastPrecodeDir_mmse (L := L) eta qUl
    (fun n u ↦ (hβ n u).le) (fun u ↦ (hpUl u).le) hσUl hσDl hPhi u
  have hge : 0 ≤ ∫ ω, sqNorm₂ (unicastPrecodeDir .mmse (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω) ∂uplinkMeasure N L U M tau K sigmaUlSq :=
    integral_nonneg_of_ae hnonneg
  refine lt_of_le_of_ne hge fun hzero ↦ ?_
  have hae_sq : (fun ω ↦ sqNorm₂ (unicastPrecodeDir .mmse (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω)) =ᵐ[uplinkMeasure N L U M tau K sigmaUlSq] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero.symm
  have hae_hat : (fun ω ↦ sqNorm₂ (unicastChannelHat (K := K) (tau := tau)
      beta pUl sigmaUlSq Phi u ω)) =ᵐ[uplinkMeasure N L U M tau K sigmaUlSq] 0 := by
    filter_upwards [hae_sq] with ω hω
    have h0 : unicastPrecodeDir .mmse beta eta pUl qUl sigmaUlSq sigmaDlSq Phi u ω = 0 :=
      (sqNorm₂_eq_zero_iff _).mp hω
    have hcol := precodeDirMMSE_eq_zero_imp_col_eq_zero hσDl h0
    rw [matrixCol_hatQ_castAdd] at hcol
    simp [hcol]
  have hint_hat0 : ∫ ω, sqNorm₂ (unicastChannelHat (K := K) (tau := tau)
      beta pUl sigmaUlSq Phi u ω) ∂uplinkMeasure N L U M tau K sigmaUlSq = 0 := by
    rw [integral_congr_ae hae_hat]
    simp
  rw [integral_sqNorm₂_unicastChannelHat (fun n u ↦ (hβ n u).le) (fun u ↦ (hpUl u).le)
    hσUl hPhi u] at hint_hat0
  have hpos : 0 < (L : ℝ) * thetaSum tau pUl sigmaUlSq beta u :=
    mul_pos (Nat.cast_pos.mpr hL) (thetaSum_pos hN htau hpUl hσUl (fun n u ↦ hβ n u) u)
  linarith

theorem integral_sqNorm₂_multicastPrecodeDir_mmse_pos {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (m : Fin M) :
    0 < ∫ ω, sqNorm₂ (multicastPrecodeDir .mmse (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω)
        ∂uplinkMeasure N L U M tau K sigmaUlSq := by
  rcases hH with ⟨hN, hL, _, _, hK, htau_ge, _, _, _, hη, _, _, hqUl, _, hσUl, hσDl, hPhi⟩
  have htau : 0 < tau := by omega
  have hnonneg : 0 ≤ᵐ[uplinkMeasure N L U M tau K sigmaUlSq] fun ω ↦
      sqNorm₂ (multicastPrecodeDir .mmse beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω) :=
    Filter.Eventually.of_forall fun ω ↦ sqNorm₂_nonneg _
  have hint := integrable_sqNorm₂_multicastPrecodeDir_mmse (L := L) beta pUl
    (fun m k n ↦ (hη m k n).le) (fun m k ↦ (hqUl m k).le) hσUl hσDl hPhi m
  have hge : 0 ≤ ∫ ω, sqNorm₂ (multicastPrecodeDir .mmse (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω) ∂uplinkMeasure N L U M tau K sigmaUlSq :=
    integral_nonneg_of_ae hnonneg
  refine lt_of_le_of_ne hge fun hzero ↦ ?_
  have hae_sq : (fun ω ↦ sqNorm₂ (multicastPrecodeDir .mmse (K := K) (tau := tau)
      beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω)) =ᵐ[uplinkMeasure N L U M tau K sigmaUlSq] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero.symm
  have hae_hat : (fun ω ↦ sqNorm₂ (multicastGroupChannelHat (K := K) (tau := tau)
      eta qUl sigmaUlSq Phi m ω)) =ᵐ[uplinkMeasure N L U M tau K sigmaUlSq] 0 := by
    filter_upwards [hae_sq] with ω hω
    have h0 : multicastPrecodeDir .mmse beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω = 0 :=
      (sqNorm₂_eq_zero_iff _).mp hω
    have hcol := precodeDirMMSE_eq_zero_imp_col_eq_zero hσDl h0
    rw [matrixCol_hatQ_natAdd] at hcol
    simp [hcol]
  have hint_hat0 : ∫ ω, sqNorm₂ (multicastGroupChannelHat (K := K) (tau := tau)
      eta qUl sigmaUlSq Phi m ω) ∂uplinkMeasure N L U M tau K sigmaUlSq = 0 := by
    rw [integral_congr_ae hae_hat]
    simp
  rw [integral_sqNorm₂_multicastGroupChannelHat (fun m k n ↦ (hη m k n).le)
    (fun m k ↦ (hqUl m k).le) hσUl hPhi m] at hint_hat0
  have hpos : 0 < (L : ℝ) * upsilonSum tau qUl sigmaUlSq eta m :=
    mul_pos (Nat.cast_pos.mpr hL) (upsilonSum_pos hN htau hK hqUl hσUl (fun m k n ↦ hη m k n) m)
  linarith

theorem integral_sqNorm₂_unicastPrecode_mmse {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (u : Fin U) :
    ∫ ω, sqNorm₂ (unicastPrecode .mmse (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq pDl Phi u ω)
        ∂uplinkMeasure N L U M tau K sigmaUlSq =
      pDl u := by
  have hpos := integral_sqNorm₂_unicastPrecodeDir_mmse_pos hH u
  rcases hH with ⟨_, _, _, _, _, _, _, _, _, _, _, hpDl, _, _, _, _, _⟩
  exact integral_sqNorm₂_normalizedPrecoder (hpDl u).le hpos

theorem integral_sqNorm₂_multicastPrecode_mmse {N L U M tau T : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl pDl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {qDl : Fin M → ℝ}
    {sigmaUlSq sigmaDlSq : ℝ} {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ}
    (hH : StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi)
    (m : Fin M) :
    ∫ ω, sqNorm₂ (multicastPrecode .mmse (K := K) (tau := tau)
        beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m ω)
        ∂uplinkMeasure N L U M tau K sigmaUlSq =
      qDl m := by
  have hpos := integral_sqNorm₂_multicastPrecodeDir_mmse_pos hH m
  rcases hH with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hqDl, _, _, _⟩
  exact integral_sqNorm₂_normalizedPrecoder (hqDl m).le hpos

/-! ### 6. Formal Refutations of `JUAM.tex` Eqs. (13) and (14) -/

/-- Formal disproof of `JUAM.tex` Eq. (13) (`JUAM.tex:666-683`) under the well-typed
`(U + M) × (U + M)` MMSE precoder: on a valid `StandingHypotheses` configuration
(`N = 2`, `L = 3`, `U = 1`, `M = 1`, `A = 4`, `σ_dl^2 = 100`, `υ_0 = 1`), the true expected
squared norm `𝔼[‖â_0^MMSE‖²]` is strictly smaller than the claimed
`(A υ_0 + σ_dl^2)^{-2} A υ_0`. -/
theorem disproof_eq13_mmseNorm :
    ∃ (N L U M tau T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M),
      StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi ∧
      (∫ ω, sqNorm₂ (multicastPrecodeDir .mmse (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq Phi m ω)
          ∂uplinkMeasure N L U M tau K sigmaUlSq) <
        ((N * L - M - U : ℕ) : ℝ) * upsilonSum tau qUl sigmaUlSq eta m /
          (((N * L - M - U : ℕ) : ℝ) * upsilonSum tau qUl sigmaUlSq eta m + sigmaDlSq) ^ 2 := by
  let K : Fin 1 → ℕ := fun _ ↦ 1
  let beta : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
  let eta : (m : Fin 1) → Fin (K m) → Fin 2 → ℝ := fun _ _ _ ↦ (1 / 2 : ℝ)
  let pUl : Fin 1 → ℝ := fun _ ↦ 1
  let pDl : Fin 1 → ℝ := fun _ ↦ 1
  let qUl : (m : Fin 1) → Fin (K m) → ℝ := fun _ _ ↦ 1
  let qDl : Fin 1 → ℝ := fun _ ↦ 1
  let Phi : Matrix (Fin 2) (Fin (1 + 1)) ℂ := 1
  have hH : StandingHypotheses 2 3 1 1 2 10 K beta eta pUl pDl qUl qDl 1 100 Phi := by
    rw [standingHypotheses_iff]
    refine ⟨by omega, by omega, by omega, by omega, fun _ ↦ by dsimp [K]; omega, by omega,
      by omega, by omega, fun _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num,
      by norm_num, by simp [Phi]⟩
  have hυ : upsilonSum 2 qUl 1 eta 0 = 1 := by
    rw [upsilonSum_def]
    simp only [muCoeff_def, eta, qUl]
    norm_num
  have hle := integral_sqNorm₂_multicastPrecodeDir_mmse_le (L := 3) (tau := 2) (K := K)
    (eta := eta) (qUl := qUl) (sigmaUlSq := 1) (sigmaDlSq := 100) beta pUl
    (fun _ _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (by norm_num) (by norm_num)
    (by simp [Phi] : Phiᴴ * Phi = 1) 0
  rw [hυ] at hle
  refine ⟨2, 3, 1, 1, 2, 10, K, beta, eta, pUl, pDl, qUl, qDl, 1, 100, Phi, 0, hH, ?_⟩
  rw [hυ]
  norm_num at hle ⊢
  linarith

/-- Formal disproof of `JUAM.tex` Eq. (14) (`JUAM.tex:686-693`): on the same valid
`StandingHypotheses` configuration, the literal Eq. (14) MMSE precoder `w_0^{MMSE,lit}` fails the
stated average power constraint `𝔼[‖w_0^{MMSE,lit}‖²] = q_{dl,0}`, having strictly smaller
expected power. -/
theorem disproof_eq14_mmseLiteralPower :
    ∃ (N L U M tau T : ℕ) (K : Fin M → ℕ)
      (beta : Fin N → Fin U → ℝ) (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ)
      (pUl pDl : Fin U → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ) (qDl : Fin M → ℝ)
      (sigmaUlSq sigmaDlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M),
      StandingHypotheses N L U M tau T K beta eta pUl pDl qUl qDl sigmaUlSq sigmaDlSq Phi ∧
      (∫ ω, sqNorm₂ (multicastPrecodeMMSELit (K := K) (tau := tau)
          beta eta pUl qUl sigmaUlSq sigmaDlSq qDl Phi m ω)
          ∂uplinkMeasure N L U M tau K sigmaUlSq) <
        qDl m := by
  let K : Fin 1 → ℕ := fun _ ↦ 1
  let beta : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
  let eta : (m : Fin 1) → Fin (K m) → Fin 2 → ℝ := fun _ _ _ ↦ (1 / 2 : ℝ)
  let pUl : Fin 1 → ℝ := fun _ ↦ 1
  let pDl : Fin 1 → ℝ := fun _ ↦ 1
  let qUl : (m : Fin 1) → Fin (K m) → ℝ := fun _ _ ↦ 1
  let qDl : Fin 1 → ℝ := fun _ ↦ 1
  let Phi : Matrix (Fin 2) (Fin (1 + 1)) ℂ := 1
  have hH : StandingHypotheses 2 3 1 1 2 10 K beta eta pUl pDl qUl qDl 1 100 Phi := by
    rw [standingHypotheses_iff]
    refine ⟨by omega, by omega, by omega, by omega, fun _ ↦ by dsimp [K]; omega, by omega,
      by omega, by omega, fun _ _ ↦ by norm_num, fun _ _ _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num,
      by norm_num, by simp [Phi]⟩
  have hυ : upsilonSum 2 qUl 1 eta 0 = 1 := by
    rw [upsilonSum_def]
    simp only [muCoeff_def, eta, qUl]
    norm_num
  have hle := integral_sqNorm₂_multicastPrecodeDir_mmse_le (L := 3) (tau := 2) (K := K)
    (eta := eta) (qUl := qUl) (sigmaUlSq := 1) (sigmaDlSq := 100) beta pUl
    (fun _ _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (by norm_num) (by norm_num)
    (by simp [Phi] : Phiᴴ * Phi = 1) 0
  rw [hυ] at hle
  refine ⟨2, 3, 1, 1, 2, 10, K, beta, eta, pUl, pDl, qUl, qDl, 1, 100, Phi, 0, hH, ?_⟩
  have hlit_eq :
      (fun ω : UplinkSampleSpace 2 3 1 1 K 2 ↦
          sqNorm₂ (multicastPrecodeMMSELit beta eta pUl qUl 1 100 qDl Phi 0 ω)) =
        fun ω : UplinkSampleSpace 2 3 1 1 K 2 ↦ (104 : ℝ) ^ 2 / 4 *
          sqNorm₂ (multicastPrecodeDir .mmse beta eta pUl qUl 1 100 Phi 0 ω) := by
    funext ω
    simp only [multicastPrecodeMMSELit, sqNorm₂_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hυ, Real.sq_sqrt (by norm_num)]
    norm_num [qDl]
  rw [hlit_eq, integral_const_mul]
  change _ < (1 : ℝ)
  norm_num at hle
  linarith

end Papers.arxiv_2203_04547
