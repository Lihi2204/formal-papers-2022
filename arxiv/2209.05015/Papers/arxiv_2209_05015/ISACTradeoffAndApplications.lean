module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Yuan, Zhiqiang Wei, Shuangyang Li,
   Robert Schober, Giuseppe Caire, "Orthogonal Time Frequency Space Modulation -- Part III: ISAC
   and Potential Applications", arXiv:2209.05015 (v1), https://arxiv.org/abs/2209.05015.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2209_05015.SteeringAndChannels
public import Papers.arxiv_2209_05015.Transforms
public import TauCeti.Analysis.Matrix.Realify

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.Matrix.PosDef

/-!
# Unified ISAC Signaling Tradeoffs, Channel Exploitation, and Applications

Formalization of the unified OTFS-ISAC signaling design framework, sensing channel exploitation,
communications-assisted sensing, and potential applications (underwater multiscale multilag
channels, static optical transmission, and quasi-periodic SAGIN grids) from Sections III-C and IV
of Weijie Yuan, Zhiqiang Wei, Shuangyang Li, Robert Schober, and Giuseppe Caire, *Orthogonal Time
Frequency Space Modulation -- Part III: ISAC and Potential Applications* (`arXiv:2209.05015v1`).

## Main declarations

* **Unified signaling I/O & CRB (`UnifiedSignaling`)**: `unifiedSensingEcho`, `unifiedCommRx`,
  `unifiedSensingEcho_ddConvMatrix`, `unifiedCommRx_ddConvMatrix`, `crbTrace`, `crbTrace_pos`,
  `card_sq_le_trace_mul_crbTrace`, `strictConvexOn_crbTrace_posDef`,
  `convexOn_crbTrace_posDef`.
* **DD channel capacity & optimization (`ChannelCapacityAndISAC`)**: `ddChannelCapacity`,
  `posDef_capacityGram`, `isHermitian_capacityGram`, `ddChannelCapacity_nonneg`,
  `ddChannelCapacity_zero`, `concaveOn_ddChannelCapacity`, `ddChannelCapacity_le_card_mul_logb`,
  `powerNormalizedSignals`, `isacFeasibleSignals`, `precodedSignal`, `rankOneCovariance`,
  `posSemidef_rankOneCovariance`, `rankOneCovariance_precodedSignal`,
  `ddChannelCapacity_precodedSignal`, `rankOneCovariance_unifiedCommRx_zero`,
  `re_trace_rankOneCovariance_of_mem_powerNormalized`, `ddChannelCapacity_rankOneCovariance_le`,
  `ddChannelCapacity_rankOneCovariance_le_of_mem_powerNormalized`,
  `isacFeasibleSignals_tradeoff_bounds`, `isacFeasibleSignals_witness_finTwo`.
* **Sensing channel exploitation (`SensingChannelExploitation`)**: `crossCorrMatrix`,
  `crossCorrMatrix_apply`, `crossCorrMatrix_mul_left`,
  `isDiag_crossCorrMatrix_of_diagonal_mul_left`, `sum_norm_offDiag_crossCorrMatrix_le_diag`,
  `sum_norm_offDiag_crossCorrMatrix_lt_diag`.
* **Communications-assisted sensing (`CommAssistedSensing`)**: `delayLogLikelihood`,
  `delayLogLikelihood_decomp`, `isMaxOn_delayLogLikelihood_iff`,
  `isMaxOn_delayLogLikelihood_iff_of_nonneg`.
* **Potential applications (`Applications`)**: `msmlChannelOp`,
  `integral_norm_sq_msml_singlePath`, `integral_norm_sq_msmlChannelOp_le`,
  `msmlChannelOp_zero_scale`, `integral_norm_sq_msml_singlePath_zero_scale`,
  `otfsDemod_singlePath_static`, `otfsDemod_multiPath_static`, `isfft_ddImpulse_norm_sq`,
  `ddGridMod`, `ddCircConv_quasiPeriodic`, `symplecticPhase_periodic`.

## Source correspondence

`OTFS_tutorial.tex` (`arXiv:2209.05015v1`):
* Sec. III-C1, Eq. (19)–(20): `unifiedSensingEcho`, `unifiedCommRx`,
  `unifiedSensingEcho_ddConvMatrix`, `unifiedCommRx_ddConvMatrix`,
  `rankOneCovariance_unifiedCommRx_zero`, `ddChannelCapacity_rankOneCovariance_eq_unifiedCommRx`.
* Sec. III-C1, Eq. (21): `crbTrace`, `crbTrace_pos`, `card_sq_le_trace_mul_crbTrace`,
  `strictConvexOn_crbTrace_posDef`, `convexOn_crbTrace_posDef`.
* Sec. III-C1, Eq. (22): `ddChannelCapacity`, `posDef_capacityGram`, `isHermitian_capacityGram`,
  `ddChannelCapacity_nonneg`, `ddChannelCapacity_zero`, `concaveOn_ddChannelCapacity`,
  `ddChannelCapacity_le_card_mul_logb`.
* Sec. III-C1, Eq. (23): `powerNormalizedSignals`, `isacFeasibleSignals`, `precodedSignal`,
  `rankOneCovariance`, `rankOneCovariance_precodedSignal`, `ddChannelCapacity_precodedSignal`,
  `re_trace_rankOneCovariance_of_mem_powerNormalized`, `ddChannelCapacity_rankOneCovariance_le`,
  `ddChannelCapacity_rankOneCovariance_le_of_mem_powerNormalized`,
  `isacFeasibleSignals_tradeoff_bounds`, `isacFeasibleSignals_witness_finTwo`.
* Sec. III-C2: `crossCorrMatrix`, `crossCorrMatrix_mul_left`,
  `isDiag_crossCorrMatrix_of_diagonal_mul_left`, `sum_norm_offDiag_crossCorrMatrix_le_diag`,
  `sum_norm_offDiag_crossCorrMatrix_lt_diag`.
* Sec. III-C3, Eq. (24): `delayLogLikelihood`, `isMaxOn_delayLogLikelihood_iff`,
  `isMaxOn_delayLogLikelihood_iff_of_nonneg`.
* Sec. IV-A, Eq. (25): `msmlChannelOp`, `integral_norm_sq_msml_singlePath`,
  `integral_norm_sq_msmlChannelOp_le`, `msmlChannelOp_zero_scale`,
  `integral_norm_sq_msml_singlePath_zero_scale`.
* Sec. IV-B: `otfsDemod_singlePath_static`, `otfsDemod_multiPath_static`, `ddCircConv_static`,
  `isfft_ddImpulse_norm_sq`.
* Sec. IV-C: `ddGridMod`, `ddCircConv_quasiPeriodic`, `symplecticPhase_periodic`,
  `sum_norm_sq_circShift2D`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder Matrix Real
open MeasureTheory

namespace Papers.arxiv_2209_05015

/-! ### Unified Signaling Design Framework: I/O and CRB Trace Convexity -/

section UnifiedSignaling

/-- Vectorized DD-domain sensing echo model $\mathbf{r}_{\rm DD} = \mathbf{H}_{s,\rm DD}
\mathbf{x}_{\rm DD} + \mathbf{w}_{\rm DD}$. -/
def unifiedSensingEcho {ι : Type*} [Fintype ι] (H_s : Matrix ι ι ℂ) (x w : ι → ℂ) : ι → ℂ :=
  H_s *ᵥ x + w

theorem unifiedSensingEcho_def {ι : Type*} [Fintype ι] (H_s : Matrix ι ι ℂ) (x w : ι → ℂ) :
    unifiedSensingEcho H_s x w = H_s *ᵥ x + w := by
  rfl

@[simp, grind =]
theorem unifiedSensingEcho_apply {ι : Type*} [Fintype ι] (H_s : Matrix ι ι ℂ) (x w : ι → ℂ)
    (i : ι) :
    unifiedSensingEcho H_s x w i = (H_s *ᵥ x) i + w i := by
  rfl

/-- Vectorized DD-domain received communication signal $\mathbf{y}_{\rm DD} =
\mathbf{H}_{c,\rm DD} \mathbf{x}_{\rm DD} + \mathbf{z}_{\rm DD}$. -/
def unifiedCommRx {ι : Type*} [Fintype ι] (H_c : Matrix ι ι ℂ) (x z : ι → ℂ) : ι → ℂ :=
  H_c *ᵥ x + z

theorem unifiedCommRx_def {ι : Type*} [Fintype ι] (H_c : Matrix ι ι ℂ) (x z : ι → ℂ) :
    unifiedCommRx H_c x z = H_c *ᵥ x + z := by
  rfl

@[simp, grind =]
theorem unifiedCommRx_apply {ι : Type*} [Fintype ι] (H_c : Matrix ι ι ℂ) (x z : ι → ℂ)
    (i : ι) :
    unifiedCommRx H_c x z i = (H_c *ᵥ x) i + z i := by
  rfl

/-- Equivalence between the 2D DD circular convolution sensing model and the vectorized channel
matrix formulation $\mathbf{r}_{\rm DD} = (G_a \mathbf{H}_{\rm DD}) \mathbf{x}_{\rm DD} +
\mathbf{w}_{\rm DD}$. -/
theorem unifiedSensingEcho_ddConvMatrix {M N : ℕ} (G_a : ℂ) (H_DD X_DD W_DD : Fin M × Fin N → ℂ) :
    ddCircConv G_a H_DD X_DD W_DD ∘ (colMajorEquiv M N).symm =
      unifiedSensingEcho (G_a • ddConvMatrix H_DD) (X_DD ∘ (colMajorEquiv M N).symm)
        (W_DD ∘ (colMajorEquiv M N).symm) := by
  rw [ddCircConv_comm, ddCircConv_eq_mulVec, unifiedSensingEcho_def, Matrix.smul_mulVec]

/-- Equivalence between the 2D DD circular convolution communication model and the vectorized
channel matrix formulation `unifiedCommRx`. -/
theorem unifiedCommRx_ddConvMatrix {M N : ℕ} (G_c : ℂ) (H_DD X_DD Z_DD : Fin M × Fin N → ℂ) :
    ddCircConv G_c H_DD X_DD Z_DD ∘ (colMajorEquiv M N).symm =
      unifiedCommRx (G_c • ddConvMatrix H_DD) (X_DD ∘ (colMajorEquiv M N).symm)
        (Z_DD ∘ (colMajorEquiv M N).symm) := by
  rw [ddCircConv_comm, ddCircConv_eq_mulVec, unifiedCommRx_def, Matrix.smul_mulVec]

/-- Cramér–Rao bound trace functional $\mathrm{Tr}(\mathbf{F}^{-1})$ on real Fisher information
matrices $\mathbf{F}$. -/
def crbTrace {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℝ) : ℝ :=
  (F⁻¹).trace

theorem crbTrace_def {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℝ) :
    crbTrace F = (F⁻¹).trace := by
  rfl

@[simp, grind =]
theorem crbTrace_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℝ) :
    crbTrace F = (F⁻¹).trace := by
  rfl

private lemma spectral_inv_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Matrix ι ι ℝ}
    (hF : F.PosDef) :
    F.trace = ∑ i : ι, hF.isHermitian.eigenvalues i ∧
      (F⁻¹).trace = ∑ i : ι, (hF.isHermitian.eigenvalues i)⁻¹ := by
  let U : Matrix ι ι ℝ := (hF.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  let lam : ι → ℝ := hF.isHermitian.eigenvalues
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hF.isHermitian.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hF.isHermitian.eigenvectorUnitary
  have hspec : F = U * Matrix.diagonal lam * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hF.isHermitian.spectral_theorem
  have hlam_pos : ∀ i : ι, 0 < lam i := hF.eigenvalues_pos
  have hinv_eq : F⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    calc F * (U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᴴ)
        = U * Matrix.diagonal lam * (Uᴴ * U) * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᴴ := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun i ↦ (lam i)⁻¹)) * Uᴴ := by
          rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
          have hd : Matrix.diagonal lam * Matrix.diagonal (fun i ↦ (lam i)⁻¹) = 1 := by
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij; simp [mul_inv_cancel₀ (hlam_pos i).ne']
            · simp [hij]
          rw [hd]
      _ = 1 := by rw [Matrix.mul_one, hU1]
  have htr : ∀ d : ι → ℝ, (U * Matrix.diagonal d * Uᴴ).trace = ∑ i : ι, d i := fun d ↦ by
    rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal]
  exact ⟨by conv_lhs => rw [hspec]; exact htr lam,
    by rw [hinv_eq]; exact htr (fun i ↦ (lam i)⁻¹)⟩

/-- For any positive-definite Fisher matrix on a nonempty parameter space, `0 < crbTrace F`. -/
theorem crbTrace_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {F : Matrix ι ι ℝ}
    (hF : F.PosDef) : 0 < crbTrace F := by
  rw [crbTrace_def, (spectral_inv_trace hF).2]
  exact Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hF.eigenvalues_pos i)) Finset.univ_nonempty

/-- **Cauchy–Schwarz lower bound on the CRB trace**: for every real positive-definite Fisher matrix
`F`, `(card ι)^2 ≤ F.trace * crbTrace F`. -/
theorem card_sq_le_trace_mul_crbTrace {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Matrix ι ι ℝ}
    (hF : F.PosDef) :
    (Fintype.card ι : ℝ) ^ 2 ≤ F.trace * crbTrace F := by
  obtain ⟨htr, hinv⟩ := spectral_inv_trace hF
  rw [crbTrace_def, htr, hinv]
  let a : ι → ℝ := fun i ↦ Real.sqrt (hF.isHermitian.eigenvalues i)
  let b : ι → ℝ := fun i ↦ (Real.sqrt (hF.isHermitian.eigenvalues i))⁻¹
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) a b
  have hab : ∑ i : ι, a i * b i = (Fintype.card ι : ℝ) := by
    have hterm : ∀ i : ι, a i * b i = 1 := fun i ↦
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hF.eigenvalues_pos i)).ne'
    simp [hterm]
  have ha2 : ∑ i : ι, a i ^ 2 = ∑ i : ι, hF.isHermitian.eigenvalues i :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hF.eigenvalues_pos i).le
  have hb2 : ∑ i : ι, b i ^ 2 = ∑ i : ι, (hF.isHermitian.eigenvalues i)⁻¹ :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [inv_pow, Real.sq_sqrt (hF.eigenvalues_pos i).le]
  rwa [hab, ha2, hb2] at hcs

private lemma trace_inv_sub_tangent_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℝ} (hA : A.PosDef) (hM : M.PosDef) :
    let D := M⁻¹ - A⁻¹
    (D * A * D).trace = A⁻¹.trace - M⁻¹.trace + (M⁻¹ * (A - M) * M⁻¹).trace := by
  intro D
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hAA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hMM' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hmat : D * A * D = A⁻¹ - M⁻¹ + M⁻¹ * (A - M) * M⁻¹ := by
    dsimp [D]
    calc (M⁻¹ - A⁻¹) * A * (M⁻¹ - A⁻¹)
        = (M⁻¹ * A - A⁻¹ * A) * (M⁻¹ - A⁻¹) := by rw [Matrix.sub_mul]
      _ = (M⁻¹ * A - 1) * (M⁻¹ - A⁻¹) := by rw [hAA']
      _ = M⁻¹ * A * M⁻¹ - M⁻¹ * (A * A⁻¹) - M⁻¹ + A⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
      _ = M⁻¹ * A * M⁻¹ - M⁻¹ - M⁻¹ + A⁻¹ := by rw [hAA, Matrix.mul_one]
      _ = A⁻¹ - M⁻¹ + M⁻¹ * (A - M) * M⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hMM', Matrix.one_mul]; abel
  rw [hmat, Matrix.trace_add, Matrix.trace_sub]

private lemma trace_conj_pos_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℝ} (hA : A.PosDef) (hM : M.PosDef) (hne : A ≠ M) :
    0 < ((M⁻¹ - A⁻¹) * A * (M⁻¹ - A⁻¹)).trace := by
  let D : Matrix ι ι ℝ := M⁻¹ - A⁻¹
  have hDsymm : Dᵀ = D := by
    dsimp [D]
    rw [Matrix.transpose_sub]
    have hMsym : M⁻¹ᵀ = M⁻¹ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hM.inv.isHermitian
    have hAsym : A⁻¹ᵀ = A⁻¹ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hA.inv.isHermitian
    rw [hMsym, hAsym]
  have hDne : D ≠ 0 := by
    intro h0
    have hinv_eq : M⁻¹ = A⁻¹ := sub_eq_zero.mp h0
    have hMA : M = A := by
      calc M = (M⁻¹)⁻¹ := (Matrix.nonsing_inv_nonsing_inv M
              (isUnit_iff_ne_zero.mpr hM.det_pos.ne')).symm
        _ = (A⁻¹)⁻¹ := by rw [hinv_eq]
        _ = A := Matrix.nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
    exact hne hMA.symm
  have hrow : ∃ i : ι, D i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hDne (funext fun i ↦ hall i)
  obtain ⟨i₀, hi₀⟩ := hrow
  have hdiag : ∀ i : ι, (D * A * D) i i = (D i) ⬝ᵥ (A *ᵥ (D i)) := fun i ↦ by
    have hcol : ∀ l : ι, D l i = D i l := fun l ↦ by
      have h := congrFun (congrFun hDsymm l) i
      simpa [Matrix.transpose_apply] using h.symm
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hcol l]; ring
  change 0 < (D * A * D).trace
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, hdiag]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · by_cases hi : D i = 0
    · rw [hi, Matrix.mulVec_zero, dotProduct_zero]
    · exact (hA.dotProduct_mulVec_pos hi).le
  · exact hA.dotProduct_mulVec_pos hi₀

/-- **Strict convexity of the CRB trace functional**: `F ↦ (F⁻¹).trace` is strictly convex on the
positive-definite cone `{F : Matrix ι ι ℝ | F.PosDef}`. -/
theorem strictConvexOn_crbTrace_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] :
    StrictConvexOn ℝ {F : Matrix ι ι ℝ | F.PosDef} (crbTrace : Matrix ι ι ℝ → ℝ) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, ?_⟩
  intro A hA B hB hne a b ha hb hab
  set M := a • A + b • B
  have hM : M.PosDef := (hA.smul ha).add (hB.smul hb)
  have hMA : A ≠ M := by
    intro h
    have hdiff : b • (B - A) = 0 := by
      have h1 : a • A + b • B - (a + b) • A = 0 := by
        rw [hab, one_smul]; exact sub_eq_zero.mpr h.symm
      calc b • (B - A) = a • A + b • B - (a + b) • A := by module
        _ = 0 := h1
    rcases smul_eq_zero.mp hdiff with hb0 | hBA
    · exact hb.ne' hb0
    · exact hne (sub_eq_zero.mp hBA).symm
  have hMB : B ≠ M := by
    intro h
    have hdiff : a • (A - B) = 0 := by
      have h1 : a • A + b • B - (a + b) • B = 0 := by
        rw [hab, one_smul]; exact sub_eq_zero.mpr h.symm
      calc a • (A - B) = a • A + b • B - (a + b) • B := by module
        _ = 0 := h1
    rcases smul_eq_zero.mp hdiff with ha0 | hAB
    · exact ha.ne' ha0
    · exact hne (sub_eq_zero.mp hAB)
  have hposA := trace_conj_pos_of_ne hA hM hMA
  have hposB := trace_conj_pos_of_ne hB hM hMB
  rw [trace_inv_sub_tangent_eq hA hM] at hposA
  rw [trace_inv_sub_tangent_eq hB hM] at hposB
  have hltA := mul_lt_mul_of_pos_left hposA ha
  have hltB := mul_lt_mul_of_pos_left hposB hb
  have hzero : a * (M⁻¹ * (A - M) * M⁻¹).trace + b * (M⁻¹ * (B - M) * M⁻¹).trace = 0 := by
    have hlin : a • (A - M) + b • (B - M) = 0 := by
      calc a • (A - M) + b • (B - M) = (a • A + b • B) - (a + b) • M := by module
        _ = 0 := by rw [hab, one_smul, sub_self]
    calc a * (M⁻¹ * (A - M) * M⁻¹).trace + b * (M⁻¹ * (B - M) * M⁻¹).trace
        = (M⁻¹ * (a • (A - M) + b • (B - M)) * M⁻¹).trace := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      _ = 0 := by rw [hlin, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  have hsum : a * M⁻¹.trace + b * M⁻¹.trace = M⁻¹.trace := by
    rw [← add_mul, hab, one_mul]
  simp only [crbTrace_apply, smul_eq_mul]
  linarith

/-- Convexity of the CRB trace functional `F ↦ (F⁻¹).trace` on `{F : Matrix ι ι ℝ | F.PosDef}`. -/
theorem convexOn_crbTrace_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ConvexOn ℝ {F : Matrix ι ι ℝ | F.PosDef} (crbTrace : Matrix ι ι ℝ → ℝ) :=
  strictConvexOn_crbTrace_posDef.convexOn

/-- Non-vacuity and strict-convexity witness for `crbTrace` on `Fin 2`. -/
theorem strictConvex_crbTrace_witness_finTwo :
    let F₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let F₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    F₁.PosDef ∧ F₂.PosDef ∧
      crbTrace ((1 / 2 : ℝ) • F₁ + (1 / 2 : ℝ) • F₂) <
        (1 / 2 : ℝ) * crbTrace F₁ + (1 / 2 : ℝ) * crbTrace F₂ := by
  intro F₁ F₂
  have hF₁ : F₁.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hF₂ : F₂.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hne : F₁ ≠ F₂ := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    norm_num [F₁, F₂] at h00
  exact ⟨hF₁, hF₂, strictConvexOn_crbTrace_posDef.2 hF₁ hF₂ hne
    (by norm_num) (by norm_num) (by norm_num)⟩

end UnifiedSignaling

/-! ### MIMO / Vectorized DD Channel Capacity and Unified ISAC Optimization -/

section ChannelCapacityAndISAC

/-- Vectorized DD communication channel capacity (bits per channel use):
$C_{\mathbf{H}_c}(\mathbf{R}_x) = \log_2 \det\left(\mathbf{I}_n + N_0^{-1} \mathbf{H}_c
\mathbf{R}_x \mathbf{H}_c^{\mathrm{H}}\right)$. -/
def ddChannelCapacity {n : ℕ} (N₀ : ℝ) (H_c R_x : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Real.logb 2 (1 + ((N₀⁻¹ : ℝ) : ℂ) • (H_c * R_x * H_cᴴ)).det.re

theorem ddChannelCapacity_def {n : ℕ} (N₀ : ℝ) (H_c R_x : Matrix (Fin n) (Fin n) ℂ) :
    ddChannelCapacity N₀ H_c R_x =
      Real.logb 2 (1 + ((N₀⁻¹ : ℝ) : ℂ) • (H_c * R_x * H_cᴴ)).det.re := by rfl

@[simp, grind =]
theorem ddChannelCapacity_apply {n : ℕ} (N₀ : ℝ) (H_c R_x : Matrix (Fin n) (Fin n) ℂ) :
    ddChannelCapacity N₀ H_c R_x =
      Real.logb 2 (1 + ((N₀⁻¹ : ℝ) : ℂ) • (H_c * R_x * H_cᴴ)).det.re := by rfl

private lemma posSemidef_conj_mul_self {n : ℕ} (H_c R_x : Matrix (Fin n) (Fin n) ℂ)
    (hR : R_x.PosSemidef) :
    (H_c * R_x * H_cᴴ).PosSemidef := by
  have hherm : (H_c * R_x * H_cᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hR.isHermitian.eq, Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun z ↦ ?_
  have hvec : star z ⬝ᵥ (H_c * R_x * H_cᴴ) *ᵥ z =
      star (H_cᴴ *ᵥ z) ⬝ᵥ R_x *ᵥ (H_cᴴ *ᵥ z) := by
    calc star z ⬝ᵥ (H_c * R_x * H_cᴴ) *ᵥ z
        = star z ⬝ᵥ H_c *ᵥ ((R_x * H_cᴴ) *ᵥ z) := by rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (star z ᵥ* H_c) ⬝ᵥ ((R_x * H_cᴴ) *ᵥ z) := Matrix.dotProduct_mulVec _ _ _
      _ = star (H_cᴴ *ᵥ z) ⬝ᵥ R_x *ᵥ (H_cᴴ *ᵥ z) := by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec]
  rw [hvec]
  exact hR.dotProduct_mulVec_nonneg (H_cᴴ *ᵥ z)

/-- For `0 < N₀` and `R_x.PosSemidef`, the capacity Gram matrix
`1 + (N₀⁻¹ : ℂ) • (H_c * R_x * H_cᴴ)` is positive definite. -/
theorem posDef_capacityGram {n : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀) (H_c : Matrix (Fin n) (Fin n) ℂ)
    {R_x : Matrix (Fin n) (Fin n) ℂ} (hR : R_x.PosSemidef) :
    (1 + ((N₀⁻¹ : ℝ) : ℂ) • (H_c * R_x * H_cᴴ)).PosDef := by
  have hpsd : (((N₀⁻¹ : ℝ) : ℂ) • (H_c * R_x * H_cᴴ)).PosSemidef := by
    have hsm : (((N₀⁻¹ : ℝ) : ℂ) • (H_c * R_x * H_cᴴ)) = (N₀⁻¹ : ℝ) • (H_c * R_x * H_cᴴ) := by
      ext i j; simp [Complex.real_smul]
    rw [hsm]
    exact (posSemidef_conj_mul_self H_c R_x hR).smul (inv_nonneg.mpr hN₀.le)
  exact Matrix.PosDef.one.add_posSemidef hpsd

/-- For `0 < N₀` and `R_x.PosSemidef`, the capacity Gram matrix is Hermitian. -/
theorem isHermitian_capacityGram {n : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀) (H_c : Matrix (Fin n) (Fin n) ℂ)
    {R_x : Matrix (Fin n) (Fin n) ℂ} (hR : R_x.PosSemidef) :
    (1 + ((N₀⁻¹ : ℝ) : ℂ) • (H_c * R_x * H_cᴴ)).IsHermitian :=
  (posDef_capacityGram hN₀ H_c hR).isHermitian

private lemma det_one_add_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    (1 + A).det.re = ∏ i : Fin n, (1 + hA.isHermitian.eigenvalues i) ∧
      A.trace.re = ∑ i : Fin n, hA.isHermitian.eigenvalues i := by
  let U : Matrix (Fin n) (Fin n) ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let μ : Fin n → ℝ := hA.isHermitian.eigenvalues
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := by
    have hs := hA.isHermitian.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
    rw [hs]
    rfl
  have h1A : 1 + A = U * Matrix.diagonal (fun i ↦ ((1 + μ i : ℝ) : ℂ)) * Uᴴ := by
    calc 1 + A
        = U * 1 * Uᴴ + U * Matrix.diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := by
          rw [Matrix.mul_one, hU1, hspec]
      _ = U * (1 + Matrix.diagonal (fun i ↦ (μ i : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal (fun i ↦ ((1 + μ i : ℝ) : ℂ)) * Uᴴ := by
          congr 2
          ext i j
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
  have hdetU : U.det * Uᴴ.det = 1 := by
    rw [← Matrix.det_mul, hU1, Matrix.det_one]
  have hdet : (1 + A).det = ((∏ i : Fin n, (1 + μ i) : ℝ) : ℂ) := by
    rw [h1A, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc U.det * (∏ i : Fin n, ((1 + μ i : ℝ) : ℂ)) * Uᴴ.det
        = (U.det * Uᴴ.det) * (∏ i : Fin n, ((1 + μ i : ℝ) : ℂ)) := by ring
      _ = ∏ i : Fin n, ((1 + μ i : ℝ) : ℂ) := by rw [hdetU, one_mul]
      _ = ((∏ i : Fin n, (1 + μ i) : ℝ) : ℂ) := by push_cast; rfl
  have htr : A.trace = ((∑ i : Fin n, μ i : ℝ) : ℂ) := by
    conv_lhs => rw [hspec]
    rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal]
    push_cast; rfl
  exact ⟨by rw [hdet, Complex.ofReal_re], by rw [htr, Complex.ofReal_re]⟩

/-- Zero transmit covariance yields zero channel capacity. -/
theorem ddChannelCapacity_zero {n : ℕ} (N₀ : ℝ) (H_c : Matrix (Fin n) (Fin n) ℂ) :
    ddChannelCapacity N₀ H_c 0 = 0 := by
  simp

/-- Channel capacity is nonnegative for positive noise density `0 < N₀` and PSD transmit
covariance `R_x.PosSemidef`. -/
theorem ddChannelCapacity_nonneg {n : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀) (H_c : Matrix (Fin n) (Fin n) ℂ)
    {R_x : Matrix (Fin n) (Fin n) ℂ} (hR : R_x.PosSemidef) :
    0 ≤ ddChannelCapacity N₀ H_c R_x := by
  let A : Matrix (Fin n) (Fin n) ℂ := ((N₀⁻¹ : ℝ) : ℂ) • (H_c * R_x * H_cᴴ)
  have hA : A.PosSemidef := by
    have hsm : A = (N₀⁻¹ : ℝ) • (H_c * R_x * H_cᴴ) := by
      ext i j; simp [A, Complex.real_smul]
    rw [hsm]
    exact (posSemidef_conj_mul_self H_c R_x hR).smul (inv_nonneg.mpr hN₀.le)
  have hdet := (det_one_add_posSemidef hA).1
  have hge1_aux : ∀ s : Finset (Fin n), 1 ≤ ∏ i ∈ s, (1 + hA.isHermitian.eigenvalues i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_right (hA.eigenvalues_nonneg a)) ih
  have hge1 : 1 ≤ (1 + A).det.re := by
    rw [hdet]
    exact hge1_aux Finset.univ
  rw [ddChannelCapacity_def]
  exact Real.logb_nonneg (by norm_num) hge1

/-- **Concavity of MIMO/DD channel capacity** in the transmit covariance `R_x` over the positive
semidefinite cone `{R : Matrix (Fin n) (Fin n) ℂ | R.PosSemidef}` (for `0 < N₀`). -/
theorem concaveOn_ddChannelCapacity {n : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀)
    (H_c : Matrix (Fin n) (Fin n) ℂ) :
    ConcaveOn ℝ {R : Matrix (Fin n) (Fin n) ℂ | R.PosSemidef} (ddChannelCapacity N₀ H_c) := by
  refine ⟨?_, ?_⟩
  · rw [convex_iff_forall_pos]
    intro A hA B hB a b ha hb _
    exact (hA.smul ha.le).add (hB.smul hb.le)
  · intro R₁ hR₁ R₂ hR₂ a b ha hb hab
    let G : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ :=
      fun R ↦ 1 + ((N₀⁻¹ : ℝ) : ℂ) • (H_c * R * H_cᴴ)
    have hG_pd : ∀ (R : Matrix (Fin n) (Fin n) ℂ), R.PosSemidef → (G R).PosDef :=
      fun _ hR ↦ posDef_capacityGram hN₀ H_c hR
    have hG_real_pd : ∀ (R : Matrix (Fin n) (Fin n) ℂ), R.PosSemidef → (G R).realify.PosDef :=
      fun R hR ↦ Matrix.posDef_realify_iff.mpr (hG_pd R hR)
    have hG_affine : (G (a • R₁ + b • R₂)).realify =
        a • (G R₁).realify + b • (G R₂).realify := by
      have hG_comb : G (a • R₁ + b • R₂) = a • G R₁ + b • G R₂ := by
        have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = a • 1 + b • 1 := by
          rw [← add_smul, hab, one_smul]
        have hsm1 : ((N₀⁻¹ : ℝ) : ℂ) • (H_c * (a • R₁ + b • R₂) * H_cᴴ) =
            a • (((N₀⁻¹ : ℝ) : ℂ) • (H_c * R₁ * H_cᴴ)) +
              b • (((N₀⁻¹ : ℝ) : ℂ) • (H_c * R₂ * H_cᴴ)) := by
          rw [Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul, smul_comm ((N₀⁻¹ : ℝ) : ℂ) a,
            smul_comm ((N₀⁻¹ : ℝ) : ℂ) b]
        calc G (a • R₁ + b • R₂)
            = 1 + ((N₀⁻¹ : ℝ) : ℂ) • (H_c * (a • R₁ + b • R₂) * H_cᴴ) := rfl
          _ = (a • 1 + b • 1) +
              (a • (((N₀⁻¹ : ℝ) : ℂ) • (H_c * R₁ * H_cᴴ)) +
                b • (((N₀⁻¹ : ℝ) : ℂ) • (H_c * R₂ * H_cᴴ))) := by
              rw [hsm1]; nth_rw 1 [h1]
          _ = a • G R₁ + b • G R₂ := by simp only [G, smul_add]; abel
      rw [hG_comb, Matrix.realify_add, Matrix.realify_smul, Matrix.realify_smul]
    have hlog_eq : ∀ (R : Matrix (Fin n) (Fin n) ℂ), R.PosSemidef →
        ddChannelCapacity N₀ H_c R =
          (2 * Real.log 2)⁻¹ * Real.log (G R).realify.det := fun R hR ↦ by
      have hpd := hG_pd R hR
      have hdet_pos : 0 < (G R).det := hpd.det_pos
      have him_zero : (G R).det.im = 0 := (Complex.pos_iff.mp hdet_pos).2.symm
      rw [ddChannelCapacity_def, Real.logb, Matrix.det_realify]
      change Real.log (G R).det.re / Real.log 2 =
        (2 * Real.log 2)⁻¹ * Real.log (Complex.normSq (G R).det)
      rw [Complex.normSq_apply, him_zero, mul_zero, add_zero, ← sq, Real.log_pow, Nat.cast_ofNat]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hlog2]
    have hRmix : (a • R₁ + b • R₂).PosSemidef := (hR₁.smul ha).add (hR₂.smul hb)
    have hconc := Matrix.log_det_convex_combination_ge (hG_real_pd R₁ hR₁) (hG_real_pd R₂ hR₂)
      ha hb hab
    rw [← hG_affine] at hconc
    have hc : 0 ≤ (2 * Real.log 2)⁻¹ :=
      inv_nonneg.mpr (mul_nonneg (by norm_num) (Real.log_pos (by norm_num)).le)
    have hscaled := mul_le_mul_of_nonneg_left hconc hc
    rw [hlog_eq R₁ hR₁, hlog_eq R₂ hR₂, hlog_eq (a • R₁ + b • R₂) hRmix]
    simp only [smul_eq_mul]
    linarith

/-- **Hadamard / eigenvalue trace upper bound for DD channel capacity**: for `n ≥ 1`, `0 < N₀`, and
`R_x.PosSemidef`,
`ddChannelCapacity N₀ H_c R_x ≤ n * log₂ (1 + Re(Tr(H_c R_x H_cᴴ)) / (n N₀))`. -/
theorem ddChannelCapacity_le_card_mul_logb {n : ℕ} (hn : 1 ≤ n) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (H_c : Matrix (Fin n) (Fin n) ℂ) {R_x : Matrix (Fin n) (Fin n) ℂ} (hR : R_x.PosSemidef) :
    ddChannelCapacity N₀ H_c R_x ≤
      (n : ℝ) * Real.logb 2 (1 + (H_c * R_x * H_cᴴ).trace.re / ((n : ℝ) * N₀)) := by
  let A : Matrix (Fin n) (Fin n) ℂ := ((N₀⁻¹ : ℝ) : ℂ) • (H_c * R_x * H_cᴴ)
  have hA : A.PosSemidef := by
    have hsm : A = (N₀⁻¹ : ℝ) • (H_c * R_x * H_cᴴ) := by
      ext i j; simp [A, Complex.real_smul]
    rw [hsm]
    exact (posSemidef_conj_mul_self H_c R_x hR).smul (inv_nonneg.mpr hN₀.le)
  obtain ⟨hdet, htr⟩ := det_one_add_posSemidef hA
  let μ : Fin n → ℝ := hA.isHermitian.eigenvalues
  have hμ : ∀ i : Fin n, 0 ≤ μ i := hA.eigenvalues_nonneg
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin n ↦ (n : ℝ)⁻¹) (fun i ↦ 1 + μ i)
    (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
    (by simp [mul_inv_cancel₀ hn_pos.ne'])
    (fun i _ ↦ by linarith [hμ i])
  have hprod_pos : 0 < ∏ i : Fin n, (1 + μ i) :=
    Finset.prod_pos fun i _ ↦ by linarith [hμ i]
  have hrhs_eq : (∑ i : Fin n, (n : ℝ)⁻¹ * (1 + μ i)) =
      1 + (H_c * R_x * H_cᴴ).trace.re / ((n : ℝ) * N₀) := by
    have hAtr : A.trace.re = N₀⁻¹ * (H_c * R_x * H_cᴴ).trace.re := by
      simp [A, Matrix.trace_smul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← htr, hAtr, mul_add,
      inv_mul_cancel₀ hn_pos.ne']
    ring
  have hlhs_eq : (∏ i : Fin n, (1 + μ i) ^ (n : ℝ)⁻¹) =
      (∏ i : Fin n, (1 + μ i)) ^ (n : ℝ)⁻¹ := by
    rw [Real.finsetProd_rpow _ _ fun i _ ↦ by linarith [hμ i]]
  rw [hlhs_eq, hrhs_eq] at hamgm
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hprod_pos _) hamgm
  rw [Real.log_rpow hprod_pos] at hlog
  have hlogb : Real.logb 2 (∏ i : Fin n, (1 + μ i)) ≤
      (n : ℝ) * Real.logb 2 (1 + (H_c * R_x * H_cᴴ).trace.re / ((n : ℝ) * N₀)) := by
    rw [Real.logb, Real.logb]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left hlog hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h1
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right h1 hlog2.le
  simpa only [ddChannelCapacity_def, A, hdet] using hlogb

/-- Power-normalized DD signal set enforcing `((M * N : ℝ)⁻¹) * ‖x‖ = P_T` in
`EuclideanSpace ℂ (Fin (M * N))`. -/
def powerNormalizedSignals (M N : ℕ) (P_T : ℝ) : Set (EuclideanSpace ℂ (Fin (M * N))) :=
  {x | ((M * N : ℝ)⁻¹) * ‖x‖ = P_T}

theorem powerNormalizedSignals_def (M N : ℕ) (P_T : ℝ) :
    powerNormalizedSignals M N P_T = {x | ((M * N : ℝ)⁻¹) * ‖x‖ = P_T} := by
  rfl

@[simp, grind =]
theorem mem_powerNormalizedSignals_iff (M N : ℕ) (P_T : ℝ)
    (x : EuclideanSpace ℂ (Fin (M * N))) :
    x ∈ powerNormalizedSignals M N P_T ↔ ((M * N : ℝ)⁻¹) * ‖x‖ = P_T := by
  rfl

/-- Feasible signal set for the unified ISAC optimization problem: positive-definite Fisher
information `(I x).PosDef`, CRB trace constraint `crbTrace (I x) ≤ T_CRB`, and power constraint
`((M * N : ℝ)⁻¹) * ‖x‖ = P_T`. -/
def isacFeasibleSignals {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : ℕ)
    (I : EuclideanSpace ℂ (Fin (M * N)) → Matrix ι ι ℝ) (T_CRB P_T : ℝ) :
    Set (EuclideanSpace ℂ (Fin (M * N))) :=
  {x | (I x).PosDef ∧ crbTrace (I x) ≤ T_CRB ∧ x ∈ powerNormalizedSignals M N P_T}

theorem isacFeasibleSignals_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : ℕ)
    (I : EuclideanSpace ℂ (Fin (M * N)) → Matrix ι ι ℝ) (T_CRB P_T : ℝ) :
    isacFeasibleSignals M N I T_CRB P_T =
      {x | (I x).PosDef ∧ crbTrace (I x) ≤ T_CRB ∧ x ∈ powerNormalizedSignals M N P_T} := by rfl

@[simp, grind =]
theorem mem_isacFeasibleSignals_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : ℕ)
    (I : EuclideanSpace ℂ (Fin (M * N)) → Matrix ι ι ℝ) (T_CRB P_T : ℝ)
    (x : EuclideanSpace ℂ (Fin (M * N))) :
    x ∈ isacFeasibleSignals M N I T_CRB P_T ↔
      (I x).PosDef ∧ crbTrace (I x) ≤ T_CRB ∧ x ∈ powerNormalizedSignals M N P_T := by rfl

/-- Every ISAC-feasible signal belongs to the power-normalized signal set. -/
theorem isacFeasibleSignals_subset_powerNormalizedSignals {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M N : ℕ) (I : EuclideanSpace ℂ (Fin (M * N)) → Matrix ι ι ℝ)
    (T_CRB P_T : ℝ) :
    isacFeasibleSignals M N I T_CRB P_T ⊆ powerNormalizedSignals M N P_T := fun _ hx ↦ hx.2.2

/-- DD-domain precoded transmit signal $\mathbf{P}_{\rm DD} \mathbf{x}_{\rm DD}$. -/
def precodedSignal {n : ℕ} (P_DD : Matrix (Fin n) (Fin n) ℂ)
    (x_DD : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (P_DD *ᵥ (x_DD : Fin n → ℂ))

theorem precodedSignal_def {n : ℕ} (P_DD : Matrix (Fin n) (Fin n) ℂ)
    (x_DD : EuclideanSpace ℂ (Fin n)) :
    precodedSignal P_DD x_DD = WithLp.toLp 2 (P_DD *ᵥ (x_DD : Fin n → ℂ)) := by rfl

@[simp, grind =]
theorem precodedSignal_apply {n : ℕ} (P_DD : Matrix (Fin n) (Fin n) ℂ)
    (x_DD : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    precodedSignal P_DD x_DD i = (P_DD *ᵥ (x_DD : Fin n → ℂ)) i := by rfl

/-- Rank-one transmit covariance $\mathbf{R}_x = \mathbf{x} \mathbf{x}^{\mathrm{H}}$ associated
to a signal vector `x : EuclideanSpace ℂ (Fin n)`. -/
def rankOneCovariance {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec (x : Fin n → ℂ) (star (x : Fin n → ℂ))

theorem rankOneCovariance_def {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    rankOneCovariance x = Matrix.vecMulVec (x : Fin n → ℂ) (star (x : Fin n → ℂ)) := by rfl

@[simp, grind =]
theorem rankOneCovariance_apply {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    rankOneCovariance x i j = x i * star (x j) := by rfl

/-- Every rank-one outer product `x xᴴ` is positive semidefinite. -/
theorem posSemidef_rankOneCovariance {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    (rankOneCovariance x).PosSemidef := by
  rw [rankOneCovariance_def]
  exact Matrix.posSemidef_vecMulVec_self_star (x : Fin n → ℂ)

/-- Real trace of the rank-one covariance `x xᴴ` equals `‖x‖ ^ 2`. -/
theorem re_trace_rankOneCovariance {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    (rankOneCovariance x).trace.re = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Matrix.trace]
  simp_rw [Matrix.diag_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rankOneCovariance_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Covariance of a DD-precoded signal equals `P_DD * rankOneCovariance x_DD * P_DDᴴ`. -/
theorem rankOneCovariance_precodedSignal {n : ℕ} (P_DD : Matrix (Fin n) (Fin n) ℂ)
    (x_DD : EuclideanSpace ℂ (Fin n)) :
    rankOneCovariance (precodedSignal P_DD x_DD) =
      P_DD * rankOneCovariance x_DD * P_DDᴴ := by
  rw [rankOneCovariance_def, rankOneCovariance_def, precodedSignal_def,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

/-- Trace of the rank-one covariance of `precodedSignal P_DD x_DD` equals
`(P_DD * rankOneCovariance x_DD * P_DDᴴ).trace.re` and `‖precodedSignal P_DD x_DD‖ ^ 2`. -/
theorem re_trace_rankOneCovariance_precodedSignal {n : ℕ} (P_DD : Matrix (Fin n) (Fin n) ℂ)
    (x_DD : EuclideanSpace ℂ (Fin n)) :
    (P_DD * rankOneCovariance x_DD * P_DDᴴ).trace.re = ‖precodedSignal P_DD x_DD‖ ^ 2 := by
  rw [← rankOneCovariance_precodedSignal, re_trace_rankOneCovariance]

/-- Unitary DD precoding (`P_DDᴴ * P_DD = 1`) preserves the Euclidean signal norm. -/
theorem norm_precodedSignal_of_unitary {n : ℕ} {P_DD : Matrix (Fin n) (Fin n) ℂ}
    (hU : P_DDᴴ * P_DD = 1) (x_DD : EuclideanSpace ℂ (Fin n)) :
    ‖precodedSignal P_DD x_DD‖ = ‖x_DD‖ := by
  have hsq : ‖precodedSignal P_DD x_DD‖ ^ 2 = ‖x_DD‖ ^ 2 := by
    rw [← re_trace_rankOneCovariance_precodedSignal, Matrix.trace_mul_cycle, hU, Matrix.one_mul,
      re_trace_rankOneCovariance]
  have h1 : 0 ≤ ‖precodedSignal P_DD x_DD‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x_DD‖ := norm_nonneg _
  nlinarith

/-- Unitary DD precoding (`P_DDᴴ * P_DD = 1`) preserves membership in `powerNormalizedSignals`. -/
theorem precodedSignal_mem_powerNormalizedSignals_iff {M N : ℕ} {P_DD : Matrix (Fin (M * N))
    (Fin (M * N)) ℂ} (hU : P_DDᴴ * P_DD = 1) (P_T : ℝ)
    (x_DD : EuclideanSpace ℂ (Fin (M * N))) :
    precodedSignal P_DD x_DD ∈ powerNormalizedSignals M N P_T ↔
      x_DD ∈ powerNormalizedSignals M N P_T := by
  simp only [mem_powerNormalizedSignals_iff, norm_precodedSignal_of_unitary hU x_DD]

/-- Rank-one DD channel capacity with precoder `P_DD` equals the unprecoded capacity under the
effective channel `H_c * P_DD`. -/
theorem ddChannelCapacity_precodedSignal {n : ℕ} (N₀ : ℝ)
    (H_c P_DD : Matrix (Fin n) (Fin n) ℂ) (x_DD : EuclideanSpace ℂ (Fin n)) :
    ddChannelCapacity N₀ H_c (rankOneCovariance (precodedSignal P_DD x_DD)) =
      ddChannelCapacity N₀ (H_c * P_DD) (rankOneCovariance x_DD) := by
  rw [ddChannelCapacity_def, ddChannelCapacity_def, rankOneCovariance_precodedSignal,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Covariance of the noiseless vectorized communication output `unifiedCommRx H_c x 0` equals
`H_c * rankOneCovariance x * H_cᴴ`. -/
theorem rankOneCovariance_unifiedCommRx_zero {n : ℕ} (H_c : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    rankOneCovariance (WithLp.toLp 2 (unifiedCommRx H_c (x : Fin n → ℂ) 0)) =
      H_c * rankOneCovariance x * H_cᴴ := by
  rw [rankOneCovariance_def, rankOneCovariance_def, unifiedCommRx_def, add_zero,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

/-- Rank-one DD channel capacity expressed directly via the noiseless output covariance of
`unifiedCommRx`. -/
theorem ddChannelCapacity_rankOneCovariance_eq_unifiedCommRx {n : ℕ} (N₀ : ℝ)
    (H_c : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    ddChannelCapacity N₀ H_c (rankOneCovariance x) =
      Real.logb 2 (1 + ((N₀⁻¹ : ℝ) : ℂ) •
        rankOneCovariance (WithLp.toLp 2 (unifiedCommRx H_c (x : Fin n → ℂ) 0))).det.re := by
  rw [ddChannelCapacity_def, rankOneCovariance_unifiedCommRx_zero]

/-- For any power-normalized signal `x_DD ∈ powerNormalizedSignals M N P_T` on a nonempty DD grid,
the rank-one covariance trace equals `‖x_DD‖ ^ 2 = ((M * N : ℝ) * P_T) ^ 2`. -/
theorem re_trace_rankOneCovariance_of_mem_powerNormalized {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {P_T : ℝ} {x_DD : EuclideanSpace ℂ (Fin (M * N))}
    (hx : x_DD ∈ powerNormalizedSignals M N P_T) :
    (rankOneCovariance x_DD).trace.re = ‖x_DD‖ ^ 2 ∧
      ‖x_DD‖ ^ 2 = ((M * N : ℝ) * P_T) ^ 2 := by
  have hMN : (0 : ℝ) < (M * N : ℝ) := by positivity
  have hnorm : ‖x_DD‖ = (M * N : ℝ) * P_T := by
    have h2 := (mem_powerNormalizedSignals_iff M N P_T x_DD).mp hx
    have hmul := congrArg ((M * N : ℝ) * ·) h2
    rwa [← mul_assoc, mul_inv_cancel₀ hMN.ne', one_mul] at hmul
  exact ⟨re_trace_rankOneCovariance x_DD, by rw [hnorm]⟩

/-- Capacity upper bound for a rank-one transmit signal `x_DD` in terms of the Frobenius norm of
`H_c` and `‖x_DD‖ ^ 2`. -/
theorem ddChannelCapacity_rankOneCovariance_le {n : ℕ} (hn : 1 ≤ n) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (H_c : Matrix (Fin n) (Fin n) ℂ) (x_DD : EuclideanSpace ℂ (Fin n)) :
    ddChannelCapacity N₀ H_c (rankOneCovariance x_DD) ≤
      (n : ℝ) * Real.logb 2
        (1 + (∑ i : Fin n, ∑ j : Fin n, ‖H_c i j‖ ^ 2) * ‖x_DD‖ ^ 2 / ((n : ℝ) * N₀)) := by
  have hcap := ddChannelCapacity_le_card_mul_logb hn hN₀ H_c (posSemidef_rankOneCovariance x_DD)
  have hconj : H_c * rankOneCovariance x_DD * H_cᴴ =
      Matrix.vecMulVec (H_c *ᵥ (x_DD : Fin n → ℂ)) (star (H_c *ᵥ (x_DD : Fin n → ℂ))) := by
    rw [rankOneCovariance_def, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  have htr : (H_c * rankOneCovariance x_DD * H_cᴴ).trace.re =
      ∑ i : Fin n, ‖(H_c *ᵥ (x_DD : Fin n → ℂ)) i‖ ^ 2 := by
    rw [hconj, Matrix.trace]
    simp_rw [Matrix.diag_apply]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hcs : (∑ i : Fin n, ‖(H_c *ᵥ (x_DD : Fin n → ℂ)) i‖ ^ 2) ≤
      (∑ i : Fin n, ∑ j : Fin n, ‖H_c i j‖ ^ 2) * ‖x_DD‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc ‖(H_c *ᵥ (x_DD : Fin n → ℂ)) i‖ ^ 2
        = ‖∑ j : Fin n, H_c i j * x_DD j‖ ^ 2 := by simp [Matrix.mulVec, dotProduct]
      _ ≤ (∑ j : Fin n, ‖H_c i j‖ * ‖x_DD j‖) ^ 2 := by
          have htri : ‖∑ j : Fin n, H_c i j * x_DD j‖ ≤ ∑ j : Fin n, ‖H_c i j‖ * ‖x_DD j‖ := by
            calc ‖∑ j : Fin n, H_c i j * x_DD j‖
                ≤ ∑ j : Fin n, ‖H_c i j * x_DD j‖ := norm_sum_le _ _
              _ = ∑ j : Fin n, ‖H_c i j‖ * ‖x_DD j‖ := by
                  refine Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
          exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ j : Fin n, ‖H_c i j‖ ^ 2) * (∑ j : Fin n, ‖x_DD j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖H_c i j‖) (fun j ↦ ‖x_DD j‖)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogb : Real.logb 2 (1 + (H_c * rankOneCovariance x_DD * H_cᴴ).trace.re / ((n : ℝ) * N₀)) ≤
      Real.logb 2
        (1 + (∑ i : Fin n, ∑ j : Fin n, ‖H_c i j‖ ^ 2) * ‖x_DD‖ ^ 2 / ((n : ℝ) * N₀)) := by
    refine Real.logb_le_logb_of_le (by norm_num) ?_ ?_
    · rw [htr]
      have h0 : 0 ≤ ∑ i : Fin n, ‖(H_c *ᵥ (x_DD : Fin n → ℂ)) i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      linarith [div_nonneg h0 (mul_pos hn_pos hN₀).le]
    · rw [htr]
      gcongr
  exact hcap.trans (mul_le_mul_of_nonneg_left hlogb hn_pos.le)

/-- Power-constrained capacity upper bound: any `x_DD ∈ powerNormalizedSignals M N P_T` satisfies
the DD channel capacity upper bound with total squared norm `((M * N : ℝ) * P_T) ^ 2`. -/
theorem ddChannelCapacity_rankOneCovariance_le_of_mem_powerNormalized {M N : ℕ} (hM : 1 ≤ M)
    (hN : 1 ≤ N) {N₀ : ℝ} (hN₀ : 0 < N₀) (H_c : Matrix (Fin (M * N)) (Fin (M * N)) ℂ)
    {P_T : ℝ} {x_DD : EuclideanSpace ℂ (Fin (M * N))}
    (hx : x_DD ∈ powerNormalizedSignals M N P_T) :
    ddChannelCapacity N₀ H_c (rankOneCovariance x_DD) ≤
      ((M * N : ℕ) : ℝ) * Real.logb 2
        (1 + (∑ i : Fin (M * N), ∑ j : Fin (M * N), ‖H_c i j‖ ^ 2) *
          ((M * N : ℝ) * P_T) ^ 2 / (((M * N : ℕ) : ℝ) * N₀)) := by
  have hMN : 1 ≤ M * N := Nat.mul_pos hM hN
  have hpow := (re_trace_rankOneCovariance_of_mem_powerNormalized hM hN hx).2
  simpa only [Nat.cast_mul, hpow] using
    ddChannelCapacity_rankOneCovariance_le hMN hN₀ H_c x_DD

/-- Fisher-information trace lower bound implied by the CRB threshold constraint in
`isacFeasibleSignals`: `(card ι)^2 ≤ (I x_DD).trace * T_CRB`. -/
theorem card_sq_le_trace_mul_T_CRB_of_mem_isacFeasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : ℕ} {I : EuclideanSpace ℂ (Fin (M * N)) → Matrix ι ι ℝ} {T_CRB P_T : ℝ}
    {x_DD : EuclideanSpace ℂ (Fin (M * N))}
    (hx : x_DD ∈ isacFeasibleSignals M N I T_CRB P_T) :
    (Fintype.card ι : ℝ) ^ 2 ≤ (I x_DD).trace * T_CRB := by
  have hcs := card_sq_le_trace_mul_crbTrace hx.1
  have htr_nn : 0 ≤ (I x_DD).trace := hx.1.posSemidef.trace_nonneg
  exact hcs.trans (mul_le_mul_of_nonneg_left hx.2.1 htr_nn)

/-- Joint CRB-trace and DD-capacity tradeoff bounds for every ISAC-feasible waveform
`x_DD ∈ isacFeasibleSignals M N I T_CRB P_T`. -/
theorem isacFeasibleSignals_tradeoff_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (H_c : Matrix (Fin (M * N)) (Fin (M * N)) ℂ)
    {I : EuclideanSpace ℂ (Fin (M * N)) → Matrix ι ι ℝ} {T_CRB P_T : ℝ}
    {x_DD : EuclideanSpace ℂ (Fin (M * N))}
    (hx : x_DD ∈ isacFeasibleSignals M N I T_CRB P_T) :
    0 < crbTrace (I x_DD) ∧
      (Fintype.card ι : ℝ) ^ 2 ≤ (I x_DD).trace * T_CRB ∧
      ddChannelCapacity N₀ H_c (rankOneCovariance x_DD) ≤
        ((M * N : ℕ) : ℝ) * Real.logb 2
          (1 + (∑ i : Fin (M * N), ∑ j : Fin (M * N), ‖H_c i j‖ ^ 2) *
            ((M * N : ℝ) * P_T) ^ 2 / (((M * N : ℕ) : ℝ) * N₀)) :=
  ⟨crbTrace_pos hx.1, card_sq_le_trace_mul_T_CRB_of_mem_isacFeasible hx,
    ddChannelCapacity_rankOneCovariance_le_of_mem_powerNormalized hM hN hN₀ H_c
      (isacFeasibleSignals_subset_powerNormalizedSignals M N I T_CRB P_T hx)⟩

/-- Non-vacuity and threshold-sensitivity witness for `isacFeasibleSignals` on a `2 × 2` DD grid:
both `x₁` and `x₂` satisfy the power constraint `P_T = 5 / 4`, `x₁` meets `crbTrace (I x₁) ≤ 1 / 2`,
while tightening `T_CRB = 1 / 2` excludes the concentrated waveform `x₂`. -/
theorem isacFeasibleSignals_witness_finTwo :
    let I : EuclideanSpace ℂ (Fin (2 * 2)) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x ↦ Matrix.diagonal ![1 + ‖x 0‖ ^ 2, 1 + ‖x 1‖ ^ 2]
    let x₁ : EuclideanSpace ℂ (Fin (2 * 2)) := WithLp.toLp 2 ![3, 4, 0, 0]
    let x₂ : EuclideanSpace ℂ (Fin (2 * 2)) := WithLp.toLp 2 ![5, 0, 0, 0]
    x₁ ∈ isacFeasibleSignals 2 2 I (1 / 2) (5 / 4) ∧
      x₂ ∈ powerNormalizedSignals 2 2 (5 / 4) ∧
      x₂ ∉ isacFeasibleSignals 2 2 I (1 / 2) (5 / 4) := by
  intro I x₁ x₂
  have hx₁_norm : ‖x₁‖ = 5 := by
    have hsq : ∑ i : Fin (2 * 2), ‖x₁ i‖ ^ 2 = 5 ^ 2 := by
      rw [Fin.sum_univ_four]; simp [x₁]; norm_num
    rw [EuclideanSpace.norm_eq, hsq, Real.sqrt_sq (by norm_num)]
  have hx₂_norm : ‖x₂‖ = 5 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp [x₂]
  have hx₁_pow : x₁ ∈ powerNormalizedSignals 2 2 (5 / 4) := by
    rw [mem_powerNormalizedSignals_iff, hx₁_norm]; norm_num
  have hx₂_pow : x₂ ∈ powerNormalizedSignals 2 2 (5 / 4) := by
    rw [mem_powerNormalizedSignals_iff, hx₂_norm]; norm_num
  have hI₁_pd : (I x₁).PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> simp [x₁] <;> norm_num
  have hinv₁ : (I x₁)⁻¹ = Matrix.diagonal ![(10 : ℝ)⁻¹, 17⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [I, x₁] <;> norm_num
  have hinv₂ : (I x₂)⁻¹ = Matrix.diagonal ![(26 : ℝ)⁻¹, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [I, x₂]; norm_num
  have hcrb₁ : crbTrace (I x₁) ≤ 1 / 2 := by
    rw [crbTrace_apply, hinv₁, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have hcrb₂ : ¬ crbTrace (I x₂) ≤ 1 / 2 := by
    rw [crbTrace_apply, hinv₂, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  refine ⟨⟨hI₁_pd, hcrb₁, hx₁_pow⟩, hx₂_pow, fun hx₂ ↦ hcrb₂ hx₂.2.1⟩

end ChannelCapacityAndISAC

/-! ### Sensing Channel Exploitation (Sec. III-C2) -/

section SensingChannelExploitation

/-- Channel cross-correlation matrix $\mathbf{R}_{cs} = \mathbb{E}[\mathbf{H}_c \mathbf{H}_s^H]$
over a probability space `(Ω, P)`. -/
def crossCorrMatrix {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [Fintype ι]
    (H_c H_s : Ω → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ ∫ ω, (H_c ω * (H_s ω)ᴴ) i j ∂P

theorem crossCorrMatrix_def {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [Fintype ι]
    (H_c H_s : Ω → Matrix ι ι ℂ) :
    crossCorrMatrix P H_c H_s = Matrix.of fun i j ↦ ∫ ω, (H_c ω * (H_s ω)ᴴ) i j ∂P := by
  rfl

/-- Entrywise expectation identity for `crossCorrMatrix`. -/
@[simp, grind =]
theorem crossCorrMatrix_apply {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [Fintype ι]
    (H_c H_s : Ω → Matrix ι ι ℂ) (i j : ι) :
    crossCorrMatrix P H_c H_s i j = ∫ ω, (H_c ω * (H_s ω)ᴴ) i j ∂P := by
  rfl

/-- Left linearity of `crossCorrMatrix` under a deterministic matrix factor `D`: if
`H_c ω = D * H_s ω`, then `R_{cs} = D * R_{ss}`. -/
theorem crossCorrMatrix_mul_left {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [Fintype ι] (D : Matrix ι ι ℂ) (H_c H_s : Ω → Matrix ι ι ℂ)
    (hrel : ∀ ω, H_c ω = D * H_s ω)
    (hint : ∀ k j : ι, Integrable (fun ω ↦ (H_s ω * (H_s ω)ᴴ) k j) P) :
    crossCorrMatrix P H_c H_s = D * crossCorrMatrix P H_s H_s := by
  ext i j
  rw [crossCorrMatrix_apply, Matrix.mul_apply]
  simp_rw [crossCorrMatrix_apply]
  have hterm : ∀ k : ι, D i k * ∫ ω, (H_s ω * (H_s ω)ᴴ) k j ∂P =
      ∫ ω, D i k * (H_s ω * (H_s ω)ᴴ) k j ∂P := fun k ↦
    (integral_const_mul (D i k) (fun ω ↦ (H_s ω * (H_s ω)ᴴ) k j)).symm
  simp_rw [hterm]
  rw [← integral_finsetSum _ fun k _ ↦ (hint k j).const_mul (D i k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [hrel ω, Matrix.mul_assoc, Matrix.mul_apply]

/-- When `H_c(ω) = diag(d) H_s(ω)` and the sensing covariance `E[H_s H_sᴴ]` is diagonal, the
cross-correlation matrix `R_{cs}` is diagonal. -/
theorem isDiag_crossCorrMatrix_of_diagonal_mul_left {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (H_c H_s : Ω → Matrix ι ι ℂ)
    (hrel : ∀ ω, H_c ω = Matrix.diagonal d * H_s ω)
    (hint : ∀ k j : ι, Integrable (fun ω ↦ (H_s ω * (H_s ω)ᴴ) k j) P)
    (hdiag : Matrix.IsDiag (crossCorrMatrix P H_s H_s)) :
    Matrix.IsDiag (crossCorrMatrix P H_c H_s) := by
  rw [crossCorrMatrix_mul_left P (Matrix.diagonal d) H_c H_s hrel hint]
  intro i j hij
  rw [Matrix.diagonal_mul]
  change d i * crossCorrMatrix P H_s H_s i j = 0
  rw [hdiag hij, mul_zero]

/-- Under diagonal coupling `H_c(ω) = diag(d) H_s(ω)` and uncorrelated sensing covariance, `R_{cs}`
is weakly diagonally dominant (`∑ j ≠ i, ‖R_{cs} i j‖ ≤ ‖R_{cs} i i‖`). -/
theorem sum_norm_offDiag_crossCorrMatrix_le_diag {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (H_c H_s : Ω → Matrix ι ι ℂ)
    (hrel : ∀ ω, H_c ω = Matrix.diagonal d * H_s ω)
    (hint : ∀ k j : ι, Integrable (fun ω ↦ (H_s ω * (H_s ω)ᴴ) k j) P)
    (hdiag : Matrix.IsDiag (crossCorrMatrix P H_s H_s)) (i : ι) :
    ∑ j ∈ Finset.univ.erase i, ‖crossCorrMatrix P H_c H_s i j‖ ≤
      ‖crossCorrMatrix P H_c H_s i i‖ := by
  have hcs := isDiag_crossCorrMatrix_of_diagonal_mul_left P d H_c H_s hrel hint hdiag
  have hzero : ∑ j ∈ Finset.univ.erase i, ‖crossCorrMatrix P H_c H_s i j‖ = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hcs (Finset.ne_of_mem_erase hj).symm, norm_zero]
  rw [hzero]
  exact norm_nonneg _

/-- Under diagonal coupling `H_c(ω) = diag(d) H_s(ω)` and uncorrelated sensing covariance, `R_{cs}`
is strictly diagonally dominant at every row `i` with `d i ≠ 0` and nonzero sensing variance
`R_{ss} i i ≠ 0`. -/
theorem sum_norm_offDiag_crossCorrMatrix_lt_diag {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (H_c H_s : Ω → Matrix ι ι ℂ)
    (hrel : ∀ ω, H_c ω = Matrix.diagonal d * H_s ω)
    (hint : ∀ k j : ι, Integrable (fun ω ↦ (H_s ω * (H_s ω)ᴴ) k j) P)
    (hdiag : Matrix.IsDiag (crossCorrMatrix P H_s H_s)) {i : ι}
    (hdi : d i ≠ 0) (hss : crossCorrMatrix P H_s H_s i i ≠ 0) :
    ∑ j ∈ Finset.univ.erase i, ‖crossCorrMatrix P H_c H_s i j‖ <
      ‖crossCorrMatrix P H_c H_s i i‖ := by
  have hcs := isDiag_crossCorrMatrix_of_diagonal_mul_left P d H_c H_s hrel hint hdiag
  have hzero : ∑ j ∈ Finset.univ.erase i, ‖crossCorrMatrix P H_c H_s i j‖ = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hcs (Finset.ne_of_mem_erase hj).symm, norm_zero]
  rw [hzero, crossCorrMatrix_mul_left P (Matrix.diagonal d) H_c H_s hrel hint,
    Matrix.diagonal_mul]
  change 0 < ‖d i * crossCorrMatrix P H_s H_s i i‖
  rw [norm_pos_iff]
  exact mul_ne_zero hdi hss

/-- Concrete finite probability-space witness for `crossCorrMatrix`: Rademacher random diagonal
sensing gains `H_s` on `Fin 2` yield strictly diagonally dominant `R_{cs}`. -/
theorem crossCorrMatrix_rademacher_witness :
    let P : Measure (Fin 2) := (2⁻¹ : ENNReal) • Measure.count
    let sgn : Fin 2 → ℂ := fun ω ↦ if ω = 0 then 1 else -1
    let H_s : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun ω ↦ Matrix.diagonal ![sgn ω, (1 : ℂ)]
    let d : Fin 2 → ℂ := ![2, 3]
    let H_c : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun ω ↦ Matrix.diagonal d * H_s ω
    IsProbabilityMeasure P ∧
      Matrix.IsDiag (crossCorrMatrix P H_c H_s) ∧
      ∀ i : Fin 2, ∑ j ∈ Finset.univ.erase i, ‖crossCorrMatrix P H_c H_s i j‖ <
        ‖crossCorrMatrix P H_c H_s i i‖ := by
  intro P sgn H_s d H_c
  have hP : IsProbabilityMeasure P := by
    constructor
    simp [P, Measure.count_univ, ENNReal.inv_mul_cancel]
  have hint : ∀ k j : Fin 2, Integrable (fun ω ↦ (H_s ω * (H_s ω)ᴴ) k j) P :=
    fun _ _ ↦ .of_finite
  have hprod : ∀ ω : Fin 2, H_s ω * (H_s ω)ᴴ = 1 := fun ω ↦ by
    ext i j
    fin_cases ω <;> fin_cases i <;> fin_cases j <;>
      simp [H_s, sgn, Matrix.mul_apply]
  have hRss : crossCorrMatrix P H_s H_s = 1 := by
    ext i j
    rw [crossCorrMatrix_apply]
    simp_rw [hprod]
    simp [integral_const, measureReal_def, measure_univ]
  have hdiag : Matrix.IsDiag (crossCorrMatrix P H_s H_s) := by
    rw [hRss]; exact Matrix.isDiag_one
  refine ⟨hP, isDiag_crossCorrMatrix_of_diagonal_mul_left P d H_c H_s (fun _ ↦ rfl) hint hdiag,
    fun i ↦ sum_norm_offDiag_crossCorrMatrix_lt_diag P d H_c H_s (fun _ ↦ rfl) hint hdiag
      (by fin_cases i <;> norm_num [d]) (by rw [hRss]; simp)⟩

end SensingChannelExploitation

/-! ### Communications-Assisted Sensing (Sec. III-C3, Eq. 24) -/

section CommAssistedSensing

/-- Gaussian delay log-likelihood $\ln p(\hat{\bm{\tau}} \mid \mathbf{p})$ for `t` independent
delay measurements `τ_hat` with mean `‖p‖ / c` and variance `σ ^ 2`. -/
def delayLogLikelihood {t : ℕ} (c σ : ℝ) (τ_hat : Fin t → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -((t : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) -
    (2 * σ ^ 2)⁻¹ * ∑ k : Fin t, (τ_hat k - ‖p‖ / c) ^ 2

theorem delayLogLikelihood_def {t : ℕ} (c σ : ℝ) (τ_hat : Fin t → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    delayLogLikelihood c σ τ_hat p =
      -((t : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) -
        (2 * σ ^ 2)⁻¹ * ∑ k : Fin t, (τ_hat k - ‖p‖ / c) ^ 2 := by
  rfl

@[simp, grind =]
theorem delayLogLikelihood_apply {t : ℕ} (c σ : ℝ) (τ_hat : Fin t → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    delayLogLikelihood c σ τ_hat p =
      -((t : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) -
        (2 * σ ^ 2)⁻¹ * ∑ k : Fin t, (τ_hat k - ‖p‖ / c) ^ 2 := by
  rfl

/-- Orthogonal decomposition of the sum of squared delay residuals around the sample mean
`τ_bar = t⁻¹ * ∑ k, τ_hat k`. -/
theorem delayLogLikelihood_decomp {t : ℕ} (ht : 1 ≤ t) (c σ : ℝ) (τ_hat : Fin t → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    let τ_bar := (t : ℝ)⁻¹ * ∑ k : Fin t, τ_hat k
    delayLogLikelihood c σ τ_hat p =
      -((t : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) -
        (2 * σ ^ 2)⁻¹ * ∑ k : Fin t, (τ_hat k - τ_bar) ^ 2 -
        (2 * σ ^ 2)⁻¹ * (t : ℝ) * (τ_bar - ‖p‖ / c) ^ 2 := by
  intro τ_bar
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hmean : ∑ k : Fin t, (τ_hat k - τ_bar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [τ_bar]
    rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, sub_self]
  have hsum : ∑ k : Fin t, (τ_hat k - ‖p‖ / c) ^ 2 =
      (∑ k : Fin t, (τ_hat k - τ_bar) ^ 2) + (t : ℝ) * (τ_bar - ‖p‖ / c) ^ 2 := by
    have hpt : ∀ k : Fin t, (τ_hat k - ‖p‖ / c) ^ 2 =
        (τ_hat k - τ_bar) ^ 2 + 2 * (τ_hat k - τ_bar) * (τ_bar - ‖p‖ / c) +
          (τ_bar - ‖p‖ / c) ^ 2 := fun k ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hmean, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [delayLogLikelihood_def, hsum]
  ring

private lemma exists_euclideanTwo_norm_eq (r : ℝ) (hr : 0 ≤ r) :
    ∃ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = r := by
  refine ⟨WithLp.toLp 2 ![r, 0], ?_⟩
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.sqrt_sq hr]

/-- **ML Range Optimality Theorem**: for `t ≥ 1`, `c > 0`, `σ > 0`, `p` maximizes
`delayLogLikelihood c σ τ_hat` over `EuclideanSpace ℝ (Fin 2)` iff
`‖p‖ = max 0 (c * ((t : ℝ)⁻¹ * ∑ k, τ_hat k))`. -/
theorem isMaxOn_delayLogLikelihood_iff {t : ℕ} (ht : 1 ≤ t) {c σ : ℝ} (hc : 0 < c)
    (hσ : 0 < σ) (τ_hat : Fin t → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    IsMaxOn (delayLogLikelihood c σ τ_hat) Set.univ p ↔
      ‖p‖ = max 0 (c * ((t : ℝ)⁻¹ * ∑ k : Fin t, τ_hat k)) := by
  let τ_bar : ℝ := (t : ℝ)⁻¹ * ∑ k : Fin t, τ_hat k
  let r_opt : ℝ := max 0 (c * τ_bar)
  have hopt_nonneg : 0 ≤ r_opt := le_max_left 0 _
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hcoeff_pos : 0 < (2 * σ ^ 2)⁻¹ * (t : ℝ) :=
    mul_pos (inv_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos hσ))) ht_pos
  have hdecomp : ∀ q : EuclideanSpace ℝ (Fin 2),
      delayLogLikelihood c σ τ_hat q =
        (-((t : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) -
          (2 * σ ^ 2)⁻¹ * ∑ k : Fin t, (τ_hat k - τ_bar) ^ 2) -
          ((2 * σ ^ 2)⁻¹ * (t : ℝ)) * (τ_bar - ‖q‖ / c) ^ 2 := fun q ↦ by
    simpa [τ_bar] using delayLogLikelihood_decomp ht c σ τ_hat q
  have hsq_opt : ∀ q : EuclideanSpace ℝ (Fin 2),
      (τ_bar - r_opt / c) ^ 2 ≤ (τ_bar - ‖q‖ / c) ^ 2 := fun q ↦ by
    have hq_nonneg : 0 ≤ ‖q‖ := norm_nonneg q
    by_cases hτ : 0 ≤ τ_bar
    · have hr : r_opt = c * τ_bar := max_eq_right (mul_nonneg hc.le hτ)
      rw [hr, mul_div_cancel_left₀ _ hc.ne', sub_self, zero_pow (by norm_num)]
      exact sq_nonneg _
    · have hτ_neg : τ_bar < 0 := lt_of_not_ge hτ
      have hr : r_opt = 0 := max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc.le hτ_neg.le)
      rw [hr, zero_div, sub_zero]
      have h1 : 0 ≤ -τ_bar := by linarith
      have h2 : -τ_bar ≤ ‖q‖ / c - τ_bar := by linarith [div_nonneg hq_nonneg hc.le]
      have hsq : (-τ_bar) ^ 2 ≤ (‖q‖ / c - τ_bar) ^ 2 := by nlinarith
      linarith [show (-τ_bar) ^ 2 = τ_bar ^ 2 by ring,
        show (‖q‖ / c - τ_bar) ^ 2 = (τ_bar - ‖q‖ / c) ^ 2 by ring]
  have hsq_eq_iff : (τ_bar - ‖p‖ / c) ^ 2 = (τ_bar - r_opt / c) ^ 2 ↔ ‖p‖ = r_opt := by
    constructor
    · intro h
      by_cases hτ : 0 ≤ τ_bar
      · have hr : r_opt = c * τ_bar := max_eq_right (mul_nonneg hc.le hτ)
        rw [hr, mul_div_cancel_left₀ _ hc.ne', sub_self, zero_pow (by norm_num)] at h
        have hsub : τ_bar - ‖p‖ / c = 0 := sq_eq_zero_iff.mp h
        have hdiv : ‖p‖ / c = τ_bar := by linarith
        rw [hr, ← hdiv, mul_div_cancel₀ _ hc.ne']
      · have hτ_neg : τ_bar < 0 := lt_of_not_ge hτ
        have hr : r_opt = 0 := max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc.le hτ_neg.le)
        rw [hr, zero_div, sub_zero] at h
        have hdiv : ‖p‖ / c = 0 := by
          have hp0 : 0 ≤ ‖p‖ / c := div_nonneg (norm_nonneg p) hc.le
          nlinarith
        rw [hr]
        exact (div_eq_zero_iff.mp hdiv).resolve_right hc.ne'
    · intro h; rw [h]
  constructor
  · intro hmax
    obtain ⟨q₀, hq₀⟩ := exists_euclideanTwo_norm_eq r_opt hopt_nonneg
    have hle1 : delayLogLikelihood c σ τ_hat q₀ ≤ delayLogLikelihood c σ τ_hat p :=
      hmax (Set.mem_univ q₀)
    have hle2 : delayLogLikelihood c σ τ_hat p ≤ delayLogLikelihood c σ τ_hat q₀ := by
      rw [hdecomp p, hdecomp q₀, hq₀]
      have hq_sq := hsq_opt p
      nlinarith
    have heq := le_antisymm hle2 hle1
    rw [hdecomp p, hdecomp q₀, hq₀] at heq
    have hsq_eq : (τ_bar - ‖p‖ / c) ^ 2 = (τ_bar - r_opt / c) ^ 2 := by
      nlinarith
    exact hsq_eq_iff.mp hsq_eq
  · intro hp q _
    change delayLogLikelihood c σ τ_hat q ≤ delayLogLikelihood c σ τ_hat p
    rw [hdecomp q, hdecomp p, hp]
    have hq_sq := hsq_opt q
    nlinarith

/-- Nonnegative sample-mean specialization of ML range optimality: when
`(t : ℝ)⁻¹ * ∑ k, τ_hat k ≥ 0`, `p` maximizes the delay log-likelihood iff
`‖p‖ = c * ((t : ℝ)⁻¹ * ∑ k, τ_hat k)`. -/
theorem isMaxOn_delayLogLikelihood_iff_of_nonneg {t : ℕ} (ht : 1 ≤ t) {c σ : ℝ} (hc : 0 < c)
    (hσ : 0 < σ) {τ_hat : Fin t → ℝ} (hmean : 0 ≤ (t : ℝ)⁻¹ * ∑ k : Fin t, τ_hat k)
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsMaxOn (delayLogLikelihood c σ τ_hat) Set.univ p ↔
      ‖p‖ = c * ((t : ℝ)⁻¹ * ∑ k : Fin t, τ_hat k) := by
  rw [isMaxOn_delayLogLikelihood_iff ht hc hσ τ_hat p,
    max_eq_right (mul_nonneg hc.le hmean)]

end CommAssistedSensing

/-! ### Potential Applications: Underwater MSML, Optical Transmission, and SAGIN (Sec. IV) -/

section Applications

/-- Underwater multiscale multilag (MSML) channel operator:
$(Hs)(t) = \sum_{i=0}^{P-1} h_i\, s((1 - \alpha_i) t - \tau_i) e^{-j \alpha_i f_c t}$. -/
def msmlChannelOp (P : ℕ) (h : Fin P → ℂ) (τ α : Fin P → ℝ) (f_c : ℝ)
    (s : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ i : Fin P, h i * s ((1 - α i) * t - τ i) *
    Complex.exp (-Complex.I * (α i : ℂ) * (f_c : ℂ) * (t : ℂ))

theorem msmlChannelOp_def (P : ℕ) (h : Fin P → ℂ) (τ α : Fin P → ℝ) (f_c : ℝ) (s : ℝ → ℂ) :
    msmlChannelOp P h τ α f_c s = fun t ↦
      ∑ i : Fin P, h i * s ((1 - α i) * t - τ i) *
        Complex.exp (-Complex.I * (α i : ℂ) * (f_c : ℂ) * (t : ℂ)) := by
  rfl

@[simp, grind =]
theorem msmlChannelOp_apply (P : ℕ) (h : Fin P → ℂ) (τ α : Fin P → ℝ) (f_c : ℝ)
    (s : ℝ → ℂ) (t : ℝ) :
    msmlChannelOp P h τ α f_c s t =
      ∑ i : Fin P, h i * s ((1 - α i) * t - τ i) *
        Complex.exp (-Complex.I * (α i : ℂ) * (f_c : ℂ) * (t : ℂ)) := by
  rfl

@[simp]
theorem msmlChannelOp_zero (P : ℕ) (h : Fin P → ℂ) (τ α : Fin P → ℝ) (f_c : ℝ) :
    msmlChannelOp P h τ α f_c 0 = 0 := by
  ext t; simp [msmlChannelOp_apply]

/-- Additivity of the MSML channel operator in the input waveform `s`. -/
theorem msmlChannelOp_add (P : ℕ) (h : Fin P → ℂ) (τ α : Fin P → ℝ) (f_c : ℝ)
    (s₁ s₂ : ℝ → ℂ) :
    msmlChannelOp P h τ α f_c (s₁ + s₂) =
      msmlChannelOp P h τ α f_c s₁ + msmlChannelOp P h τ α f_c s₂ := by
  ext t
  simp only [msmlChannelOp_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Complex linearity (scalar homogeneity) of the MSML channel operator in `s`. -/
theorem msmlChannelOp_smul (P : ℕ) (h : Fin P → ℂ) (τ α : Fin P → ℝ) (f_c : ℝ)
    (c : ℂ) (s : ℝ → ℂ) :
    msmlChannelOp P h τ α f_c (c • s) = c • msmlChannelOp P h τ α f_c s := by
  ext t
  simp only [msmlChannelOp_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma norm_msml_term_sq (h₀ : ℂ) (τ₀ α₀ f_c : ℝ) (s : ℝ → ℂ) (t : ℝ) :
    ‖h₀ * s ((1 - α₀) * t - τ₀) *
      Complex.exp (-Complex.I * (α₀ : ℂ) * (f_c : ℂ) * (t : ℂ))‖ ^ 2 =
      ‖h₀‖ ^ 2 * ‖s ((1 - α₀) * t - τ₀)‖ ^ 2 := by
  have hexp : ‖Complex.exp (-Complex.I * (α₀ : ℂ) * (f_c : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show -Complex.I * (α₀ : ℂ) * (f_c : ℂ) * (t : ℂ) =
      (((-(α₀ * f_c * t) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, norm_mul, hexp, mul_one, mul_pow]

/-- **Single-path $L^2$-norm scaling identity for the MSML operator**: for `α₀ < 1`, time dilation
scales the signal $L^2$-energy by `(1 - α₀)⁻¹`. -/
theorem integral_norm_sq_msml_singlePath (h₀ : ℂ) (τ₀ : ℝ) {α₀ : ℝ} (hα : α₀ < 1) (f_c : ℝ)
    (s : ℝ → ℂ) :
    ∫ t : ℝ, ‖h₀ * s ((1 - α₀) * t - τ₀) *
        Complex.exp (-Complex.I * (α₀ : ℂ) * (f_c : ℂ) * (t : ℂ))‖ ^ 2 =
      (‖h₀‖ ^ 2 / (1 - α₀)) * ∫ u : ℝ, ‖s u‖ ^ 2 := by
  have h1α : 0 < 1 - α₀ := sub_pos.mpr hα
  simp_rw [norm_msml_term_sq]
  rw [integral_const_mul]
  let g : ℝ → ℝ := fun y ↦ ‖s (y - τ₀)‖ ^ 2
  have hcomp : ∫ t : ℝ, ‖s ((1 - α₀) * t - τ₀)‖ ^ 2 =
      |(1 - α₀)⁻¹| • ∫ y : ℝ, g y :=
    Measure.integral_comp_mul_left g (1 - α₀)
  have hsub : ∫ y : ℝ, g y = ∫ u : ℝ, ‖s u‖ ^ 2 :=
    integral_sub_right_eq_self (fun u ↦ ‖s u‖ ^ 2) τ₀
  rw [hcomp, hsub, smul_eq_mul, abs_of_pos (inv_pos.mpr h1α), div_eq_mul_inv, mul_assoc]

private lemma integrable_norm_sq_msml_term (h₀ : ℂ) (τ₀ : ℝ) {α₀ : ℝ} (hα : α₀ < 1) (f_c : ℝ)
    {s : ℝ → ℂ} (hs : Integrable (fun u : ℝ ↦ ‖s u‖ ^ 2)) :
    Integrable (fun t : ℝ ↦ ‖h₀ * s ((1 - α₀) * t - τ₀) *
      Complex.exp (-Complex.I * (α₀ : ℂ) * (f_c : ℂ) * (t : ℂ))‖ ^ 2) := by
  simp_rw [norm_msml_term_sq]
  have h1 : Integrable (fun y : ℝ ↦ ‖s (y - τ₀)‖ ^ 2) := hs.comp_sub_right τ₀
  have h2 : Integrable (fun t : ℝ ↦ ‖s ((1 - α₀) * t - τ₀)‖ ^ 2) := by
    have hne : 1 - α₀ ≠ 0 := (sub_pos.mpr hα).ne'
    simpa [smul_eq_mul] using (integrable_comp_smul_iff volume (fun y : ℝ ↦ ‖s (y - τ₀)‖ ^ 2)
      hne).mpr h1
  exact h2.const_mul _

/-- **Multi-path $L^2$-norm scaling bound for the MSML operator**: for `α i < 1` and `s ∈ L²(ℝ)`,
`∫ ‖(Hs)(t)‖² dt ≤ P * (∑ i, ‖h i‖² / (1 - α i)) * ∫ ‖s(u)‖² du`. -/
theorem integral_norm_sq_msmlChannelOp_le (P : ℕ) (h : Fin P → ℂ) (τ α : Fin P → ℝ)
    (hα : ∀ i : Fin P, α i < 1) (f_c : ℝ) {s : ℝ → ℂ}
    (hs_int : Integrable (fun u : ℝ ↦ ‖s u‖ ^ 2)) :
    ∫ t : ℝ, ‖msmlChannelOp P h τ α f_c s t‖ ^ 2 ≤
      (P : ℝ) * (∑ i : Fin P, ‖h i‖ ^ 2 / (1 - α i)) * ∫ u : ℝ, ‖s u‖ ^ 2 := by
  let term : Fin P → ℝ → ℂ := fun i t ↦
    h i * s ((1 - α i) * t - τ i) * Complex.exp (-Complex.I * (α i : ℂ) * (f_c : ℂ) * (t : ℂ))
  have hrhs_int : Integrable (fun t : ℝ ↦ (P : ℝ) * ∑ i : Fin P, ‖term i t‖ ^ 2) :=
    (integrable_finsetSum _ fun i _ ↦
      integrable_norm_sq_msml_term (h i) (τ i) (hα i) f_c hs_int).const_mul _
  have hpt : ∀ t : ℝ, ‖msmlChannelOp P h τ α f_c s t‖ ^ 2 ≤
      (P : ℝ) * ∑ i : Fin P, ‖term i t‖ ^ 2 := fun t ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin P))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖term i t‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have htri : ‖msmlChannelOp P h τ α f_c s t‖ ≤ ∑ i : Fin P, ‖term i t‖ := by
      rw [msmlChannelOp_apply]
      exact norm_sum_le _ _
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  have hmono := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    hrhs_int (Filter.Eventually.of_forall hpt)
  have hrhs_eval : (∫ t : ℝ, (P : ℝ) * ∑ i : Fin P, ‖term i t‖ ^ 2) =
      (P : ℝ) * (∑ i : Fin P, ‖h i‖ ^ 2 / (1 - α i)) * ∫ u : ℝ, ‖s u‖ ^ 2 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_norm_sq_msml_term (h i) (τ i) (hα i) f_c hs_int,
      Finset.sum_congr rfl fun i _ ↦ integral_norm_sq_msml_singlePath (h i) (τ i) (hα i) f_c s,
      ← Finset.sum_mul]
    ring
  exact hmono.trans_eq hrhs_eval

/-- Exact reduction of the MSML channel operator to pure delay shifts when `α = 0`. -/
theorem msmlChannelOp_zero_scale (P : ℕ) (h : Fin P → ℂ) (τ : Fin P → ℝ) (f_c : ℝ)
    (s : ℝ → ℂ) (t : ℝ) :
    msmlChannelOp P h τ (fun _ ↦ 0) f_c s t = ∑ i : Fin P, h i * s (t - τ i) := by
  simp only [msmlChannelOp_apply, sub_zero, one_mul, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, mul_one]

/-- When `α₀ = 0`, single-path MSML $L^2$-norm scaling preserves energy up to `‖h₀‖ ^ 2`. -/
theorem integral_norm_sq_msml_singlePath_zero_scale (h₀ : ℂ) (τ₀ f_c : ℝ) (s : ℝ → ℂ) :
    ∫ t : ℝ, ‖msmlChannelOp 1 (fun _ ↦ h₀) (fun _ ↦ τ₀) (fun _ ↦ 0) f_c s t‖ ^ 2 =
      ‖h₀‖ ^ 2 * ∫ u : ℝ, ‖s u‖ ^ 2 := by
  simpa [msmlChannelOp_apply] using integral_norm_sq_msml_singlePath h₀ τ₀ zero_lt_one f_c s

/-- **Static optical multipath specialization (single tap)**: when `ν = 0` (`k₀ = 0`),
ideal-pulse OTFS demodulation produces a pure delay circular shift `α * XDD (l - l₀, k)`. -/
theorem otfsDemod_singlePath_static {M N : ℕ} [NeZero M] [NeZero N] (T Δf : ℝ) (hT : 0 < T)
    (hΔf : 0 < Δf) (hTΔf : T * Δf = 1) (l₀ : Fin M) (τ : ℝ)
    (hτ : τ = (l₀.val : ℝ) / ((M : ℝ) * Δf)) (α : ℂ) (gtx grx : ℝ → ℂ)
    (XDD : Fin M × Fin N → ℂ)
    (hint : ∀ n n' : Fin N, ∀ m m' : Fin M,
      Integrable (fun u : ℝ ↦ gtx u * star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T - τ))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) - (0 : ℂ)) * (u : ℂ))))
    (hbi : ∀ n n' : Fin N, ∀ m m' : Fin M,
      crossAmbiguity grx gtx (((n.val : ℝ) - (n'.val : ℝ)) * T - τ)
        (((m.val : ℝ) - (m'.val : ℝ)) * Δf - 0) = if n = n' ∧ m = m' then 1 else 0)
    (l : Fin M) (k : Fin N) :
    otfsDemod T Δf grx (fun t ↦ α * otfsMod T Δf gtx XDD (t - τ)) (l, k) =
      α * XDD (l - l₀, k) := by
  have hsingle := otfsDemod_singlePath T Δf hT hΔf hTΔf l₀ 0 τ 0 hτ (by simp) α gtx grx XDD
    hint hbi l k
  simpa using hsingle

/-- **Static multipath specialization of `ddCircConv`**: when the DD channel is purely
delay-selective (`H_DD (l', k') = 0` for `k' ≠ 0`), 2D circular convolution reduces to 1D
delay-only circular convolution along each Doppler bin `k`. -/
theorem ddCircConv_static {M N : ℕ} [NeZero N] (G_a : ℂ) (H_DD X_DD W_DD : Fin M × Fin N → ℂ)
    (hstat : ∀ l' : Fin M, ∀ k' : Fin N, k' ≠ 0 → H_DD (l', k') = 0)
    (l : Fin M) (k : Fin N) :
    ddCircConv G_a H_DD X_DD W_DD (l, k) =
      G_a * (∑ l' : Fin M, H_DD (l', 0) * X_DD (l - l', k)) + W_DD (l, k) := by
  rw [ddCircConv_apply, Matrix.circConv2D_apply, Fintype.sum_prod_type]
  have hinner : ∀ l' : Fin M,
      (∑ k' : Fin N, H_DD (l', k') * X_DD (l - l', k - k')) = H_DD (l', 0) * X_DD (l - l', k) :=
    fun l' ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N))]
      have hzero : ∑ k' ∈ Finset.univ.erase (0 : Fin N), H_DD (l', k') * X_DD (l - l', k - k') =
          0 := Finset.sum_eq_zero fun k' hk' ↦ by
        rw [hstat l' k' (Finset.ne_of_mem_erase hk'), zero_mul]
      rw [hzero, add_zero, sub_zero]
  simp_rw [hinner]

/-- **Static optical multi-path OTFS I/O**: when all channel taps have zero Doppler (`k' = 0`),
`otfsDemod` reduces to 1D delay convolution with no Doppler phase distortion. -/
theorem otfsDemod_multiPath_static {M N : ℕ} [NeZero M] [NeZero N] (T Δf : ℝ) (hT : 0 < T)
    (hΔf : 0 < Δf) (hTΔf : T * Δf = 1) (gtx grx : ℝ → ℂ) (H_DD XDD : Fin M × Fin N → ℂ)
    (hstat : ∀ l' : Fin M, ∀ k' : Fin N, k' ≠ 0 → H_DD (l', k') = 0)
    (hint : ∀ l' : Fin M, ∀ k' : Fin N, ∀ n n' : Fin N, ∀ m m' : Fin M,
      Integrable (fun u : ℝ ↦ gtx u * star (grx (u - (((n.val : ℝ) - (n'.val : ℝ)) * T -
        (l'.val : ℝ) / ((M : ℝ) * Δf)))) *
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          (((m.val : ℂ) - (m'.val : ℂ)) * (Δf : ℂ) -
            (((k'.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ)) * (u : ℂ))))
    (hbi : ∀ l' : Fin M, ∀ k' : Fin N, ∀ n n' : Fin N, ∀ m m' : Fin M,
      crossAmbiguity grx gtx (((n.val : ℝ) - (n'.val : ℝ)) * T -
        (l'.val : ℝ) / ((M : ℝ) * Δf))
        (((m.val : ℝ) - (m'.val : ℝ)) * Δf - (k'.val : ℝ) / ((N : ℝ) * T)) =
        if n = n' ∧ m = m' then 1 else 0)
    (l : Fin M) (k : Fin N) :
    otfsDemod T Δf grx (fun t ↦ ∑ l' : Fin M,
        H_DD (l', 0) * otfsMod T Δf gtx XDD (t - (l'.val : ℝ) / ((M : ℝ) * Δf))) (l, k) =
      ∑ l' : Fin M, H_DD (l', 0) * XDD (l - l', k) := by
  have hsum : (fun t : ℝ ↦ ∑ l' : Fin M,
      H_DD (l', 0) * otfsMod T Δf gtx XDD (t - (l'.val : ℝ) / ((M : ℝ) * Δf))) =
      (fun t : ℝ ↦ ∑ k' : Fin N, ∑ l' : Fin M,
        H_DD (l', k') * otfsMod T Δf gtx XDD (t - (l'.val : ℝ) / ((M : ℝ) * Δf)) *
          Complex.exp (2 * ↑Real.pi * Complex.I *
            (((k'.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) * (t : ℂ))) := by
    ext t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N))]
    have hzero : ∑ k' ∈ Finset.univ.erase (0 : Fin N), ∑ l' : Fin M,
        H_DD (l', k') * otfsMod T Δf gtx XDD (t - (l'.val : ℝ) / ((M : ℝ) * Δf)) *
          Complex.exp (2 * ↑Real.pi * Complex.I *
            (((k'.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) * (t : ℂ)) = 0 :=
      Finset.sum_eq_zero fun k' hk' ↦ Finset.sum_eq_zero fun l' _ ↦ by
        rw [hstat l' k' (Finset.ne_of_mem_erase hk'), zero_mul, zero_mul]
    simp only [Fin.val_zero, Nat.cast_zero, zero_div, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one, hzero, add_zero]
  rw [hsum, congrFun (otfsDemod_multiPath T Δf hT hΔf hTΔf gtx grx H_DD XDD hint hbi) (l, k),
    Matrix.circConv2D_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N))]
  have hzero : ∑ k' ∈ Finset.univ.erase (0 : Fin N),
      H_DD (l', k') * Complex.exp (2 * ↑Real.pi * Complex.I *
        (((k'.val : ℝ) / ((N : ℝ) * T) : ℝ) : ℂ) *
        (((l'.val : ℝ) / ((M : ℝ) * Δf) : ℝ) : ℂ)) * XDD (l - l', k - k') = 0 :=
    Finset.sum_eq_zero fun k' hk' ↦ by
      rw [hstat l' k' (Finset.ne_of_mem_erase hk'), zero_mul, zero_mul]
  simp only [Fin.val_zero, Nat.cast_zero, zero_div, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, mul_one, sub_zero, hzero, add_zero]

/-- Uniform TF energy spreading for a DD impulse: each TF bin receives squared magnitude
`((M : ℝ) * (N : ℝ))⁻¹`, and total TF energy is conserved (`= 1`). -/
theorem isfft_ddImpulse_norm_sq {M N : ℕ} [NeZero M] [NeZero N] (l₀ : Fin M) (k₀ : Fin N) :
    (∀ m : Fin M, ∀ n : Fin N,
      ‖isfft (ddImpulse M N l₀ k₀) (m, n)‖ ^ 2 = ((M : ℝ) * (N : ℝ))⁻¹) ∧
      ∑ p : Fin M × Fin N, ‖isfft (ddImpulse M N l₀ k₀) p‖ ^ 2 = 1 := by
  have hpt : ∀ m : Fin M, ∀ n : Fin N,
      ‖isfft (ddImpulse M N l₀ k₀) (m, n)‖ ^ 2 = ((M : ℝ) * (N : ℝ))⁻¹ := fun m n ↦ by
    rw [norm_isfft_ddImpulse, inv_pow, Real.sq_sqrt (by positivity)]
  refine ⟨hpt, ?_⟩
  rw [sum_norm_sq_isfft, Fintype.sum_prod_type]
  have hsum : ∑ l : Fin M, ∑ k : Fin N, ‖ddImpulse M N l₀ k₀ (l, k)‖ ^ 2 = 1 := by
    have hinner : ∀ l : Fin M,
        (∑ k : Fin N, ‖ddImpulse M N l₀ k₀ (l, k)‖ ^ 2) =
          if l = l₀ then (1 : ℝ) else 0 := fun l ↦ by
      by_cases hl : l = l₀
      · subst hl
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        have hzero : ∑ k ∈ Finset.univ.erase k₀, ‖ddImpulse M N l k₀ (l, k)‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            simp [ddImpulse_apply, (Finset.ne_of_mem_erase hk)]
        rw [hzero, add_zero, ddImpulse_apply]
        simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [ddImpulse_apply, hl]
    simp_rw [hinner]
    simp
  exact hsum

/-- **Quasi-periodic symplectic kernel invariance**: shifting integer DD indices `(l, k) : ℤ × ℤ`
by `(M, N)` leaves the symplectic Fourier phase invariant. -/
theorem symplecticPhase_periodic {M N : ℕ} [NeZero M] [NeZero N] (m : Fin M) (n : Fin N)
    (l k : ℤ) :
    Complex.exp (2 * ↑Real.pi * Complex.I *
        ((n.val : ℂ) * ((k + N : ℤ) : ℂ) / (N : ℂ) -
          (m.val : ℂ) * ((l + M : ℤ) : ℂ) / (M : ℂ))) =
      Complex.exp (2 * ↑Real.pi * Complex.I *
        ((n.val : ℂ) * (k : ℂ) / (N : ℂ) - (m.val : ℂ) * (l : ℂ) / (M : ℂ))) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have harg : 2 * ↑Real.pi * Complex.I *
      ((n.val : ℂ) * ((k + N : ℤ) : ℂ) / (N : ℂ) -
        (m.val : ℂ) * ((l + M : ℤ) : ℂ) / (M : ℂ)) =
      2 * ↑Real.pi * Complex.I *
        ((n.val : ℂ) * (k : ℂ) / (N : ℂ) - (m.val : ℂ) * (l : ℂ) / (M : ℂ)) +
      ((((n.val : ℤ) - (m.val : ℤ)) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast
    field_simp [hM, hN]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Modulo-`M` reduction of an integer DD coordinate `l : ℤ` into `Fin M`. -/
def ddGridMod (M : ℕ) [NeZero M] (l : ℤ) : Fin M :=
  ⟨l.natMod M, Int.natMod_lt (NeZero.ne M)⟩

theorem ddGridMod_def (M : ℕ) [NeZero M] (l : ℤ) :
    ddGridMod M l = ⟨l.natMod M, Int.natMod_lt (NeZero.ne M)⟩ := by
  rfl

@[simp, grind =]
theorem ddGridMod_apply (M : ℕ) [NeZero M] (l : ℤ) :
    (ddGridMod M l).val = l.natMod M := by
  rfl

@[simp]
theorem ddGridMod_add_period (M : ℕ) [NeZero M] (l : ℤ) :
    ddGridMod M (l + M) = ddGridMod M l := by
  ext
  simp [ddGridMod_apply, Int.natMod, Int.add_emod_right]

/-- **Quasi-periodic DD shift invariance**: modulo `(M, N)` grid reduction
`(l, k) ↦ (ddGridMod M l, ddGridMod N k)` makes `ddCircConv` periodic under `(l + M, k + N)`. -/
theorem ddCircConv_quasiPeriodic {M N : ℕ} [NeZero M] [NeZero N] (G_a : ℂ)
    (H_DD X_DD W_DD : Fin M × Fin N → ℂ) (l k : ℤ) :
    ddCircConv G_a H_DD X_DD W_DD (ddGridMod M (l + M), ddGridMod N (k + N)) =
      ddCircConv G_a H_DD X_DD W_DD (ddGridMod M l, ddGridMod N k) := by
  rw [ddGridMod_add_period, ddGridMod_add_period]

/-- Symmetrical energy preservation under arbitrary DD delay-Doppler circular shifts `(l₀, k₀)`. -/
theorem sum_norm_sq_circShift2D {M N : ℕ} [NeZero M] [NeZero N] (s : Fin M × Fin N)
    (X : Fin M × Fin N → ℂ) :
    ∑ p : Fin M × Fin N, ‖Matrix.circShift2D s X p‖ ^ 2 = ∑ p : Fin M × Fin N, ‖X p‖ ^ 2 := by
  refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.subRight s.1) (Equiv.subRight s.2))
    _ _ fun p ↦ ?_
  rw [Matrix.circShift2D_apply]
  rfl

end Applications

end Papers.arxiv_2209_05015
