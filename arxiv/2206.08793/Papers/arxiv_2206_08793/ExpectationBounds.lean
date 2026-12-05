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

public import Papers.arxiv_2206_08793.ExpectationPropositions

import Mathlib.Probability.Moments.Variance

/-!
# Average Error Bounds in Frobenius and Spectral Norms (Theorems 3 and 4)

Formalizes Theorems 3 and 4 of Section `\label{sec:2:sub:2:sub:2}` of Diouane, Gürol,
Scotto di Perrotolo, and Vasseur (`arXiv:2206.08793v1`), including the centered squared-Frobenius
remark after Theorem 3.

## Main declarations

* `Papers.arxiv_2206_08793.thm_3_centered`: centered (`Zhat = 0`) squared and non-squared
  Frobenius error bounds (Remark after `\label{thm:3}`).
* `Papers.arxiv_2206_08793.thm_3`: Theorem 3 average Frobenius-norm bound.
* `Papers.arxiv_2206_08793.thm_4_centered`: centered (`Zhat = 0`) spectral-norm bound.
* `Papers.arxiv_2206_08793.thm_4`: Theorem 4 average spectral-norm bound.

## Source correspondence

* `main.tex`, Section `\label{sec:2:sub:2:sub:2}`:
  `\label{thm:3}`, Remark after `\label{thm:3}`, and `\label{thm:4}`.

## Formalization Notes

* `\label{thm:3}` and `\label{thm:4}` (`main.tex:745, 751, 775, 780`) state
  `p ≤ min(rank(A), rank(Cov(Z)))` while dividing by `r - p` (`r = rank(Cov(Z))`). When `p = r`
  and `Zhat ≠ 0`, `r - p = 0` invalidates the stated bound; `thm_3` and `thm_4` require
  `p < CovZ.rank` (while centered variants `thm_3_centered` and `thm_4_centered` hold without
  `p < r`). See `README.md#formalization-notes` and `Errata.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real TauCeti TauCeti.Probability
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2206_08793

/-! ### 1. Frobenius Expectation Bound (Theorem 3 and Centered Remark) -/

section Theorems3And4

private lemma sqrt_integral_le_of_le_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_int : Integrable g μ)
    (hfg : ∀ᵐ x ∂μ, f x ^ 2 ≤ g x) {B : ℝ} (hbound : ∫ x, g x ∂μ ≤ B)
    (hf_bdd : ∃ C : ℝ, ∀ x, f x ≤ C) :
    ∫ x, f x ∂μ ≤ Real.sqrt B := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hf_mem : MemLp f 2 μ := by
    refine MemLp.of_bound hf_meas.aestronglyMeasurable (max 0 C) ?_
    filter_upwards [hf_nn] with x hx
    rw [Real.norm_of_nonneg hx]
    exact (hC x).trans (le_max_right 0 C)
  have hf_sq_int : Integrable (fun x ↦ f x ^ 2) μ := hf_mem.integrable_sq
  have hv := variance_nonneg f μ
  rw [variance_eq_sub hf_mem] at hv
  simp only [Pi.pow_apply] at hv
  have hsq : (∫ x, f x ∂μ) ^ 2 ≤ B := by
    calc (∫ x, f x ∂μ) ^ 2
        ≤ ∫ x, f x ^ 2 ∂μ := le_of_sub_nonneg hv
      _ ≤ ∫ x, g x ∂μ := integral_mono_ae hf_sq_int hg_int hfg
      _ ≤ B := hbound
  exact Real.le_sqrt_of_sq_le hsq

/-- Centered Frobenius bound (Remark after Theorem 3, plus non-squared form):
for `Z ~ N(0, CovZ)` with `Cov_k` invertible, `1 ≤ k`, `k + 1 < p`, `k ≤ m ≤ n`, letting
`a_k = c_F^{tot}(CovZ, Σ_k)` and `b_k = c_F^{tot}(CovZ, I_k)`:
1. `𝔼[‖(I - π(Z)) A‖_F² - ‖(I - π(Z)) A_⊥‖_F²] ≤ min a_k (k · φ(√b_k / √k)² ‖Σ_k‖₂²)`,
2. `𝔼[‖(I - π(Z)) A_k‖_F] ≤ min √a_k (√k · φ(√b_k / √k) ‖Σ_k‖₂)`,
3. `𝔼[‖(I - π(Z)) A‖_F - ‖(I - π(Z)) A_⊥‖_F] ≤ min √a_k (√k · φ(√b_k / √k) ‖Σ_k‖₂)`. -/
theorem thm_3_centered {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (hk1 : 1 ≤ k) (hkp : k + 1 < p)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hunit : IsUnit (projCovTop D k (hkm.trans hnm) CovZ)) :
    let μ := matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) CovZ 1
    let hkn := hkm.trans hnm
    let Sig_k := svdSigmaTop D k (le_min hkn hkm)
    let A_k := svdTrunc D k hkm hnm
    let A_perp := svdResidual D k hkm hnm
    let a_k := cTotF D hkn p CovZ Sig_k
    let b_k := cTotF D hkn p CovZ 1
    (∫ Z, (frobNorm (Z.complRangeProjector * A) ^ 2 -
        frobNorm (Z.complRangeProjector * A_perp) ^ 2) ∂μ ≤
      min a_k ((k : ℝ) * phi (Real.sqrt b_k / Real.sqrt k) ^ 2 *
        Matrix.spectralNorm Sig_k ^ 2)) ∧
    (∫ Z, frobNorm (Z.complRangeProjector * A_k) ∂μ ≤
      min (Real.sqrt a_k) (Real.sqrt k * phi (Real.sqrt b_k / Real.sqrt k) *
        Matrix.spectralNorm Sig_k)) ∧
    (∫ Z, (frobNorm (Z.complRangeProjector * A) -
        frobNorm (Z.complRangeProjector * A_perp)) ∂μ ≤
      min (Real.sqrt a_k) (Real.sqrt k * phi (Real.sqrt b_k / Real.sqrt k) *
        Matrix.spectralNorm Sig_k)) := by
  intro μ hkn Sig_k A_k A_perp a_k b_k
  have hae_om : ∀ᵐ Z ∂μ, ((svdLeftTop D k hkn)ᵀ * Z).rank = k := by
    simpa only [sub_zero] using
      ae_rank_svdLeftTop_mul_sub D hkn (0 : Matrix (Fin n) (Fin p) ℝ) hCov hunit (by omega)
  let T_k : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin (n - k)) (Fin k) ℝ := fun Z ↦
    tangentMatrix ((svdLeftTop D k hkn)ᵀ * Z) ((svdLeftBot D k hkn)ᵀ * Z)
  let S_k : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin (n - k)) (Fin k) ℝ := fun Z ↦
    sineMatrix (T_k Z)
  obtain ⟨-, -, hint_S_sq, hS_sq, hint_S, hS⟩ :=
    prop_1 D hkn hk1 hkp (0 : Matrix (Fin n) (Fin p) ℝ) hCov hunit
  simp only [sub_zero] at hint_S_sq hS_sq hint_S hS
  obtain ⟨-, -, hint_T_sq, hT_sq⟩ :=
    lemma_6 D hkn hkp (0 : Matrix (Fin n) (Fin p) ℝ) hCov hunit Sig_k
  simp only [sub_zero] at hint_T_sq hT_sq
  have hint_fAk := integrable_complRangeProjector_frob μ 0 A_k
  have hint_fA := integrable_complRangeProjector_frob μ 0 A
  have hint_fAp := integrable_complRangeProjector_frob μ 0 A_perp
  have hint_fA_sq := integrable_complRangeProjector_frob_sq μ 0 A
  have hint_fAp_sq := integrable_complRangeProjector_frob_sq μ 0 A_perp
  simp only [sub_zero] at hint_fAk hint_fA hint_fAp hint_fA_sq hint_fAp_sq
  have hm_fAk : Measurable fun Z : Matrix (Fin n) (Fin p) ℝ ↦
      frobNorm (Z.complRangeProjector * A_k) := by
    simpa only [sub_zero] using
      measurable_complRangeProjector_mul_frob (0 : Matrix (Fin n) (Fin p) ℝ) A_k
  have hsq_ae : ∀ᵐ Z ∂μ,
      frobNorm (Z.complRangeProjector * A) ^ 2 -
          frobNorm (Z.complRangeProjector * A_perp) ^ 2 =
        frobNorm (Z.complRangeProjector * A_k) ^ 2 ∧
      frobNorm (Z.complRangeProjector * A_k) ^ 2 ≤
        min (frobNorm (S_k Z) ^ 2 * Matrix.spectralNorm Sig_k ^ 2)
          (frobNorm (T_k Z * Sig_k) ^ 2) := by
    filter_upwards [hae_om] with Z hOm
    exact thm_1_frob hD hnm hkm Z hOm
  have hnonsq_ae : ∀ᵐ Z ∂μ,
      frobNorm (Z.complRangeProjector * A) - frobNorm (Z.complRangeProjector * A_perp) ≤
        frobNorm (Z.complRangeProjector * A_k) ∧
      frobNorm (Z.complRangeProjector * A_k) ≤
        min (frobNorm (S_k Z) * Matrix.spectralNorm Sig_k) (frobNorm (T_k Z * Sig_k)) := by
    filter_upwards [hae_om] with Z hOm
    exact thm_1_frob_non_sq hD hnm hkm Z hOm
  have hsq_bound : ∫ Z, (frobNorm (Z.complRangeProjector * A) ^ 2 -
      frobNorm (Z.complRangeProjector * A_perp) ^ 2) ∂μ ≤
      min a_k ((k : ℝ) * phi (Real.sqrt b_k / Real.sqrt k) ^ 2 *
        Matrix.spectralNorm Sig_k ^ 2) := by
    refine le_min ?_ ?_
    · calc ∫ Z, (frobNorm (Z.complRangeProjector * A) ^ 2 -
              frobNorm (Z.complRangeProjector * A_perp) ^ 2) ∂μ
          ≤ ∫ Z, frobNorm (T_k Z * Sig_k) ^ 2 ∂μ := by
              refine integral_mono_ae (hint_fA_sq.sub hint_fAp_sq) hint_T_sq ?_
              filter_upwards [hsq_ae] with Z ⟨heq, hle⟩
              rw [heq]; exact hle.trans (min_le_right _ _)
        _ = a_k := hT_sq
    · calc ∫ Z, (frobNorm (Z.complRangeProjector * A) ^ 2 -
              frobNorm (Z.complRangeProjector * A_perp) ^ 2) ∂μ
          ≤ ∫ Z, frobNorm (S_k Z) ^ 2 * Matrix.spectralNorm Sig_k ^ 2 ∂μ := by
              refine integral_mono_ae (hint_fA_sq.sub hint_fAp_sq)
                (hint_S_sq.mul_const _) ?_
              filter_upwards [hsq_ae] with Z ⟨heq, hle⟩
              rw [heq]; exact hle.trans (min_le_left _ _)
        _ = (∫ Z, frobNorm (S_k Z) ^ 2 ∂μ) * Matrix.spectralNorm Sig_k ^ 2 :=
              integral_mul_const _ _
        _ ≤ ((k : ℝ) * phi (Real.sqrt b_k / Real.sqrt k) ^ 2) *
              Matrix.spectralNorm Sig_k ^ 2 :=
              mul_le_mul_of_nonneg_right hS_sq (sq_nonneg _)
  have hAk_bound : ∫ Z, frobNorm (Z.complRangeProjector * A_k) ∂μ ≤
      min (Real.sqrt a_k) (Real.sqrt k * phi (Real.sqrt b_k / Real.sqrt k) *
        Matrix.spectralNorm Sig_k) := by
    refine le_min ?_ ?_
    · exact sqrt_integral_le_of_le_sq hm_fAk (ae_of_all _ fun _ ↦ frobNorm_nonneg _)
        hint_T_sq (hsq_ae.mono fun _ h ↦ h.2.trans (min_le_right _ _)) hT_sq.le
        ⟨frobNorm A_k, fun Z ↦ frobNorm_complRangeProjector_mul_le Z A_k⟩
    · calc ∫ Z, frobNorm (Z.complRangeProjector * A_k) ∂μ
          ≤ ∫ Z, frobNorm (S_k Z) * Matrix.spectralNorm Sig_k ∂μ := by
              refine integral_mono_ae hint_fAk (hint_S.mul_const _) ?_
              filter_upwards [hnonsq_ae] with Z ⟨_, hle⟩
              exact hle.trans (min_le_left _ _)
        _ = (∫ Z, frobNorm (S_k Z) ∂μ) * Matrix.spectralNorm Sig_k := integral_mul_const _ _
        _ ≤ (Real.sqrt k * phi (Real.sqrt b_k / Real.sqrt k)) * Matrix.spectralNorm Sig_k :=
              mul_le_mul_of_nonneg_right hS (Matrix.spectralNorm_nonneg _)
  have hsub_bound : ∫ Z, (frobNorm (Z.complRangeProjector * A) -
      frobNorm (Z.complRangeProjector * A_perp)) ∂μ ≤
      min (Real.sqrt a_k) (Real.sqrt k * phi (Real.sqrt b_k / Real.sqrt k) *
        Matrix.spectralNorm Sig_k) := by
    calc ∫ Z, (frobNorm (Z.complRangeProjector * A) -
              frobNorm (Z.complRangeProjector * A_perp)) ∂μ
        ≤ ∫ Z, frobNorm (Z.complRangeProjector * A_k) ∂μ :=
            integral_mono_ae (hint_fA.sub hint_fAp) hint_fAk (hnonsq_ae.mono fun _ h ↦ h.1)
      _ ≤ _ := hAk_bound
  exact ⟨hsq_bound, hAk_bound, hsub_bound⟩

/-- **Theorem 3**: for `Z ~ N(Zhat, CovZ)` with `CovZ.PosSemidef`, `Cov_k`
invertible, `1 ≤ k`, `k + 1 < p < CovZ.rank`, and `k ≤ m ≤ n`:
`𝔼[‖(I - π(Z)) A‖_F - ‖(I - π(Z)) A_⊥‖_F] ≤`
`(e √r / (r - p)) (‖Zhat‖₂ / √λ_r) ‖A_k‖_F + min (√a_k) (√k · φ(√b_k / √k) ‖Σ_k‖₂)`. -/
theorem thm_3 {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (hk1 : 1 ≤ k) (hkp : k + 1 < p)
    (Zhat : Matrix (Fin n) (Fin p) ℝ) {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hpr : p < CovZ.rank) (hunit : IsUnit (projCovTop D k (hkm.trans hnm) CovZ)) :
    let μ := matrixNormalMeasure Zhat CovZ 1
    let hkn := hkm.trans hnm
    let Sig_k := svdSigmaTop D k (le_min hkn hkm)
    let A_k := svdTrunc D k hkm hnm
    let A_perp := svdResidual D k hkm hnm
    let a_k := cTotF D hkn p CovZ Sig_k
    let b_k := cTotF D hkn p CovZ 1
    let shift := (Real.exp 1 * Real.sqrt CovZ.rank / ((CovZ.rank : ℝ) - p)) *
      (Matrix.spectralNorm Zhat / Real.sqrt (covMinNonzeroEig CovZ hCov))
    ∫ Z, (frobNorm (Z.complRangeProjector * A) - frobNorm (Z.complRangeProjector * A_perp)) ∂μ ≤
      shift * frobNorm A_k +
        min (Real.sqrt a_k) (Real.sqrt k * phi (Real.sqrt b_k / Real.sqrt k) *
          Matrix.spectralNorm Sig_k) := by
  intro μ hkn Sig_k A_k A_perp a_k b_k shift
  have hp1 : 1 ≤ p := by omega
  have hprop2 := (prop_2 hD hnm hkm hp1 Zhat hCov hpr).1
  have hthm3 := (thm_3_centered hD hnm hkm hk1 hkp hCov hunit).2.1
  rw [integral_sub_complRangeProjector_frob Zhat hCov A_k] at hprop2
  exact hprop2.trans (add_le_add le_rfl hthm3)

/-- Centered spectral-norm bound (`Zhat = 0` specialization of Theorem 4). -/
theorem thm_4_centered {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (hk1 : 1 ≤ k) (hkp : k + 1 < p)
    {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hunit : IsUnit (projCovTop D k (hkm.trans hnm) CovZ)) :
    let μ := matrixNormalMeasure (0 : Matrix (Fin n) (Fin p) ℝ) CovZ 1
    let hkn := hkm.trans hnm
    let Sig_k := svdSigmaTop D k (le_min hkn hkm)
    let A_k := svdTrunc D k hkm hnm
    let A_perp := svdResidual D k hkm hnm
    let c_k := cTotSp D hkn p CovZ Sig_k
    let d_k := cTotSp D hkn p CovZ 1
    (∫ Z, Matrix.spectralNorm (Z.complRangeProjector * A_k) ∂μ ≤
      min c_k (phi d_k * Matrix.spectralNorm Sig_k)) ∧
    (∫ Z, (Matrix.spectralNorm (Z.complRangeProjector * A) -
        Matrix.spectralNorm (Z.complRangeProjector * A_perp)) ∂μ ≤
      min c_k (phi d_k * Matrix.spectralNorm Sig_k)) := by
  intro μ hkn Sig_k A_k A_perp c_k d_k
  have hae_om : ∀ᵐ Z ∂μ, ((svdLeftTop D k hkn)ᵀ * Z).rank = k := by
    simpa only [sub_zero] using
      ae_rank_svdLeftTop_mul_sub D hkn (0 : Matrix (Fin n) (Fin p) ℝ) hCov hunit (by omega)
  let T_k : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin (n - k)) (Fin k) ℝ := fun Z ↦
    tangentMatrix ((svdLeftTop D k hkn)ᵀ * Z) ((svdLeftBot D k hkn)ᵀ * Z)
  let S_k : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin (n - k)) (Fin k) ℝ := fun Z ↦
    sineMatrix (T_k Z)
  obtain ⟨hint_S, hS, -, -, -, -⟩ :=
    prop_1 D hkn hk1 hkp (0 : Matrix (Fin n) (Fin p) ℝ) hCov hunit
  simp only [sub_zero] at hint_S hS
  obtain ⟨hint_T, hT, -, -⟩ :=
    lemma_6 D hkn hkp (0 : Matrix (Fin n) (Fin p) ℝ) hCov hunit Sig_k
  simp only [sub_zero] at hint_T hT
  have hint_sAk := integrable_complRangeProjector_spectral μ 0 A_k
  have hint_sA := integrable_complRangeProjector_spectral μ 0 A
  have hint_sAp := integrable_complRangeProjector_spectral μ 0 A_perp
  simp only [sub_zero] at hint_sAk hint_sA hint_sAp
  have hnonsq_ae : ∀ᵐ Z ∂μ,
      Matrix.spectralNorm (Z.complRangeProjector * A) -
          Matrix.spectralNorm (Z.complRangeProjector * A_perp) ≤
        Matrix.spectralNorm (Z.complRangeProjector * A_k) ∧
      Matrix.spectralNorm (Z.complRangeProjector * A_k) ≤
        min (Matrix.spectralNorm (S_k Z) * Matrix.spectralNorm Sig_k)
          (Matrix.spectralNorm (T_k Z * Sig_k)) := by
    filter_upwards [hae_om] with Z hOm
    exact thm_1_spectral_non_sq hD hnm hkm Z hOm
  have hAk_bound : ∫ Z, Matrix.spectralNorm (Z.complRangeProjector * A_k) ∂μ ≤
      min c_k (phi d_k * Matrix.spectralNorm Sig_k) := by
    refine le_min ?_ ?_
    · calc ∫ Z, Matrix.spectralNorm (Z.complRangeProjector * A_k) ∂μ
          ≤ ∫ Z, Matrix.spectralNorm (T_k Z * Sig_k) ∂μ := by
              refine integral_mono_ae hint_sAk hint_T ?_
              filter_upwards [hnonsq_ae] with Z ⟨_, hle⟩
              exact hle.trans (min_le_right _ _)
        _ ≤ c_k := hT
    · calc ∫ Z, Matrix.spectralNorm (Z.complRangeProjector * A_k) ∂μ
          ≤ ∫ Z, Matrix.spectralNorm (S_k Z) * Matrix.spectralNorm Sig_k ∂μ := by
              refine integral_mono_ae hint_sAk (hint_S.mul_const _) ?_
              filter_upwards [hnonsq_ae] with Z ⟨_, hle⟩
              exact hle.trans (min_le_left _ _)
        _ = (∫ Z, Matrix.spectralNorm (S_k Z) ∂μ) * Matrix.spectralNorm Sig_k :=
              integral_mul_const _ _
        _ ≤ phi d_k * Matrix.spectralNorm Sig_k :=
              mul_le_mul_of_nonneg_right hS (Matrix.spectralNorm_nonneg _)
  have hsub_bound : ∫ Z, (Matrix.spectralNorm (Z.complRangeProjector * A) -
      Matrix.spectralNorm (Z.complRangeProjector * A_perp)) ∂μ ≤
      min c_k (phi d_k * Matrix.spectralNorm Sig_k) := by
    calc ∫ Z, (Matrix.spectralNorm (Z.complRangeProjector * A) -
              Matrix.spectralNorm (Z.complRangeProjector * A_perp)) ∂μ
        ≤ ∫ Z, Matrix.spectralNorm (Z.complRangeProjector * A_k) ∂μ :=
            integral_mono_ae (hint_sA.sub hint_sAp) hint_sAk (hnonsq_ae.mono fun _ h ↦ h.1)
      _ ≤ _ := hAk_bound
  exact ⟨hAk_bound, hsub_bound⟩

/-- **Theorem 4**: for `Z ~ N(Zhat, CovZ)` with `CovZ.PosSemidef`, `Cov_k`
invertible, `1 ≤ k`, `k + 1 < p < CovZ.rank`, and `k ≤ m ≤ n`:
`𝔼[‖(I - π(Z)) A‖₂ - ‖(I - π(Z)) A_⊥‖₂] ≤`
`(e √r / (r - p)) (‖Zhat‖₂ / √λ_r) ‖A_k‖₂ + min c_k (φ(d_k) ‖Σ_k‖₂)`. -/
theorem thm_4 {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {D : FullSVD n m}
    (hD : D.IsFullSVD A) (hnm : m ≤ n) (hkm : k ≤ m) (hk1 : 1 ≤ k) (hkp : k + 1 < p)
    (Zhat : Matrix (Fin n) (Fin p) ℝ) {CovZ : Matrix (Fin n) (Fin n) ℝ} (hCov : CovZ.PosSemidef)
    (hpr : p < CovZ.rank) (hunit : IsUnit (projCovTop D k (hkm.trans hnm) CovZ)) :
    let μ := matrixNormalMeasure Zhat CovZ 1
    let hkn := hkm.trans hnm
    let Sig_k := svdSigmaTop D k (le_min hkn hkm)
    let A_k := svdTrunc D k hkm hnm
    let A_perp := svdResidual D k hkm hnm
    let c_k := cTotSp D hkn p CovZ Sig_k
    let d_k := cTotSp D hkn p CovZ 1
    let shift := (Real.exp 1 * Real.sqrt CovZ.rank / ((CovZ.rank : ℝ) - p)) *
      (Matrix.spectralNorm Zhat / Real.sqrt (covMinNonzeroEig CovZ hCov))
    ∫ Z, (Matrix.spectralNorm (Z.complRangeProjector * A) -
        Matrix.spectralNorm (Z.complRangeProjector * A_perp)) ∂μ ≤
      shift * Matrix.spectralNorm A_k + min c_k (phi d_k * Matrix.spectralNorm Sig_k) := by
  intro μ hkn Sig_k A_k A_perp c_k d_k shift
  have hp1 : 1 ≤ p := by omega
  have hprop2 := (prop_2 hD hnm hkm hp1 Zhat hCov hpr).2
  have hthm4 := (thm_4_centered hD hnm hkm hk1 hkp hCov hunit).1
  rw [integral_sub_complRangeProjector_spectral Zhat hCov A_k] at hprop2
  exact hprop2.trans (add_le_add le_rfl hthm4)

end Theorems3And4

end Papers.arxiv_2206_08793
