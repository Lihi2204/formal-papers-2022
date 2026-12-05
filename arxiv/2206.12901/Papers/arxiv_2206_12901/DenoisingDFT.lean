module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pongpisit Thanasutives, Takashi Morita,
   Masayuki Numao, Ken-ichi Fukui, "Noise-aware Physics-informed Machine Learning for Robust PDE
   Discovery", arXiv:2206.12901v2, https://arxiv.org/abs/2206.12901, DOI:
   https://doi.org/10.1088/2632-2153/acb1f0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import Mathlib.Analysis.Fourier.ZMod
public import Papers.arxiv_2206_12901.Defs

import PaperLib.Analysis.Fourier.CyclicPlancherel
import PaperLib.Analysis.Fourier.HermitianDFT

/-!
# Frequency-Based Denoising Discrete Fourier Transform (dPINNs)

Formalization of the frequency-based denoising DFT operator (`eq:denoising_dft`) in Step (3) of the
noise-aware Physics-Informed Machine Learning (nPIML) framework (`arXiv:2206.12901`,
`method.tex` lines 124–136 and `result.tex` line 58), proved under standard Lean axioms.

## Main declarations

- **Power spectral density and normalization**: `Papers.arxiv_2206_12901.dftPSD`,
  `Papers.arxiv_2206_12901.normalizedPSD`, `Papers.arxiv_2206_12901.sum_dftPSD_eq`,
  `Papers.arxiv_2206_12901.sampleMean_dftPSD_eq`,
  `Papers.arxiv_2206_12901.sampleMean_normalizedPSD`,
  `Papers.arxiv_2206_12901.unbiasedSampleVariance_normalizedPSD`.
- **Thresholding and spectral dichotomy**: `Papers.arxiv_2206_12901.dftThreshold`,
  `Papers.arxiv_2206_12901.dftThreshold_eq_linear_comb_of_pos`,
  `Papers.arxiv_2206_12901.dftThreshold_lt_sup'_iff`,
  `Papers.arxiv_2206_12901.exists_dftThreshold_lt_dftPSD_iff`,
  `Papers.arxiv_2206_12901.forall_dftPSD_le_dftThreshold_iff`,
  `Papers.arxiv_2206_12901.exists_dftPSD_lt_dftThreshold`.
- **Reconstruction, low-PSD noise, orthogonality, and real preservation**:
  `Papers.arxiv_2206_12901.dftThresholded`, `Papers.arxiv_2206_12901.dftSignalRecon`,
  `Papers.arxiv_2206_12901.dftLowPsdNoise`, `Papers.arxiv_2206_12901.realDftNoise`,
  `Papers.arxiv_2206_12901.dftSignalRecon_add_dftLowPsdNoise`,
  `Papers.arxiv_2206_12901.sum_inner_dftSignalRecon_dftLowPsdNoise`,
  `Papers.arxiv_2206_12901.sum_norm_dftSignalRecon_sq_add_sum_norm_dftLowPsdNoise_sq`,
  `Papers.arxiv_2206_12901.dftSignalRecon_ofReal_im`,
  `Papers.arxiv_2206_12901.dftLowPsdNoise_ofReal_im`,
  `Papers.arxiv_2206_12901.sum_sq_realDftNoise_le`.
- **Non-vacuity witness**:
  `Papers.arxiv_2206_12901.exists_nontrivial_zmodFour_denoisingDFT_witness`.
-/

public section

namespace Papers.arxiv_2206_12901

open scoped BigOperators InnerProductSpace ZMod

/-! ### Private Standardization Helpers -/

private lemma sum_sub_sampleMean_div_std {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    ∑ i : ι, (y i - ProbabilityTheory.sampleMean y) /
      ProbabilityTheory.unbiasedSampleStdDev y = 0 := by
  simp_rw [← Finset.sum_div]
  have hsum : ∑ i : ι, (y i - ProbabilityTheory.sampleMean y) = 0 := by
    simpa only [ProbabilityTheory.centerVec_apply] using ProbabilityTheory.sum_centerVec y
  rw [hsum, zero_div]

private lemma unbiasedSampleVariance_sub_sampleMean_div_std {ι : Type*} [Fintype ι]
    {y : ι → ℝ} (hV : 0 < ProbabilityTheory.unbiasedSampleVariance y) :
    ProbabilityTheory.unbiasedSampleVariance
      (fun i ↦ (y i - ProbabilityTheory.sampleMean y) /
        ProbabilityTheory.unbiasedSampleStdDev y) = 1 := by
  let z : ι → ℝ := fun i ↦ (y i - ProbabilityTheory.sampleMean y) /
    ProbabilityTheory.unbiasedSampleStdDev y
  have hm : ProbabilityTheory.sampleMean z = 0 := by
    rw [ProbabilityTheory.sampleMean_apply, sum_sub_sampleMean_div_std, zero_div]
  have hvar : ProbabilityTheory.unbiasedSampleVariance z =
      ProbabilityTheory.unbiasedSampleVariance y /
        ProbabilityTheory.unbiasedSampleVariance y := by
    rw [ProbabilityTheory.unbiasedSampleVariance_def, hm]
    simp only [sub_zero, z, div_pow, ← Finset.sum_div,
      ProbabilityTheory.unbiasedSampleStdDev_sq]
    rw [div_right_comm]
    simp only [← ProbabilityTheory.unbiasedSampleVariance_def]
  rw [hvar, div_self hV.ne']

/-! ### 1. Denoising Discrete Fourier Transform -/

section DenoisingDFT

/-- Power spectral density `PSD_k(ψ) = ‖ZMod.dft ψ k‖^2 / N`. -/
noncomputable def dftPSD {N : ℕ} [NeZero N] (ψ : ZMod N → ℂ) (k : ZMod N) : ℝ :=
  ‖ZMod.dft ψ k‖ ^ 2 / (N : ℝ)

lemma dftPSD_def {N : ℕ} [NeZero N] (ψ : ZMod N → ℂ) :
    dftPSD ψ = fun k ↦ ‖ZMod.dft ψ k‖ ^ 2 / (N : ℝ) := by rfl

@[simp, grind =]
lemma dftPSD_apply {N : ℕ} [NeZero N] (ψ : ZMod N → ℂ) (k : ZMod N) :
    dftPSD ψ k = ‖ZMod.dft ψ k‖ ^ 2 / (N : ℝ) := by rfl

/-- `dftPSD ψ k` is always nonnegative. -/
theorem dftPSD_nonneg {N : ℕ} [NeZero N] (ψ : ZMod N → ℂ) (k : ZMod N) : 0 ≤ dftPSD ψ k := by
  rw [dftPSD_apply]; positivity

/-- The zero signal has identically zero PSD. -/
theorem dftPSD_zero {N : ℕ} [NeZero N] (k : ZMod N) : dftPSD (0 : ZMod N → ℂ) k = 0 := by
  rw [dftPSD_apply, map_zero, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, zero_div]

/-- Constant complex scaling scales `dftPSD` by `‖c‖^2`. -/
theorem dftPSD_const_mul {N : ℕ} [NeZero N] (c : ℂ) (ψ : ZMod N → ℂ) (k : ZMod N) :
    dftPSD (fun n ↦ c * ψ n) k = ‖c‖ ^ 2 * dftPSD ψ k := by
  have hsmul : (fun n ↦ c * ψ n) = c • ψ := by rfl
  rw [dftPSD_apply, hsmul, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    mul_div_assoc, dftPSD_apply]

/-- Conjugate symmetry of real-signal DFTs makes `dftPSD` even in frequency `k`. -/
theorem dftPSD_neg_of_ofReal {N : ℕ} [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) :
    dftPSD (fun n ↦ (x n : ℂ)) (-k) = dftPSD (fun n ↦ (x n : ℂ)) k := by
  rw [dftPSD_apply, dftPSD_apply,
    ZMod.dft_real_isHermitianFreq (x := fun n ↦ (x n : ℂ)) (fun _ ↦ Complex.ofReal_im _) k,
    norm_star]

/-- Parseval identity for `dftPSD`: `∑ k, dftPSD ψ k = ∑ j, ‖ψ j‖^2`. -/
theorem sum_dftPSD_eq {N : ℕ} [NeZero N] (ψ : ZMod N → ℂ) :
    ∑ k : ZMod N, dftPSD ψ k = ∑ j : ZMod N, ‖ψ j‖ ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp_rw [dftPSD_apply, ← Finset.sum_div, ZMod.sum_norm_dft_sq_eq, mul_div_cancel_left₀ _ hN0]

/-- Sample mean of `dftPSD ψ` equals the mean squared signal norm `(∑ j, ‖ψ j‖^2) / N`. -/
theorem sampleMean_dftPSD_eq {N : ℕ} [NeZero N] (ψ : ZMod N → ℂ) :
    ProbabilityTheory.sampleMean (dftPSD ψ) = (∑ j : ZMod N, ‖ψ j‖ ^ 2) / (N : ℝ) := by
  rw [ProbabilityTheory.sampleMean_apply, ZMod.card, sum_dftPSD_eq]

/-- Normalized power spectral density `(PSD_k - E(PSD)) / √V(PSD)`. Totalized to `0` when
`V(PSD) = 0`. -/
noncomputable def normalizedPSD {N : ℕ} [NeZero N] (ψ : ZMod N → ℂ) (k : ZMod N) : ℝ :=
  (dftPSD ψ k - ProbabilityTheory.sampleMean (dftPSD ψ)) /
    ProbabilityTheory.unbiasedSampleStdDev (dftPSD ψ)

lemma normalizedPSD_def {N : ℕ} [NeZero N] (ψ : ZMod N → ℂ) :
    normalizedPSD ψ = fun k ↦
      (dftPSD ψ k - ProbabilityTheory.sampleMean (dftPSD ψ)) /
        ProbabilityTheory.unbiasedSampleStdDev (dftPSD ψ) := by rfl

@[simp, grind =]
lemma normalizedPSD_apply {N : ℕ} [NeZero N] (ψ : ZMod N → ℂ) (k : ZMod N) :
    normalizedPSD ψ k =
      (dftPSD ψ k - ProbabilityTheory.sampleMean (dftPSD ψ)) /
        ProbabilityTheory.unbiasedSampleStdDev (dftPSD ψ) := by rfl

/-- Symmetry of `normalizedPSD` in frequency `k` for real-valued signals. -/
theorem normalizedPSD_neg_of_ofReal {N : ℕ} [NeZero N] (x : ZMod N → ℝ) (k : ZMod N) :
    normalizedPSD (fun n ↦ (x n : ℂ)) (-k) = normalizedPSD (fun n ↦ (x n : ℂ)) k := by
  rw [normalizedPSD_apply, normalizedPSD_apply, dftPSD_neg_of_ofReal]

/-- Degeneracy guard: when `unbiasedSampleVariance (dftPSD ψ) = 0`, `normalizedPSD ψ` vanishes
identically. -/
theorem normalizedPSD_eq_zero_of_unbiasedVariance_eq_zero {N : ℕ} [NeZero N] {ψ : ZMod N → ℂ}
    (hV : ProbabilityTheory.unbiasedSampleVariance (dftPSD ψ) = 0) (k : ZMod N) :
    normalizedPSD ψ k = 0 := by
  rw [normalizedPSD_apply, ProbabilityTheory.unbiasedSampleStdDev_def, hV, Real.sqrt_zero,
    div_zero]

/-- The sample mean of `normalizedPSD ψ` is unconditionally `0`. -/
theorem sampleMean_normalizedPSD {N : ℕ} [NeZero N] (ψ : ZMod N → ℂ) :
    ProbabilityTheory.sampleMean (normalizedPSD ψ) = 0 := by
  rw [ProbabilityTheory.sampleMean_apply,
    show ∑ k : ZMod N, normalizedPSD ψ k = 0 from by
      simpa only [normalizedPSD_def] using sum_sub_sampleMean_div_std (dftPSD ψ), zero_div]

/-- When `0 < unbiasedSampleVariance (dftPSD ψ)`, `normalizedPSD ψ` has unit unbiased sample
variance. -/
theorem unbiasedSampleVariance_normalizedPSD {N : ℕ} [NeZero N] {ψ : ZMod N → ℂ}
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance (dftPSD ψ)) :
    ProbabilityTheory.unbiasedSampleVariance (normalizedPSD ψ) = 1 :=
  unbiasedSampleVariance_sub_sampleMean_div_std hV

/-- Denoising DFT power threshold `ζ = E(PSD) + α * max_k(normalizedPSD_k) * √V(PSD)`, using
`Finset.sup'` over `ZMod N`. -/
noncomputable def dftThreshold {N : ℕ} [NeZero N] (α : ℝ) (ψ : ZMod N → ℂ) : ℝ :=
  ProbabilityTheory.sampleMean (dftPSD ψ) +
    α * ((Finset.univ : Finset (ZMod N)).sup' ⟨0, Finset.mem_univ 0⟩ (normalizedPSD ψ)) *
      ProbabilityTheory.unbiasedSampleStdDev (dftPSD ψ)

lemma dftThreshold_def {N : ℕ} [NeZero N] (α : ℝ) (ψ : ZMod N → ℂ) :
    dftThreshold α ψ = ProbabilityTheory.sampleMean (dftPSD ψ) +
      α * ((Finset.univ : Finset (ZMod N)).sup' ⟨0, Finset.mem_univ 0⟩ (normalizedPSD ψ)) *
        ProbabilityTheory.unbiasedSampleStdDev (dftPSD ψ) := by rfl

@[simp, grind =]
lemma dftThreshold_apply {N : ℕ} [NeZero N] (α : ℝ) (ψ : ZMod N → ℂ) :
    dftThreshold α ψ = ProbabilityTheory.sampleMean (dftPSD ψ) +
      α * ((Finset.univ : Finset (ZMod N)).sup' ⟨0, Finset.mem_univ 0⟩ (normalizedPSD ψ)) *
        ProbabilityTheory.unbiasedSampleStdDev (dftPSD ψ) := by rfl

private lemma sup'_normalizedPSD_eq_of_pos {N : ℕ} [NeZero N] {ψ : ZMod N → ℂ}
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance (dftPSD ψ)) :
    (Finset.univ : Finset (ZMod N)).sup' ⟨0, Finset.mem_univ 0⟩ (normalizedPSD ψ) =
      ((Finset.univ : Finset (ZMod N)).sup' ⟨0, Finset.mem_univ 0⟩ (dftPSD ψ) -
        ProbabilityTheory.sampleMean (dftPSD ψ)) /
        ProbabilityTheory.unbiasedSampleStdDev (dftPSD ψ) := by
  let hne : (Finset.univ : Finset (ZMod N)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hS : 0 < ProbabilityTheory.unbiasedSampleStdDev (dftPSD ψ) := by
    rw [ProbabilityTheory.unbiasedSampleStdDev_def]; exact Real.sqrt_pos.mpr hV
  refine le_antisymm (Finset.sup'_le hne _ fun k _ ↦ ?_) ?_
  · rw [normalizedPSD_apply]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Finset.le_sup' (dftPSD ψ) (Finset.mem_univ k)) _) hS.le
  · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne (dftPSD ψ)
    rw [hk₀]
    exact Finset.le_sup' (normalizedPSD ψ) (Finset.mem_univ k₀)

private lemma sampleMean_le_sup'_dftPSD {N : ℕ} [NeZero N] (ψ : ZMod N → ℂ) :
    ProbabilityTheory.sampleMean (dftPSD ψ) ≤
      (Finset.univ : Finset (ZMod N)).sup' ⟨0, Finset.mem_univ 0⟩ (dftPSD ψ) := by
  let hne : (Finset.univ : Finset (ZMod N)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [ProbabilityTheory.sampleMean_apply, ZMod.card, div_le_iff₀ hNpos]
  calc ∑ k : ZMod N, dftPSD ψ k
      ≤ ∑ _k : ZMod N, Finset.univ.sup' hne (dftPSD ψ) :=
        Finset.sum_le_sum fun k _ ↦ Finset.le_sup' (dftPSD ψ) (Finset.mem_univ k)
    _ = Finset.univ.sup' hne (dftPSD ψ) * N := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_comm]

/-- Constant-PSD boundary case: when `unbiasedSampleVariance (dftPSD ψ) = 0`, `dftThreshold α ψ`
collapses to `sampleMean (dftPSD ψ)` and equals `dftPSD ψ k` at every frequency `k`. -/
theorem dftThreshold_eq_of_unbiasedVariance_eq_zero {N : ℕ} [NeZero N] {ψ : ZMod N → ℂ}
    (hV : ProbabilityTheory.unbiasedSampleVariance (dftPSD ψ) = 0) (α : ℝ) (k : ZMod N) :
    dftThreshold α ψ = ProbabilityTheory.sampleMean (dftPSD ψ) ∧
      dftThreshold α ψ = dftPSD ψ k := by
  have hT : dftThreshold α ψ = ProbabilityTheory.sampleMean (dftPSD ψ) := by
    rw [dftThreshold_apply, ProbabilityTheory.unbiasedSampleStdDev_def, hV, Real.sqrt_zero,
      mul_zero, add_zero]
  refine ⟨hT, ?_⟩
  rw [hT, ProbabilityTheory.sampleMean_apply, ZMod.card]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases hN2 : 2 ≤ Fintype.card (ZMod N)
  · have hconst := (ProbabilityTheory.unbiasedSampleVariance_eq_zero_iff hN2 (dftPSD ψ)).mp hV
    rw [Finset.sum_congr rfl fun j _ ↦ hconst j k, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_div_cancel_left₀ _ hN0]
  · have hsub : Subsingleton (ZMod N) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hcard : N = 1 := by
      simpa [ZMod.card] using Fintype.card_eq_one_iff.mpr ⟨k, fun j ↦ Subsingleton.elim j k⟩
    have hN1 : (N : ℝ) = 1 := by exact_mod_cast hcard
    have huniv : (Finset.univ : Finset (ZMod N)) = {k} := by
      ext j; simp [Subsingleton.elim j k]
    rw [huniv, Finset.sum_singleton, hN1, div_one]

/-- Exact convex/affine simplification when `0 < V(PSD)`:
`dftThreshold α ψ = (1 - α) * E(PSD) + α * max_k(PSD_k)`. -/
theorem dftThreshold_eq_linear_comb_of_pos {N : ℕ} [NeZero N] {ψ : ZMod N → ℂ}
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance (dftPSD ψ)) (α : ℝ) :
    dftThreshold α ψ =
      (1 - α) * ProbabilityTheory.sampleMean (dftPSD ψ) +
        α * (Finset.univ : Finset (ZMod N)).sup' ⟨0, Finset.mem_univ 0⟩ (dftPSD ψ) := by
  have hS : ProbabilityTheory.unbiasedSampleStdDev (dftPSD ψ) ≠ 0 := by
    rw [ProbabilityTheory.unbiasedSampleStdDev_def]; exact (Real.sqrt_pos.mpr hV).ne'
  rw [dftThreshold_apply, sup'_normalizedPSD_eq_of_pos hV, mul_assoc, div_mul_cancel₀ _ hS]
  ring

/-- For any `0 ≤ α`, `dftThreshold α ψ` is unconditionally nonnegative. -/
theorem dftThreshold_nonneg {N : ℕ} [NeZero N] {α : ℝ} (hα : 0 ≤ α) (ψ : ZMod N → ℂ) :
    0 ≤ dftThreshold α ψ := by
  have hE : 0 ≤ ProbabilityTheory.sampleMean (dftPSD ψ) := by
    rw [ProbabilityTheory.sampleMean_apply]
    exact div_nonneg (Finset.sum_nonneg fun k _ ↦ dftPSD_nonneg ψ k) (Nat.cast_nonneg _)
  rcases (ProbabilityTheory.unbiasedSampleVariance_nonneg (dftPSD ψ)).eq_or_lt with hV0 | hVpos
  · rw [(dftThreshold_eq_of_unbiasedVariance_eq_zero hV0.symm α 0).1]; exact hE
  · rw [dftThreshold_eq_linear_comb_of_pos hVpos α]
    nlinarith [sampleMean_le_sup'_dftPSD ψ]

/-- When `0 < unbiasedSampleVariance (dftPSD ψ)`, the sample mean of the PSD is strictly smaller
than its maximum. -/
theorem sampleMean_dftPSD_lt_sup'_of_pos {N : ℕ} [NeZero N] {ψ : ZMod N → ℂ}
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance (dftPSD ψ)) :
    ProbabilityTheory.sampleMean (dftPSD ψ) <
      (Finset.univ : Finset (ZMod N)).sup' ⟨0, Finset.mem_univ 0⟩ (dftPSD ψ) := by
  let hne : (Finset.univ : Finset (ZMod N)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  let M_psd : ℝ := Finset.univ.sup' hne (dftPSD ψ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hnot : ∃ k₀ : ZMod N, dftPSD ψ k₀ < M_psd := by
    by_contra hall
    push Not at hall
    have hfun : dftPSD ψ = fun _ ↦ M_psd := funext fun k ↦
      le_antisymm (Finset.le_sup' (dftPSD ψ) (Finset.mem_univ k)) (hall k)
    exact hV.ne' (by rw [hfun, ProbabilityTheory.unbiasedSampleVariance_const])
  obtain ⟨k₀, hk₀⟩ := hnot
  rw [ProbabilityTheory.sampleMean_apply, ZMod.card, div_lt_iff₀ hNpos]
  calc ∑ k : ZMod N, dftPSD ψ k
      < ∑ _k : ZMod N, M_psd :=
        Finset.sum_lt_sum (fun k _ ↦ Finset.le_sup' (dftPSD ψ) (Finset.mem_univ k))
          ⟨k₀, Finset.mem_univ k₀, hk₀⟩
    _ = M_psd * N := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_comm]

/-- Sharp threshold separation when `0 < V(PSD)`: `dftThreshold α ψ < max_k(PSD_k)` iff
`α < 1`. -/
theorem dftThreshold_lt_sup'_iff {N : ℕ} [NeZero N] {ψ : ZMod N → ℂ}
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance (dftPSD ψ)) (α : ℝ) :
    dftThreshold α ψ < (Finset.univ : Finset (ZMod N)).sup' ⟨0, Finset.mem_univ 0⟩ (dftPSD ψ) ↔
      α < 1 := by
  have hlt := sampleMean_dftPSD_lt_sup'_of_pos hV
  rw [dftThreshold_eq_linear_comb_of_pos hV α]
  constructor <;> intro h <;> nlinarith

/-- Mode-retention equivalence when `0 < V(PSD)`: some frequency strictly exceeds
`dftThreshold α ψ` iff `α < 1`. -/
theorem exists_dftThreshold_lt_dftPSD_iff {N : ℕ} [NeZero N] {ψ : ZMod N → ℂ}
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance (dftPSD ψ)) (α : ℝ) :
    (∃ k : ZMod N, dftThreshold α ψ < dftPSD ψ k) ↔ α < 1 := by
  let hne : (Finset.univ : Finset (ZMod N)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  rw [← dftThreshold_lt_sup'_iff hV α]
  refine ⟨fun ⟨k, hk⟩ ↦ lt_of_lt_of_le hk (Finset.le_sup' (dftPSD ψ) (Finset.mem_univ k)),
    fun hlt ↦ ?_⟩
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne (dftPSD ψ)
  exact ⟨k₀, hk₀ ▸ hlt⟩

/-- Mode-removal equivalence when `0 < V(PSD)`: every frequency lies at or below
`dftThreshold α ψ` iff `1 ≤ α`. -/
theorem forall_dftPSD_le_dftThreshold_iff {N : ℕ} [NeZero N] {ψ : ZMod N → ℂ}
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance (dftPSD ψ)) (α : ℝ) :
    (∀ k : ZMod N, dftPSD ψ k ≤ dftThreshold α ψ) ↔ 1 ≤ α := by
  have h := not_congr (exists_dftThreshold_lt_dftPSD_iff hV α)
  push Not at h
  exact h

/-- Whenever `0 < V(PSD)` and `0 ≤ α`, at least one frequency mode lies strictly below
`dftThreshold α ψ`. -/
theorem exists_dftPSD_lt_dftThreshold {N : ℕ} [NeZero N] {ψ : ZMod N → ℂ}
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance (dftPSD ψ)) {α : ℝ} (hα : 0 ≤ α) :
    ∃ k : ZMod N, dftPSD ψ k < dftThreshold α ψ := by
  have hle : ProbabilityTheory.sampleMean (dftPSD ψ) ≤ dftThreshold α ψ := by
    rw [dftThreshold_eq_linear_comb_of_pos hV α]
    nlinarith [sampleMean_dftPSD_lt_sup'_of_pos hV]
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ 0⟩ (dftPSD ψ)
  have hlt0 : ProbabilityTheory.sampleMean (dftPSD ψ) < dftPSD ψ k₀ :=
    hk₀ ▸ sampleMean_dftPSD_lt_sup'_of_pos hV
  have hnot : ∃ k : ZMod N, dftPSD ψ k < ProbabilityTheory.sampleMean (dftPSD ψ) := by
    by_contra hall
    push Not at hall
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hsum_gt : (N : ℝ) * ProbabilityTheory.sampleMean (dftPSD ψ) <
        ∑ k : ZMod N, dftPSD ψ k := by
      calc (N : ℝ) * ProbabilityTheory.sampleMean (dftPSD ψ)
          = ∑ _k : ZMod N, ProbabilityTheory.sampleMean (dftPSD ψ) := by
              rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        _ < ∑ k : ZMod N, dftPSD ψ k :=
            Finset.sum_lt_sum (fun k _ ↦ hall k) ⟨k₀, Finset.mem_univ k₀, hlt0⟩
    have hsum_eq : ∑ k : ZMod N, dftPSD ψ k =
        (N : ℝ) * ProbabilityTheory.sampleMean (dftPSD ψ) := by
      rw [ProbabilityTheory.sampleMean_apply, ZMod.card, mul_div_cancel₀ _ hNpos.ne']
    linarith
  obtain ⟨k, hk⟩ := hnot
  exact ⟨k, lt_of_lt_of_le hk hle⟩

/-- Frequency-domain hard-thresholded DFT retaining modes with `ζ < dftPSD ψ k`. -/
noncomputable def dftThresholded {N : ℕ} [NeZero N] (ζ : ℝ) (ψ : ZMod N → ℂ)
    (k : ZMod N) : ℂ :=
  if ζ < dftPSD ψ k then ZMod.dft ψ k else 0

lemma dftThresholded_def {N : ℕ} [NeZero N] (ζ : ℝ) (ψ : ZMod N → ℂ) :
    dftThresholded ζ ψ = fun k ↦ if ζ < dftPSD ψ k then ZMod.dft ψ k else 0 := by rfl

@[simp, grind =]
lemma dftThresholded_apply {N : ℕ} [NeZero N] (ζ : ℝ) (ψ : ZMod N → ℂ) (k : ZMod N) :
    dftThresholded ζ ψ k = if ζ < dftPSD ψ k then ZMod.dft ψ k else 0 := by rfl

/-- Conjugate symmetry of `dftThresholded` for real-valued signals. -/
theorem dftThresholded_neg_of_ofReal {N : ℕ} [NeZero N] (ζ : ℝ) (x : ZMod N → ℝ) (k : ZMod N) :
    dftThresholded ζ (fun n ↦ (x n : ℂ)) (-k) =
      star (dftThresholded ζ (fun n ↦ (x n : ℂ)) k) := by
  rw [dftThresholded_apply, dftThresholded_apply, dftPSD_neg_of_ofReal]
  split_ifs
  · exact ZMod.dft_real_isHermitianFreq (x := fun n ↦ (x n : ℂ)) (fun _ ↦ Complex.ofReal_im _) k
  · simp

/-- `dftThresholded ζ ψ = 0` when every PSD bin is at or below `ζ`. -/
theorem dftThresholded_eq_zero_of_forall_le {N : ℕ} [NeZero N] {ζ : ℝ} {ψ : ZMod N → ℂ}
    (hle : ∀ k : ZMod N, dftPSD ψ k ≤ ζ) : dftThresholded ζ ψ = 0 := by
  ext k; rw [dftThresholded_apply, Pi.zero_apply, ite_eq_right_iff]
  exact fun hlt ↦ absurd hlt (not_lt.mpr (hle k))

/-- High-PSD reconstructed signal `invDFT(DFT^ζ(ψ))`. -/
noncomputable def dftSignalRecon {N : ℕ} [NeZero N] (ζ : ℝ) (ψ : ZMod N → ℂ) : ZMod N → ℂ :=
  ZMod.dft.symm (dftThresholded ζ ψ)

lemma dftSignalRecon_def {N : ℕ} [NeZero N] (ζ : ℝ) (ψ : ZMod N → ℂ) :
    dftSignalRecon ζ ψ = ZMod.dft.symm (dftThresholded ζ ψ) := by rfl

@[simp, grind =]
lemma dftSignalRecon_apply {N : ℕ} [NeZero N] (ζ : ℝ) (ψ : ZMod N → ℂ) (j : ZMod N) :
    dftSignalRecon ζ ψ j = ZMod.dft.symm (dftThresholded ζ ψ) j := by rfl

/-- Low-PSD precomputed noise `S_ψ = ψ - invDFT(DFT^ζ(ψ))`. -/
noncomputable def dftLowPsdNoise {N : ℕ} [NeZero N] (ζ : ℝ) (ψ : ZMod N → ℂ) : ZMod N → ℂ :=
  ψ - dftSignalRecon ζ ψ

lemma dftLowPsdNoise_def {N : ℕ} [NeZero N] (ζ : ℝ) (ψ : ZMod N → ℂ) :
    dftLowPsdNoise ζ ψ = ψ - dftSignalRecon ζ ψ := by rfl

@[simp, grind =]
lemma dftLowPsdNoise_apply {N : ℕ} [NeZero N] (ζ : ℝ) (ψ : ZMod N → ℂ) (j : ZMod N) :
    dftLowPsdNoise ζ ψ j = ψ j - dftSignalRecon ζ ψ j := by rfl

/-- DFT of `dftSignalRecon ζ ψ` equals `dftThresholded ζ ψ`. -/
theorem dft_dftSignalRecon {N : ℕ} [NeZero N] (ζ : ℝ) (ψ : ZMod N → ℂ) :
    ZMod.dft (dftSignalRecon ζ ψ) = dftThresholded ζ ψ :=
  ZMod.dft.apply_symm_apply (dftThresholded ζ ψ)

/-- DFT of `dftLowPsdNoise ζ ψ` equals the complementary frequency projection. -/
theorem dft_dftLowPsdNoise {N : ℕ} [NeZero N] (ζ : ℝ) (ψ : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (dftLowPsdNoise ζ ψ) k = if ζ < dftPSD ψ k then 0 else ZMod.dft ψ k := by
  rw [dftLowPsdNoise_def, map_sub, Pi.sub_apply, dft_dftSignalRecon, dftThresholded_apply]
  split_ifs <;> simp

/-- Exact additive reconstruction `dftSignalRecon ζ ψ + dftLowPsdNoise ζ ψ = ψ`. -/
theorem dftSignalRecon_add_dftLowPsdNoise {N : ℕ} [NeZero N] (ζ : ℝ) (ψ : ZMod N → ℂ) :
    dftSignalRecon ζ ψ + dftLowPsdNoise ζ ψ = ψ := by
  rw [dftLowPsdNoise_def, add_sub_cancel]

/-- Orthogonal decomposition in `ℓ²(ZMod N)` between retained high-PSD signal and low-PSD noise. -/
theorem sum_inner_dftSignalRecon_dftLowPsdNoise {N : ℕ} [NeZero N] (ζ : ℝ) (ψ : ZMod N → ℂ) :
    ∑ j : ZMod N, ⟪dftSignalRecon ζ ψ j, dftLowPsdNoise ζ ψ j⟫_ℂ = 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hplanch := ZMod.sum_inner_dft_eq (dftSignalRecon ζ ψ) (dftLowPsdNoise ζ ψ)
  have hfreq : ∑ k : ZMod N,
      ⟪ZMod.dft (dftSignalRecon ζ ψ) k, ZMod.dft (dftLowPsdNoise ζ ψ) k⟫_ℂ = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [dft_dftSignalRecon, dftThresholded_apply, dft_dftLowPsdNoise]
    split_ifs <;> simp
  rw [hfreq] at hplanch
  exact (mul_eq_zero.mp hplanch.symm).resolve_left hN

/-- Exact Pythagorean energy decomposition:
`∑ j, ‖dftSignalRecon ζ ψ j‖^2 + ∑ j, ‖dftLowPsdNoise ζ ψ j‖^2 = ∑ j, ‖ψ j‖^2`. -/
theorem sum_norm_dftSignalRecon_sq_add_sum_norm_dftLowPsdNoise_sq {N : ℕ} [NeZero N]
    (ζ : ℝ) (ψ : ZMod N → ℂ) :
    ∑ j : ZMod N, ‖dftSignalRecon ζ ψ j‖ ^ 2 + ∑ j : ZMod N, ‖dftLowPsdNoise ζ ψ j‖ ^ 2 =
      ∑ j : ZMod N, ‖ψ j‖ ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hfreq : ∑ k : ZMod N, ‖ZMod.dft (dftSignalRecon ζ ψ) k‖ ^ 2 +
      ∑ k : ZMod N, ‖ZMod.dft (dftLowPsdNoise ζ ψ) k‖ ^ 2 =
      ∑ k : ZMod N, ‖ZMod.dft ψ k‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dft_dftSignalRecon, dftThresholded_apply, dft_dftLowPsdNoise]
    split_ifs <;> simp
  rw [ZMod.sum_norm_dft_sq_eq, ZMod.sum_norm_dft_sq_eq, ZMod.sum_norm_dft_sq_eq, ← mul_add]
    at hfreq
  exact mul_left_cancel₀ hN0 hfreq

/-- High-PSD reconstruction energy never exceeds total signal energy. -/
theorem sum_norm_dftSignalRecon_sq_le {N : ℕ} [NeZero N] (ζ : ℝ) (ψ : ZMod N → ℂ) :
    ∑ j : ZMod N, ‖dftSignalRecon ζ ψ j‖ ^ 2 ≤ ∑ j : ZMod N, ‖ψ j‖ ^ 2 := by
  linarith [sum_norm_dftSignalRecon_sq_add_sum_norm_dftLowPsdNoise_sq ζ ψ,
    Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖dftLowPsdNoise ζ ψ j‖)]

/-- Low-PSD noise energy never exceeds total signal energy. -/
theorem sum_norm_dftLowPsdNoise_sq_le {N : ℕ} [NeZero N] (ζ : ℝ) (ψ : ZMod N → ℂ) :
    ∑ j : ZMod N, ‖dftLowPsdNoise ζ ψ j‖ ^ 2 ≤ ∑ j : ZMod N, ‖ψ j‖ ^ 2 := by
  linarith [sum_norm_dftSignalRecon_sq_add_sum_norm_dftLowPsdNoise_sq ζ ψ,
    Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖dftSignalRecon ζ ψ j‖)]

/-- When every frequency lies at or below `ζ`, `dftSignalRecon ζ ψ = 0` and
`dftLowPsdNoise ζ ψ = ψ`. -/
theorem dftSignalRecon_eq_zero_of_forall_le {N : ℕ} [NeZero N] {ζ : ℝ} {ψ : ZMod N → ℂ}
    (hle : ∀ k : ZMod N, dftPSD ψ k ≤ ζ) :
    dftSignalRecon ζ ψ = 0 ∧ dftLowPsdNoise ζ ψ = ψ := by
  have hrec : dftSignalRecon ζ ψ = 0 := by
    rw [dftSignalRecon_def, dftThresholded_eq_zero_of_forall_le hle, map_zero]
  exact ⟨hrec, by rw [dftLowPsdNoise_def, hrec, sub_zero]⟩

/-- When `0 < V(PSD)` and `α < 1`, the highest-PSD frequency mode is strictly retained and
`dftSignalRecon (dftThreshold α ψ) ψ ≠ 0`. -/
theorem dftSignalRecon_dftThreshold_ne_zero_of_lt_one {N : ℕ} [NeZero N] {ψ : ZMod N → ℂ}
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance (dftPSD ψ)) {α : ℝ} (hα : α < 1) :
    dftSignalRecon (dftThreshold α ψ) ψ ≠ 0 := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ 0⟩ (dftPSD ψ)
  have hlt_sup : dftThreshold α ψ < dftPSD ψ k₀ := by
    rw [← hk₀]; exact (dftThreshold_lt_sup'_iff hV α).mpr hα
  have hmean_nn : 0 ≤ ProbabilityTheory.sampleMean (dftPSD ψ) := by
    rw [ProbabilityTheory.sampleMean_apply]
    exact div_nonneg (Finset.sum_nonneg fun k _ ↦ dftPSD_nonneg ψ k) (Nat.cast_nonneg _)
  have hpos_psd : 0 < dftPSD ψ k₀ :=
    lt_of_le_of_lt hmean_nn (hk₀ ▸ sampleMean_dftPSD_lt_sup'_of_pos hV)
  intro h0
  have hfdft : ZMod.dft (dftSignalRecon (dftThreshold α ψ) ψ) k₀ = 0 := by rw [h0, map_zero]; rfl
  rw [dft_dftSignalRecon, dftThresholded_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd hlt_sup h] at hfdft
  have hpsd_zero : dftPSD ψ k₀ = 0 := by
    rw [dftPSD_apply, hfdft, norm_zero, zero_pow two_ne_zero, zero_div]
  linarith

/-- When `0 < V(PSD)` and `1 ≤ α`, all modes are removed by `dftThreshold α ψ`. -/
theorem dftSignalRecon_dftThreshold_eq_zero_of_one_le {N : ℕ} [NeZero N] {ψ : ZMod N → ℂ}
    (hV : 0 < ProbabilityTheory.unbiasedSampleVariance (dftPSD ψ)) {α : ℝ} (hα : 1 ≤ α) :
    dftSignalRecon (dftThreshold α ψ) ψ = 0 ∧
      dftLowPsdNoise (dftThreshold α ψ) ψ = ψ :=
  dftSignalRecon_eq_zero_of_forall_le ((forall_dftPSD_le_dftThreshold_iff hV α).mpr hα)

/-- Constant-PSD boundary behavior: when `V(PSD) = 0`, every frequency equals `dftThreshold α ψ`
and all modes are removed for any `α : ℝ`. -/
theorem dftSignalRecon_dftThreshold_eq_zero_of_unbiasedVariance_eq_zero {N : ℕ} [NeZero N]
    {ψ : ZMod N → ℂ} (hV : ProbabilityTheory.unbiasedSampleVariance (dftPSD ψ) = 0) (α : ℝ) :
    dftSignalRecon (dftThreshold α ψ) ψ = 0 ∧
      dftLowPsdNoise (dftThreshold α ψ) ψ = ψ :=
  dftSignalRecon_eq_zero_of_forall_le fun k ↦
    (dftThreshold_eq_of_unbiasedVariance_eq_zero hV α k).2.symm.le

/-- Real-signal preservation: `dftSignalRecon ζ (fun n ↦ (x n : ℂ))` has identically zero
imaginary part. -/
theorem dftSignalRecon_ofReal_im {N : ℕ} [NeZero N] (ζ : ℝ) (x : ZMod N → ℝ) (j : ZMod N) :
    (dftSignalRecon ζ (fun n ↦ (x n : ℂ)) j).im = 0 :=
  ZMod.invDFT_im_eq_zero_of_isHermitianFreq
    ((ZMod.isHermitianFreq_iff _).mpr (dftThresholded_neg_of_ofReal ζ x)) j

/-- Real-signal preservation: `dftLowPsdNoise ζ (fun n ↦ (x n : ℂ))` has identically zero
imaginary part. -/
theorem dftLowPsdNoise_ofReal_im {N : ℕ} [NeZero N] (ζ : ℝ) (x : ZMod N → ℝ) (j : ZMod N) :
    (dftLowPsdNoise ζ (fun n ↦ (x n : ℂ)) j).im = 0 := by
  rw [dftLowPsdNoise_apply, Complex.sub_im, Complex.ofReal_im, dftSignalRecon_ofReal_im, sub_zero]

/-- Real-valued wrapper for the low-PSD noise component `S_x = (x - invDFT(DFT^ζ(x))).re`. -/
noncomputable def realDftNoise {N : ℕ} [NeZero N] (ζ : ℝ) (x : ZMod N → ℝ) (j : ZMod N) : ℝ :=
  (dftLowPsdNoise ζ (fun n ↦ (x n : ℂ)) j).re

lemma realDftNoise_def {N : ℕ} [NeZero N] (ζ : ℝ) (x : ZMod N → ℝ) :
    realDftNoise ζ x = fun j ↦ (dftLowPsdNoise ζ (fun n ↦ (x n : ℂ)) j).re := by rfl

@[simp, grind =]
lemma realDftNoise_apply {N : ℕ} [NeZero N] (ζ : ℝ) (x : ZMod N → ℝ) (j : ZMod N) :
    realDftNoise ζ x j = (dftLowPsdNoise ζ (fun n ↦ (x n : ℂ)) j).re := by rfl

/-- Complex embedding of `realDftNoise` equals `dftLowPsdNoise` on real signals. -/
theorem ofReal_realDftNoise {N : ℕ} [NeZero N] (ζ : ℝ) (x : ZMod N → ℝ) (j : ZMod N) :
    (realDftNoise ζ x j : ℂ) = dftLowPsdNoise ζ (fun n ↦ (x n : ℂ)) j :=
  Complex.ext (by simp [realDftNoise_apply]) (dftLowPsdNoise_ofReal_im ζ x j).symm

/-- Real-valued energy bound: `∑ j, (realDftNoise ζ x j)^2 ≤ ∑ j, (x j)^2`. -/
theorem sum_sq_realDftNoise_le {N : ℕ} [NeZero N] (ζ : ℝ) (x : ZMod N → ℝ) :
    ∑ j : ZMod N, realDftNoise ζ x j ^ 2 ≤ ∑ j : ZMod N, x j ^ 2 := by
  have hle := sum_norm_dftLowPsdNoise_sq_le ζ (fun n ↦ (x n : ℂ))
  have hlhs : ∑ j : ZMod N, ‖dftLowPsdNoise ζ (fun n ↦ (x n : ℂ)) j‖ ^ 2 =
      ∑ j : ZMod N, realDftNoise ζ x j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← ofReal_realDftNoise, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrhs : ∑ j : ZMod N, ‖(x j : ℂ)‖ ^ 2 = ∑ j : ZMod N, x j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith

/-- Zero real signal unconditionally has zero `realDftNoise` for every threshold `ζ`. -/
theorem realDftNoise_zero {N : ℕ} [NeZero N] (ζ : ℝ) : realDftNoise ζ (0 : ZMod N → ℝ) = 0 := by
  have hth : dftThresholded ζ (0 : ZMod N → ℂ) = 0 := by
    ext k
    rw [dftThresholded_apply, map_zero, Pi.zero_apply]
    split_ifs <;> rfl
  ext j
  change ((dftLowPsdNoise ζ (0 : ZMod N → ℂ)) j).re = 0
  rw [dftLowPsdNoise_apply, dftSignalRecon_apply, hth, map_zero]
  simp

/-- When all frequencies lie at or below `ζ`, `realDftNoise ζ x = x`. -/
theorem realDftNoise_eq_self_of_forall_le {N : ℕ} [NeZero N] {ζ : ℝ} {x : ZMod N → ℝ}
    (hle : ∀ k : ZMod N, dftPSD (fun n ↦ (x n : ℂ)) k ≤ ζ) : realDftNoise ζ x = x := by
  ext j; rw [realDftNoise_apply, (dftSignalRecon_eq_zero_of_forall_le hle).2, Complex.ofReal_re]

end DenoisingDFT

/-! ### 2. Non-Vacuity Witness -/

section Witness

private lemma stdAddChar_zmodFour_one : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
  have h1 : (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) := by rfl
  rw [h1, ZMod.stdAddChar_coe,
    show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
    zero_add, one_mul]

private lemma stdAddChar_zmodFour_two : ZMod.stdAddChar (2 : ZMod 4) = -1 := by
  rw [show (2 : ZMod 4) = (1 : ZMod 4) + (1 : ZMod 4) by decide, AddChar.map_add_eq_mul,
    stdAddChar_zmodFour_one, Complex.I_mul_I]

private lemma stdAddChar_zmodFour_three : ZMod.stdAddChar (3 : ZMod 4) = -Complex.I := by
  rw [show (3 : ZMod 4) = (2 : ZMod 4) + (1 : ZMod 4) by decide, AddChar.map_add_eq_mul,
    stdAddChar_zmodFour_two, stdAddChar_zmodFour_one, neg_one_mul]

private lemma sum_zmodFour {M : Type*} [AddCommMonoid M] (f : ZMod 4 → M) :
    ∑ k : ZMod 4, f k = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have h01 : (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4)) := by decide
  have h12 : (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4)) := by decide
  have h23 : (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4)) := by decide
  rw [huniv, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23,
    Finset.sum_singleton]
  ac_rfl

private lemma dft_zmodFour_witness_values :
    let x : ZMod 4 → ℝ := ![1, 2, 1, 0]
    let ψ : ZMod 4 → ℂ := fun n ↦ (x n : ℂ)
    ZMod.dft ψ 0 = 4 ∧ ZMod.dft ψ 1 = -2 * Complex.I ∧
      ZMod.dft ψ 2 = 0 ∧ ZMod.dft ψ 3 = 2 * Complex.I := by
  intro x ψ
  have hx0 : ψ 0 = 1 := by dsimp [ψ, x]
  have hx1 : ψ 1 = 2 := by dsimp [ψ, x]
  have hx2 : ψ 2 = 1 := by dsimp [ψ, x]
  have hx3 : ψ 3 = 0 := by dsimp [ψ, x]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ZMod.dft_apply_zero, sum_zmodFour, hx0, hx1, hx2, hx3]; norm_num
  · rw [ZMod.dft_apply, sum_zmodFour, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hx0, hx1, hx2, hx3, show -(0 * (1 : ZMod 4)) = 0 by decide,
      show -(1 * (1 : ZMod 4)) = 3 by decide, show -(2 * (1 : ZMod 4)) = 2 by decide,
      AddChar.map_zero_eq_one, stdAddChar_zmodFour_three, stdAddChar_zmodFour_two]
    ring
  · rw [ZMod.dft_apply, sum_zmodFour, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hx0, hx1, hx2, hx3, show -(0 * (2 : ZMod 4)) = 0 by decide,
      show -(1 * (2 : ZMod 4)) = 2 by decide, show -(2 * (2 : ZMod 4)) = 0 by decide,
      AddChar.map_zero_eq_one, stdAddChar_zmodFour_two]
    ring
  · rw [ZMod.dft_apply, sum_zmodFour, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hx0, hx1, hx2, hx3, show -(0 * (3 : ZMod 4)) = 0 by decide,
      show -(1 * (3 : ZMod 4)) = 1 by decide, show -(2 * (3 : ZMod 4)) = 2 by decide,
      AddChar.map_zero_eq_one, stdAddChar_zmodFour_one, stdAddChar_zmodFour_two]
    ring

/-- Concrete real `ZMod 4` signal witness (`x = [1, 2, 1, 0]`) with `defaultDftAlpha = 0.1`:
the PSD has strictly positive unbiased variance (`3`), `dftThreshold = 7 / 4`, both the retained
`dftSignalRecon` (`≡ 1`) and removed `dftLowPsdNoise` (`[0, 1, 0, -1]`) are nontrivial with
identically zero imaginary parts, and the Pythagorean energy identity `4 + 2 = 6` holds. -/
theorem exists_nontrivial_zmodFour_denoisingDFT_witness :
    ∃ x : ZMod 4 → ℝ,
      let ψ : ZMod 4 → ℂ := fun n ↦ (x n : ℂ)
      let ζ := dftThreshold defaultDftAlpha ψ
      0 < ProbabilityTheory.unbiasedSampleVariance (dftPSD ψ) ∧
      ζ = 7 / 4 ∧
      dftSignalRecon ζ ψ ≠ 0 ∧
      dftLowPsdNoise ζ ψ ≠ 0 ∧
      (∀ j : ZMod 4, (dftSignalRecon ζ ψ j).im = 0 ∧ (dftLowPsdNoise ζ ψ j).im = 0) ∧
      ∑ j : ZMod 4, ‖dftSignalRecon ζ ψ j‖ ^ 2 + ∑ j : ZMod 4, ‖dftLowPsdNoise ζ ψ j‖ ^ 2 =
        ∑ j : ZMod 4, ‖ψ j‖ ^ 2 ∧
      0 < ∑ j : ZMod 4, ‖dftSignalRecon ζ ψ j‖ ^ 2 ∧
      0 < ∑ j : ZMod 4, ‖dftLowPsdNoise ζ ψ j‖ ^ 2 := by
  let x : ZMod 4 → ℝ := ![1, 2, 1, 0]
  let ψ : ZMod 4 → ℂ := fun n ↦ (x n : ℂ)
  obtain ⟨hd0, hd1, hd2, hd3⟩ := dft_zmodFour_witness_values
  have hp0 : dftPSD ψ 0 = 4 := by
    rw [dftPSD_apply, hd0, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.norm_natCast]
    norm_num
  have hp1 : dftPSD ψ 1 = 1 := by
    rw [dftPSD_apply, hd1, show (-2 : ℂ) * Complex.I = (-2 : ℝ) * Complex.I by norm_num,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hp2 : dftPSD ψ 2 = 0 := by
    rw [dftPSD_apply, hd2, norm_zero, zero_pow two_ne_zero, zero_div]
  have hp3 : dftPSD ψ 3 = 1 := by
    rw [dftPSD_apply, hd3, show (2 : ℂ) * Complex.I = (2 : ℝ) * Complex.I by norm_num,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hmean : ProbabilityTheory.sampleMean (dftPSD ψ) = 3 / 2 := by
    rw [ProbabilityTheory.sampleMean_apply, sum_zmodFour, hp0, hp1, hp2, hp3, ZMod.card]; norm_num
  have hvar : ProbabilityTheory.unbiasedSampleVariance (dftPSD ψ) = 3 := by
    rw [ProbabilityTheory.unbiasedSampleVariance_def, sum_zmodFour, hmean, hp0, hp1, hp2, hp3,
      ZMod.card]
    norm_num
  have hVpos : 0 < ProbabilityTheory.unbiasedSampleVariance (dftPSD ψ) := by linarith
  have hk4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have hsup : (Finset.univ : Finset (ZMod 4)).sup' ⟨0, Finset.mem_univ 0⟩ (dftPSD ψ) = 4 := by
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_)
      (hp0 ▸ Finset.le_sup' _ (Finset.mem_univ 0))
    rcases hk4 k with rfl | rfl | rfl | rfl
    · rw [hp0]
    · rw [hp1]; norm_num
    · rw [hp2]; norm_num
    · rw [hp3]; norm_num
  have hzeta : dftThreshold defaultDftAlpha ψ = 7 / 4 := by
    rw [dftThreshold_eq_linear_comb_of_pos hVpos, defaultDftAlpha_def, hmean, hsup]; norm_num
  have hthresh_val : dftThresholded (dftThreshold defaultDftAlpha ψ) ψ =
      fun k ↦ if k = 0 then (4 : ℂ) else 0 := by
    ext k; rw [dftThresholded_apply, hzeta]
    rcases hk4 k with rfl | rfl | rfl | rfl
    · rw [hp0, hd0, ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (7 / 4 : ℝ) < 4) h,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [hp1, ite_eq_right_iff.mpr (by norm_num),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    · rw [hp2, ite_eq_right_iff.mpr (by norm_num),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    · rw [hp3, ite_eq_right_iff.mpr (by norm_num),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  have hrecon_val : ∀ j : ZMod 4, dftSignalRecon (dftThreshold defaultDftAlpha ψ) ψ j = 1 := by
    intro j
    rw [dftSignalRecon_apply, hthresh_val, ZMod.invDFT_apply,
      Finset.sum_eq_single (0 : ZMod 4)]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_eq_mul, smul_eq_mul, zero_mul,
        AddChar.map_zero_eq_one, one_mul]
      norm_num
    · intro k _ hk0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), smul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hrecon_ne : dftSignalRecon (dftThreshold defaultDftAlpha ψ) ψ ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 0; rw [hrecon_val 0, Pi.zero_apply] at h1; exact one_ne_zero h1
  have hnoise1 : dftLowPsdNoise (dftThreshold defaultDftAlpha ψ) ψ 1 = 1 := by
    rw [dftLowPsdNoise_apply, hrecon_val 1, show ψ 1 = 2 by dsimp [ψ, x]]; norm_num
  have hnoise_ne : dftLowPsdNoise (dftThreshold defaultDftAlpha ψ) ψ ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 1; rw [hnoise1, Pi.zero_apply] at h1; exact one_ne_zero h1
  have hE_rec : 0 < ∑ j : ZMod 4, ‖dftSignalRecon (dftThreshold defaultDftAlpha ψ) ψ j‖ ^ 2 := by
    have hfun : (fun j : ZMod 4 ↦ ‖dftSignalRecon (dftThreshold defaultDftAlpha ψ) ψ j‖ ^ 2) =
        fun _ ↦ 1 := funext fun j ↦ by rw [hrecon_val j]; norm_num
    rw [hfun, sum_zmodFour]; norm_num
  have hE_noise :
      0 < ∑ j : ZMod 4, ‖dftLowPsdNoise (dftThreshold defaultDftAlpha ψ) ψ j‖ ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨1, Finset.mem_univ 1, by rw [hnoise1]; norm_num⟩
  exact ⟨x, hVpos, hzeta, hrecon_ne, hnoise_ne,
    fun j ↦ ⟨dftSignalRecon_ofReal_im _ x j, dftLowPsdNoise_ofReal_im _ x j⟩,
    sum_norm_dftSignalRecon_sq_add_sum_norm_dftLowPsdNoise_sq _ ψ, hE_rec, hE_noise⟩

end Witness

end Papers.arxiv_2206_12901
