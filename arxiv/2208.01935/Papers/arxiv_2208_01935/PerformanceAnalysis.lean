module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weidong Li, Haifan Yin, Ziao Qin, Yandi
   Cao, Merouane Debbah, "A Multi-Dimensional Matrix Pencil-Based Channel Prediction Method for
   Massive MIMO with Mobility", arXiv:2208.01935 (v1), https://arxiv.org/abs/2208.01935.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01935.UnitaryMatrixPencil
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Filter.Prod
public import Mathlib.Topology.Defs.Filter

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Performance Analysis, Assumption 1, Definition 2, and Proposition 1 Refutation

This module formalizes Section IV (`sec:performance analysis`) of `arXiv:2208.01935v1`:
vectorized channels, normalized squared prediction error, Assumption 1 (`assumption1`, with both
strictly positive noise variance `σ² > 0` and noiseless witnesses), Definitions 1–2, Proposition 1
(`proposition1`), the Case-2 disproof `disproof_proposition1` (verified with both complex 3-D MP
and real UMP transformed rank `= 2`), and the joint `standing_hypotheses_nonvacuity` theorem.
-/

public section

open Matrix Filter
open scoped Kronecker Matrix Topology

namespace Papers.arxiv_2208_01935

/-! ### Section 1: Vectorization, Squared `ℓ²` Norm, and Normalized Squared Error -/

/-- Vectorized wideband MIMO channel `h_u(t) = vec(H_u(t))` (Section IV). -/
@[expose] noncomputable def vecChannel {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) :
    (Fin arr.numHoriz × Fin arr.numVert) × Fin arr.numSubcarriers → ℂ :=
  fun idx ↦ channelMat arr paths t idx.1 idx.2

/-- Entrywise evaluation of `vecChannel`. -/
@[simp, grind =]
theorem vecChannel_apply {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ)
    (s : Fin arr.numHoriz × Fin arr.numVert) (n_f : Fin arr.numSubcarriers) :
    vecChannel arr paths t (s, n_f) = channelMat arr paths t s n_f :=
  rfl

/-- Squared Euclidean (`ℓ²`) norm `‖v‖₂² = ∑ i, ‖v i‖ ^ 2` of a finite complex vector. -/
@[expose] noncomputable def sqL2Norm {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

/-- Definitional expansion of `sqL2Norm`. -/
theorem sqL2Norm_def {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    sqL2Norm v = ∑ i, ‖v i‖ ^ 2 :=
  rfl

/-- Normalized squared channel error `‖hHat - hTrue‖₂² / ‖hTrue‖₂²` (Section IV). -/
@[expose] noncomputable def normalizedSqError {ι : Type*} [Fintype ι] (hHat hTrue : ι → ℂ) : ℝ :=
  sqL2Norm (fun i ↦ hHat i - hTrue i) / sqL2Norm hTrue

/-- Definitional expansion of `normalizedSqError`. -/
theorem normalizedSqError_def {ι : Type*} [Fintype ι] (hHat hTrue : ι → ℂ) :
    normalizedSqError hHat hTrue = sqL2Norm (fun i ↦ hHat i - hTrue i) / sqL2Norm hTrue :=
  rfl

/-- Squared `ℓ²` norm is always nonnegative. -/
theorem sqL2Norm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ sqL2Norm v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared `ℓ²` norm is strictly positive whenever some entry is nonzero. -/
theorem sqL2Norm_pos_of_exists_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℂ}
    (h : ∃ i, v i ≠ 0) : 0 < sqL2Norm v := by
  obtain ⟨i₀, hi₀⟩ := h
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩

/-- Normalized squared error is always nonnegative. -/
theorem normalizedSqError_nonneg {ι : Type*} [Fintype ι] (hHat hTrue : ι → ℂ) :
    0 ≤ normalizedSqError hHat hTrue :=
  div_nonneg (sqL2Norm_nonneg _) (sqL2Norm_nonneg _)

/-- Normalized squared error of a vector against itself is zero. -/
theorem normalizedSqError_self {ι : Type*} [Fintype ι] (h : ι → ℂ) :
    normalizedSqError h h = 0 := by
  rw [normalizedSqError_def, sqL2Norm_def]; simp

/-- Parallelogram / squared triangle inequality `‖a - b‖₂² ≤ 2 * (‖a - c‖₂² + ‖c - b‖₂²)`. -/
theorem sqL2Norm_sub_le {ι : Type*} [Fintype ι] (a b c : ι → ℂ) :
    sqL2Norm (fun i ↦ a i - b i) ≤
      2 * (sqL2Norm (fun i ↦ a i - c i) + sqL2Norm (fun i ↦ c i - b i)) := by
  simp only [sqL2Norm_def, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htri : ‖a i - b i‖ ≤ ‖a i - c i‖ + ‖c i - b i‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (a i - c i) (c i - b i)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a i - c i‖ - ‖c i - b i‖)]

/-! ### Section 2: Assumption 1 (`assumption1`) and Multipath Parameter Vector (`definition1`) -/

/-- Copy of `arr` with array dimensions `(N_h, N_v, N_f)` replaced while preserving all physical
constants, subcarrier frequencies, sample period, and UE kinematics. -/
abbrev withDims (arr : WidebandMimoArray) (N_h N_v N_f : ℕ) : WidebandMimoArray :=
  { arr with numHoriz := N_h, numVert := N_v, numSubcarriers := N_f }

/-- Horizontal antenna count of `withDims arr N_h N_v N_f`. -/
@[simp]
theorem withDims_numHoriz (arr : WidebandMimoArray) (N_h N_v N_f : ℕ) :
    (withDims arr N_h N_v N_f).numHoriz = N_h :=
  rfl

/-- Vertical antenna count of `withDims arr N_h N_v N_f`. -/
@[simp]
theorem withDims_numVert (arr : WidebandMimoArray) (N_h N_v N_f : ℕ) :
    (withDims arr N_h N_v N_f).numVert = N_v :=
  rfl

/-- Subcarrier count of `withDims arr N_h N_v N_f`. -/
@[simp]
theorem withDims_numSubcarriers (arr : WidebandMimoArray) (N_h N_v N_f : ℕ) :
    (withDims arr N_h N_v N_f).numSubcarriers = N_f :=
  rfl

/-- Assumption 1 (`assumption1`, Eqs. `NoiseGaussian`–`Samples_accurate`): additive observation
noise `h̃_u(t) = h_u(t) + n` whose element-wise variance `σ²` and normalized squared channel error
both converge to `0` as `N_h^{BS}, N_v^{BS}, N_f → ∞`. -/
@[expose] def SatisfiesAssumption1 (arr0 : WidebandMimoArray) {P : ℕ}
    (paths : Fin P → PropagationPath) (t : ℝ)
    (noise : (N_h N_v N_f : ℕ) → (Fin N_h × Fin N_v) × Fin N_f → ℂ)
    (sigmaSq : ℕ → ℕ → ℕ → ℝ) : Prop :=
  (∀ N_h N_v N_f, 0 ≤ sigmaSq N_h N_v N_f) ∧
    Filter.Tendsto (fun d : ℕ × ℕ × ℕ ↦ sigmaSq d.1 d.2.1 d.2.2)
      (Filter.atTop ×ˢ (Filter.atTop ×ˢ Filter.atTop)) (𝓝 0) ∧
    Filter.Tendsto (fun d : ℕ × ℕ × ℕ ↦ normalizedSqError
      (fun idx ↦ vecChannel (withDims arr0 d.1 d.2.1 d.2.2) paths t idx + noise d.1 d.2.1 d.2.2 idx)
      (vecChannel (withDims arr0 d.1 d.2.1 d.2.2) paths t))
      (Filter.atTop ×ˢ (Filter.atTop ×ˢ Filter.atTop)) (𝓝 0)

/-- Definitional expansion of `SatisfiesAssumption1`. -/
theorem satisfiesAssumption1_def (arr0 : WidebandMimoArray) {P : ℕ}
    (paths : Fin P → PropagationPath) (t : ℝ)
    (noise : (N_h N_v N_f : ℕ) → (Fin N_h × Fin N_v) × Fin N_f → ℂ)
    (sigmaSq : ℕ → ℕ → ℕ → ℝ) :
    SatisfiesAssumption1 arr0 paths t noise sigmaSq ↔
      (∀ N_h N_v N_f, 0 ≤ sigmaSq N_h N_v N_f) ∧
        Filter.Tendsto (fun d : ℕ × ℕ × ℕ ↦ sigmaSq d.1 d.2.1 d.2.2)
          (Filter.atTop ×ˢ (Filter.atTop ×ˢ Filter.atTop)) (𝓝 0) ∧
        Filter.Tendsto (fun d : ℕ × ℕ × ℕ ↦ normalizedSqError
          (fun idx ↦ vecChannel (withDims arr0 d.1 d.2.1 d.2.2) paths t idx +
            noise d.1 d.2.1 d.2.2 idx)
          (vecChannel (withDims arr0 d.1 d.2.1 d.2.2) paths t))
          (Filter.atTop ×ˢ (Filter.atTop ×ˢ Filter.atTop)) (𝓝 0) :=
  Iff.rfl

/-- Assumption 1 specialized to fixed subcarrier count `N_f` as `N_h^{BS}, N_v^{BS} → ∞`
(used in Theorem 2). -/
@[expose] def SatisfiesAssumption1FixedNf (arr0 : WidebandMimoArray) {P : ℕ}
    (paths : Fin P → PropagationPath) (t : ℝ) (N_f : ℕ)
    (noise : (N_h N_v : ℕ) → (Fin N_h × Fin N_v) × Fin N_f → ℂ)
    (sigmaSq : ℕ → ℕ → ℝ) : Prop :=
  (∀ N_h N_v, 0 ≤ sigmaSq N_h N_v) ∧
    Filter.Tendsto (fun d : ℕ × ℕ ↦ sigmaSq d.1 d.2) (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) ∧
    Filter.Tendsto (fun d : ℕ × ℕ ↦ normalizedSqError
      (fun idx ↦ vecChannel (withDims arr0 d.1 d.2 N_f) paths t idx + noise d.1 d.2 idx)
      (vecChannel (withDims arr0 d.1 d.2 N_f) paths t))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0)

/-- Definitional expansion of `SatisfiesAssumption1FixedNf`. -/
theorem satisfiesAssumption1FixedNf_def (arr0 : WidebandMimoArray) {P : ℕ}
    (paths : Fin P → PropagationPath) (t : ℝ) (N_f : ℕ)
    (noise : (N_h N_v : ℕ) → (Fin N_h × Fin N_v) × Fin N_f → ℂ)
    (sigmaSq : ℕ → ℕ → ℝ) :
    SatisfiesAssumption1FixedNf arr0 paths t N_f noise sigmaSq ↔
      (∀ N_h N_v, 0 ≤ sigmaSq N_h N_v) ∧
        Filter.Tendsto (fun d : ℕ × ℕ ↦ sigmaSq d.1 d.2) (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) ∧
        Filter.Tendsto (fun d : ℕ × ℕ ↦ normalizedSqError
          (fun idx ↦ vecChannel (withDims arr0 d.1 d.2 N_f) paths t idx + noise d.1 d.2 idx)
          (vecChannel (withDims arr0 d.1 d.2 N_f) paths t))
          (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) :=
  Iff.rfl

/-- Noiseless observations (`noise = 0`, `sigmaSq = 0`) satisfy both `SatisfiesAssumption1` and
`SatisfiesAssumption1FixedNf`. -/
theorem satisfiesAssumption1_zero_noise (arr0 : WidebandMimoArray) {P : ℕ}
    (paths : Fin P → PropagationPath) (t : ℝ) (N_f : ℕ) :
    SatisfiesAssumption1 arr0 paths t (fun _ _ _ _ ↦ 0) (fun _ _ _ ↦ 0) ∧
      SatisfiesAssumption1FixedNf arr0 paths t N_f (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) := by
  refine ⟨⟨fun _ _ _ ↦ le_rfl, tendsto_const_nhds, ?_⟩,
    ⟨fun _ _ ↦ le_rfl, tendsto_const_nhds, ?_⟩⟩ <;>
  · simp only [add_zero, normalizedSqError_self]; exact tendsto_const_nhds

private lemma sampleTwoPaths_sqL2Norm_ge {N_h N_v N_f : ℕ}
    (hh : 1 ≤ N_h) (hv : 1 ≤ N_v) (hf : 1 ≤ N_f) :
    (1 / 4 : ℝ) ≤ sqL2Norm (vecChannel (withDims sample5gArray N_h N_v N_f) sampleTwoPaths 0) := by
  let idx₀ : (Fin N_h × Fin N_v) × Fin N_f := ((⟨0, hh⟩, ⟨0, hv⟩), ⟨0, hf⟩)
  have hentry :
      (1 / 2 : ℝ) ≤ ‖vecChannel (withDims sample5gArray N_h N_v N_f) sampleTwoPaths 0 idx₀‖ := by
    rw [vecChannel_apply, channelMat_apply, channelResponse_def, Fin.sum_univ_two]
    set z₀ : ℂ :=
      (sampleTwoPaths 0).amplitude *
        Complex.exp (Complex.I * (2 * Real.pi * ((sampleTwoPaths 0).rxUnitVec ⬝ᵥ
          (withDims sample5gArray N_h N_v N_f).uePos) /
            (withDims sample5gArray N_h N_v N_f).wavelength : ℝ)) *
        Complex.exp (Complex.I * (2 * Real.pi * ((sampleTwoPaths 0).txUnitVec ⬝ᵥ
          (withDims sample5gArray N_h N_v N_f).bsAntennaPos ⟨0, hh⟩ ⟨0, hv⟩) /
            (withDims sample5gArray N_h N_v N_f).wavelength : ℝ)) *
        Complex.exp (Complex.I * (2 * Real.pi *
          dopplerFreq (withDims sample5gArray N_h N_v N_f) (sampleTwoPaths 0) * 0 : ℝ)) *
        Complex.exp (-Complex.I * (2 * Real.pi *
          (withDims sample5gArray N_h N_v N_f).subcarrierFreq ⟨0, hf⟩ *
          pathDelay (withDims sample5gArray N_h N_v N_f) (sampleTwoPaths 0) 0 : ℝ))
    set z₁ : ℂ :=
      (sampleTwoPaths 1).amplitude *
        Complex.exp (Complex.I * (2 * Real.pi * ((sampleTwoPaths 1).rxUnitVec ⬝ᵥ
          (withDims sample5gArray N_h N_v N_f).uePos) /
            (withDims sample5gArray N_h N_v N_f).wavelength : ℝ)) *
        Complex.exp (Complex.I * (2 * Real.pi * ((sampleTwoPaths 1).txUnitVec ⬝ᵥ
          (withDims sample5gArray N_h N_v N_f).bsAntennaPos ⟨0, hh⟩ ⟨0, hv⟩) /
            (withDims sample5gArray N_h N_v N_f).wavelength : ℝ)) *
        Complex.exp (Complex.I * (2 * Real.pi *
          dopplerFreq (withDims sample5gArray N_h N_v N_f) (sampleTwoPaths 1) * 0 : ℝ)) *
        Complex.exp (-Complex.I * (2 * Real.pi *
          (withDims sample5gArray N_h N_v N_f).subcarrierFreq ⟨0, hf⟩ *
          pathDelay (withDims sample5gArray N_h N_v N_f) (sampleTwoPaths 1) 0 : ℝ))
    have hz₀ : ‖z₀‖ = 1 := by
      simp only [z₀, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      rw [show (-Complex.I * (2 * Real.pi *
        (withDims sample5gArray N_h N_v N_f).subcarrierFreq ⟨0, hf⟩ *
        pathDelay (withDims sample5gArray N_h N_v N_f) (sampleTwoPaths 0) 0 : ℝ)) =
        Complex.I * (-(2 * Real.pi *
          (withDims sample5gArray N_h N_v N_f).subcarrierFreq ⟨0, hf⟩ *
          pathDelay (withDims sample5gArray N_h N_v N_f) (sampleTwoPaths 0) 0) : ℝ)
        by push_cast; ring, Complex.norm_exp_I_mul_ofReal, mul_one]
      rw [sampleTwoPaths_zero]; norm_num
    have hz₁ : ‖z₁‖ = 1 / 2 := by
      simp only [z₁, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      rw [show (-Complex.I * (2 * Real.pi *
        (withDims sample5gArray N_h N_v N_f).subcarrierFreq ⟨0, hf⟩ *
        pathDelay (withDims sample5gArray N_h N_v N_f) (sampleTwoPaths 1) 0 : ℝ)) =
        Complex.I * (-(2 * Real.pi *
          (withDims sample5gArray N_h N_v N_f).subcarrierFreq ⟨0, hf⟩ *
          pathDelay (withDims sample5gArray N_h N_v N_f) (sampleTwoPaths 1) 0) : ℝ)
        by push_cast; ring, Complex.norm_exp_I_mul_ofReal, mul_one]
      rw [sampleTwoPaths_one]; norm_num
    have hrev := norm_sub_norm_le z₀ (-z₁)
    rw [sub_neg_eq_add, norm_neg, hz₀, hz₁] at hrev
    linarith
  have hsingle :
      ‖vecChannel (withDims sample5gArray N_h N_v N_f) sampleTwoPaths 0 idx₀‖ ^ 2 ≤
        sqL2Norm (vecChannel (withDims sample5gArray N_h N_v N_f) sampleTwoPaths 0) := by
    rw [sqL2Norm_def]
    exact Finset.single_le_sum
      (f := fun idx ↦ ‖vecChannel (withDims sample5gArray N_h N_v N_f) sampleTwoPaths 0 idx‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx₀)
  nlinarith [sq_nonneg (‖vecChannel (withDims sample5gArray N_h N_v N_f) sampleTwoPaths 0 idx₀‖ -
    1 / 2)]

/-- Non-degenerate strictly positive noise-variance witness (`0 < σ²`) for both
`SatisfiesAssumption1` and `SatisfiesAssumption1FixedNf` (`N_f ≥ 1`). -/
theorem satisfiesAssumption1_pos_variance (N_f : ℕ) (hNf : 1 ≤ N_f) :
    ∃ (noise : (N_h N_v N_f : ℕ) → (Fin N_h × Fin N_v) × Fin N_f → ℂ)
      (sigmaSq : ℕ → ℕ → ℕ → ℝ)
      (noise2 : (N_h N_v : ℕ) → (Fin N_h × Fin N_v) × Fin N_f → ℂ)
      (sigmaSq2 : ℕ → ℕ → ℝ),
      (∀ N_h N_v N_f, 0 < sigmaSq N_h N_v N_f) ∧
      SatisfiesAssumption1 sample5gArray sampleTwoPaths 0 noise sigmaSq ∧
      (∀ N_h N_v, 0 < sigmaSq2 N_h N_v) ∧
      SatisfiesAssumption1FixedNf sample5gArray sampleTwoPaths 0 N_f noise2 sigmaSq2 := by
  let amp : ℕ → ℕ → ℕ → ℝ :=
    fun a b c ↦ 1 / (((a : ℝ) * (b : ℝ) * (c : ℝ) + 1) * ((a : ℝ) + (b : ℝ) + (c : ℝ) + 1))
  let sigmaSq : ℕ → ℕ → ℕ → ℝ := fun a b c ↦ 1 / ((a : ℝ) + (b : ℝ) + (c : ℝ) + 1)
  let noise : (a b c : ℕ) → (Fin a × Fin b) × Fin c → ℂ := fun a b c _ ↦ ((amp a b c : ℝ) : ℂ)
  let sigmaSq2 : ℕ → ℕ → ℝ := fun a b ↦ 1 / ((a : ℝ) + (b : ℝ) + 1)
  let noise2 : (a b : ℕ) → (Fin a × Fin b) × Fin N_f → ℂ := fun a b _ ↦ ((amp a b N_f : ℝ) : ℂ)
  have hamp_nonneg : ∀ a b c, 0 ≤ amp a b c := fun a b c ↦ by dsimp [amp]; positivity
  have hsq_norm : ∀ a b c,
      sqL2Norm (noise a b c) ≤ 1 / ((a : ℝ) + (b : ℝ) + (c : ℝ) + 1) := by
    intro a b c
    rw [sqL2Norm_def]
    have hterm : ∀ idx : (Fin a × Fin b) × Fin c, ‖noise a b c idx‖ ^ 2 = amp a b c ^ 2 := by
      intro idx
      rw [Complex.norm_real, Real.norm_of_nonneg (hamp_nonneg a b c)]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    set P : ℝ := (a : ℝ) * (b : ℝ) * (c : ℝ)
    set S : ℝ := (a : ℝ) + (b : ℝ) + (c : ℝ) + 1
    have hP : 0 ≤ P := by positivity
    have hS : 1 ≤ S := by simp [S]; linarith
    have hcalc : P * (1 / ((P + 1) * S)) ^ 2 = (P / (P + 1) ^ 2) * (1 / S ^ 2) := by
      field_simp
    rw [show ((a : ℝ) * (b : ℝ) * (c : ℝ)) * amp a b c ^ 2 = P * (1 / ((P + 1) * S)) ^ 2 by rfl,
      hcalc]
    have h1 : P / (P + 1) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    have h2 : 1 / S ^ 2 ≤ 1 / S := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc (P / (P + 1) ^ 2) * (1 / S ^ 2) ≤ 1 * (1 / S) :=
          mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 / S := one_mul _
  refine ⟨noise, sigmaSq, noise2, sigmaSq2, ?_, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro a b c; dsimp [sigmaSq]; positivity
  · intro a b c; dsimp [sigmaSq]; positivity
  · rw [tendsto_order]
    refine ⟨fun x hx ↦ Filter.Eventually.of_forall fun d ↦
        lt_of_lt_of_le hx (by dsimp [sigmaSq]; positivity), fun y hy ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hy
    filter_upwards [(eventually_ge_atTop M).prod_mk
      ((eventually_ge_atTop M).prod_mk (eventually_ge_atTop M))] with d ⟨h1, h2, h3⟩
    have h1' : (M : ℝ) ≤ d.1 := Nat.cast_le.mpr h1
    have h2' : (M : ℝ) ≤ d.2.1 := Nat.cast_le.mpr h2
    have h3' : (M : ℝ) ≤ d.2.2 := Nat.cast_le.mpr h3
    calc sigmaSq d.1 d.2.1 d.2.2 = 1 / ((d.1 : ℝ) + d.2.1 + d.2.2 + 1) := rfl
      _ ≤ 1 / ((M : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      _ < y := hM
  · rw [tendsto_order]
    refine ⟨fun x hx ↦ Filter.Eventually.of_forall fun d ↦
        lt_of_lt_of_le hx (normalizedSqError_nonneg _ _), fun y hy ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hy (by norm_num : (0 : ℝ) < 4))
    filter_upwards [(eventually_ge_atTop (max M 1)).prod_mk
      ((eventually_ge_atTop (max M 1)).prod_mk (eventually_ge_atTop (max M 1)))]
      with d ⟨h1, h2, h3⟩
    have hh : 1 ≤ d.1 := le_trans (le_max_right M 1) h1
    have hv : 1 ≤ d.2.1 := le_trans (le_max_right M 1) h2
    have hf : 1 ≤ d.2.2 := le_trans (le_max_right M 1) h3
    have hM1 : (M : ℝ) ≤ d.1 := Nat.cast_le.mpr (le_trans (le_max_left M 1) h1)
    rw [normalizedSqError_def]
    simp only [add_sub_cancel_left]
    have hnum := hsq_norm d.1 d.2.1 d.2.2
    have hden := sampleTwoPaths_sqL2Norm_ge hh hv hf
    have hle : sqL2Norm (noise d.1 d.2.1 d.2.2) /
        sqL2Norm (vecChannel (withDims sample5gArray d.1 d.2.1 d.2.2) sampleTwoPaths 0) ≤
        (1 / ((d.1 : ℝ) + d.2.1 + d.2.2 + 1)) / (1 / 4) :=
      div_le_div₀ (by positivity) hnum (by norm_num) hden
    have hbd : (1 / ((d.1 : ℝ) + (d.2.1 : ℝ) + (d.2.2 : ℝ) + 1)) / (1 / 4) ≤
        4 * (1 / ((M : ℝ) + 1)) := by
      have hs : (M : ℝ) + 1 ≤ (d.1 : ℝ) + d.2.1 + d.2.2 + 1 := by
        have : (0 : ℝ) ≤ d.2.1 := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ d.2.2 := Nat.cast_nonneg _
        linarith
      have hinv : 1 / ((d.1 : ℝ) + d.2.1 + d.2.2 + 1) ≤ 1 / ((M : ℝ) + 1) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
      linarith
    linarith
  · intro a b; dsimp [sigmaSq2]; positivity
  · intro a b; dsimp [sigmaSq2]; positivity
  · rw [tendsto_order]
    refine ⟨fun x hx ↦ Filter.Eventually.of_forall fun d ↦
        lt_of_lt_of_le hx (by dsimp [sigmaSq2]; positivity), fun y hy ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hy
    filter_upwards [(eventually_ge_atTop M).prod_mk (eventually_ge_atTop M)] with d ⟨h1, h2⟩
    have h1' : (M : ℝ) ≤ d.1 := Nat.cast_le.mpr h1
    have h2' : (M : ℝ) ≤ d.2 := Nat.cast_le.mpr h2
    calc sigmaSq2 d.1 d.2 = 1 / ((d.1 : ℝ) + d.2 + 1) := rfl
      _ ≤ 1 / ((M : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      _ < y := hM
  · rw [tendsto_order]
    refine ⟨fun x hx ↦ Filter.Eventually.of_forall fun d ↦
        lt_of_lt_of_le hx (normalizedSqError_nonneg _ _), fun y hy ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hy (by norm_num : (0 : ℝ) < 4))
    filter_upwards [(eventually_ge_atTop (max M 1)).prod_mk (eventually_ge_atTop (max M 1))]
      with d ⟨h1, h2⟩
    have hh : 1 ≤ d.1 := le_trans (le_max_right M 1) h1
    have hv : 1 ≤ d.2 := le_trans (le_max_right M 1) h2
    have hM1 : (M : ℝ) ≤ d.1 := Nat.cast_le.mpr (le_trans (le_max_left M 1) h1)
    rw [normalizedSqError_def]
    simp only [add_sub_cancel_left]
    have hnum := hsq_norm d.1 d.2 N_f
    have hden := sampleTwoPaths_sqL2Norm_ge hh hv hNf
    have hle : sqL2Norm (noise2 d.1 d.2) /
        sqL2Norm (vecChannel (withDims sample5gArray d.1 d.2 N_f) sampleTwoPaths 0) ≤
        (1 / ((d.1 : ℝ) + d.2 + N_f + 1)) / (1 / 4) :=
      div_le_div₀ (by positivity) hnum (by norm_num) hden
    have hbd : (1 / ((d.1 : ℝ) + (d.2 : ℝ) + (N_f : ℝ) + 1)) / (1 / 4) ≤
        4 * (1 / ((M : ℝ) + 1)) := by
      have hs : (M : ℝ) + 1 ≤ (d.1 : ℝ) + d.2 + N_f + 1 := by
        have : (0 : ℝ) ≤ d.2 := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ N_f := Nat.cast_nonneg _
        linarith
      have hinv : 1 / ((d.1 : ℝ) + d.2 + N_f + 1) ≤ 1 / ((M : ℝ) + 1) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
      linarith
    linarith

/-- Per-path parameter vector `Ω_p(t) = [cos θ_p sin φ_p, sin θ_p, ω_p, τ_p(t)]`
(Eq. `Omega_allparmeters`). -/
@[expose] noncomputable def multipathParamEntry (arr : WidebandMimoArray) (path : PropagationPath)
    (t : ℝ) : Fin 4 → ℝ :=
  ![Real.cos path.eod * Real.sin path.aod, Real.sin path.eod,
    dopplerFreq arr path, pathDelay arr path t]

/-- Multipath parameter vector `Ω(t) = [Ω_1(t), ..., Ω_P(t)]^T` (Definition 1). -/
@[expose] noncomputable def multipathParamVec {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) : Fin P → Fin 4 → ℝ :=
  fun p ↦ multipathParamEntry arr (paths p) t

/-! ### Section 3: Definition 2 (`definition2`), Proposition 1 Refutation, and Non-Vacuity -/

/-- Auxiliary sample ratio `𝒩_s = max(Q / (N_s - Q + 1), 1)` (Definition 2). -/
@[expose] noncomputable def calNs (N_s Q : ℕ) : ℝ :=
  max ((Q : ℝ) / ((N_s : ℝ) - (Q : ℝ) + 1)) 1
/-- Auxiliary path-to-sample ratio `𝒬 = max(P / (Q - 1), 4)` (Definition 2). -/
@[expose] noncomputable def calQ (P Q : ℕ) : ℝ :=
  max ((P : ℝ) / ((Q : ℝ) - 1)) 4
/-- Objective function `F_1(L, R) = 𝒩_s / (N_v^{BS} - R + 1) + L - 1` (Eq. `definition_F1`). -/
@[expose] noncomputable def funcF1 (N_v N_s Q : ℕ) (L R : ℝ) : ℝ :=
  calNs N_s Q / ((N_v : ℝ) - R + 1) + L - 1
/-- Domain constraints for `F_1(L, R)` (Eq. `Condition L R F1`). -/
@[expose] def funcF1Domain (P N_v Q : ℕ) (L R : ℝ) : Prop :=
  L * R ≥ calQ P Q ∧ L ≥ 2 ∧ (N_v : ℝ) ≥ R ∧ R ≥ 2
/-- Objective function `F_2(R)` (Eq. `definition_F2`). -/
@[expose] noncomputable def funcF2 (P N_v N_s Q : ℕ) (R : ℝ) : ℝ :=
  (P : ℝ) / (((N_s : ℝ) - (Q : ℝ) + 1) * ((N_v : ℝ) - R + 1)) +
    (P : ℝ) / ((R - 1) * (Q : ℝ)) - 1
/-- Domain constraints for `F_2(R)` (Eq. `Condition L R F2`). -/
@[expose] def funcF2Domain (P N_v Q : ℕ) (L R : ℝ) : Prop :=
  L * (Q : ℝ) ≥ max ((P : ℝ) / (R - 1)) 4 ∧ (N_v : ℝ) ≥ R ∧ R ≥ 2
/-- Candidate vertical pencil size `R_1` (Eq. `R1-L1`). -/
@[expose] noncomputable def candR1 (P N_v N_s Q : ℕ) : ℝ :=
  (Real.sqrt (calQ P Q) / (Real.sqrt (calNs N_s Q) + Real.sqrt (calQ P Q))) * ((N_v : ℝ) + 1)
/-- Candidate horizontal pencil size `L_1` (Eq. `R1-L1`). -/
@[expose] noncomputable def candL1 (P N_v N_s Q : ℕ) : ℝ :=
  (Real.sqrt (calQ P Q) * (Real.sqrt (calNs N_s Q) + Real.sqrt (calQ P Q))) / ((N_v : ℝ) + 1)
/-- Candidate vertical pencil size `R_2` (Eq. `R2-L2`). -/
@[expose] noncomputable def candR2 (P N_v N_s Q : ℕ) : ℝ :=
  (Real.sqrt (calQ P Q) / (Real.sqrt (calQ P Q) - Real.sqrt (calNs N_s Q))) * ((N_v : ℝ) + 1)
/-- Candidate horizontal pencil size `L_2` (Eq. `R2-L2`). -/
@[expose] noncomputable def candL2 (P N_v N_s Q : ℕ) : ℝ :=
  (Real.sqrt (calQ P Q) * (Real.sqrt (calQ P Q) - Real.sqrt (calNs N_s Q))) / ((N_v : ℝ) + 1)
/-- Candidate vertical pencil size `R_3 = 𝒬 / 2` (Proposition 1). -/
@[expose] noncomputable def candR3 (P Q : ℕ) : ℝ := calQ P Q / 2
/-- Candidate horizontal pencil size `L_3 = 2` (Proposition 1). -/
@[expose] def candL3 : ℝ := 2
/-- Candidate vertical pencil size `R_4 = 2` (Proposition 1). -/
@[expose] def candR4 : ℝ := 2
/-- Candidate horizontal pencil size `L_4 = 𝒬 / 2` (Proposition 1). -/
@[expose] noncomputable def candL4 (P Q : ℕ) : ℝ := calQ P Q / 2
/-- Candidate vertical pencil size `R_5 = N_v^{BS}` (Proposition 1). -/
@[expose] def candR5 (N_v : ℕ) : ℝ := (N_v : ℝ)
/-- Candidate horizontal pencil size `L_5 = 𝒬 / N_v^{BS}` (Proposition 1). -/
@[expose] noncomputable def candL5 (P N_v Q : ℕ) : ℝ := calQ P Q / (N_v : ℝ)

/-- First sub-bound `f_{N_v^{BS}, N_s, 1}` in Proposition 1 (Eq. `Proposition1_f1`). -/
@[expose] noncomputable def subBoundF1 (P N_v N_s Q : ℕ) : ℝ :=
  max ((N_v : ℝ) * funcF1 N_v N_s Q (candL1 P N_v N_s Q) (candR1 P N_v N_s Q))
    (max ((N_v : ℝ) * funcF1 N_v N_s Q (candL2 P N_v N_s Q) (candR2 P N_v N_s Q))
      (max ((N_v : ℝ) * funcF1 N_v N_s Q candL3 (candR3 P Q))
        (max ((N_v : ℝ) * funcF1 N_v N_s Q (candL4 P Q) candR4)
          ((N_v : ℝ) * funcF1 N_v N_s Q (candL5 P N_v Q) (candR5 N_v)))))

/-- Candidate point `R_6` for `F_2` (Eq. `R6`). -/
@[expose] noncomputable def candR6 (N_v N_s Q : ℕ) : ℝ :=
  (Real.sqrt ((N_s : ℝ) - (Q : ℝ) + 1) * ((N_v : ℝ) + 1)) /
    (Real.sqrt ((N_s : ℝ) - (Q : ℝ) + 1) + Real.sqrt (Q : ℝ))

/-- Candidate point `R_7` for `F_2` (Eq. `R7`). -/
@[expose] noncomputable def candR7 (N_v N_s Q : ℕ) : ℝ :=
  (Real.sqrt ((N_s : ℝ) - (Q : ℝ) + 1) * ((N_v : ℝ) + 1)) /
    (Real.sqrt ((N_s : ℝ) - (Q : ℝ) + 1) - Real.sqrt (Q : ℝ))

/-- Maximum value `F_{2,max}` in Proposition 1 (Eq. `F2max`). -/
@[expose] noncomputable def funcF2Max (P N_v N_s Q : ℕ) : ℝ :=
  if (Q : ℝ) < ((N_s : ℝ) + 1) / 2 then
    max (funcF2 P N_v N_s Q (max 2 (candR6 N_v N_s Q)))
      (max (funcF2 P N_v N_s Q (max 2 (candR7 N_v N_s Q))) (funcF2 P N_v N_s Q (N_v : ℝ)))
  else if (Q : ℝ) > ((N_s : ℝ) + 1) / 2 then
    max (funcF2 P N_v N_s Q (max 2 (candR6 N_v N_s Q)))
      (funcF2 P N_v N_s Q (max 2 (candR7 N_v N_s Q)))
  else funcF2 P N_v N_s Q (((N_v : ℝ) + 1) / 2)

/-- Second sub-bound `f_{N_v^{BS}, N_s, 2}` in Proposition 1 (Eq. `Proposition1_f2`). -/
@[expose] noncomputable def subBoundF2 (P N_v N_s Q R : ℕ) : ℝ :=
  if (N_v : ℝ) - (P : ℝ) + 1 ≥ (R : ℝ) ∧ (R : ℝ) ≥ (P : ℝ) / 4 + 1 then
    (N_v : ℝ) * (1 / ((N_s : ℝ) - 1) + 1)
  else if min ((N_v : ℝ) - (P : ℝ) + 1) ((P : ℝ) / 4 + 1) ≥ (R : ℝ) ∧ (R : ℝ) ≥ 2 then
    (N_v : ℝ) * (1 / ((N_s : ℝ) - (Q : ℝ) + 1) + (P : ℝ) / (Q : ℝ) - 1)
  else if (N_v : ℝ) ≥ (R : ℝ) ∧
      (R : ℝ) ≥ max ((N_v : ℝ) - (P : ℝ) + 1) (max ((P : ℝ) / 4 + 1) 2) then
    (N_v : ℝ) * ((P : ℝ) / ((N_s : ℝ) - 1) + 1)
  else if (P : ℝ) > (R : ℝ) ∧ (R : ℝ) ≥ max ((N_v : ℝ) - (P : ℝ) + 1) 2 then
    (N_v : ℝ) * funcF2Max P N_v N_s Q
  else 0

/-- Claimed lower bound on total BS antennas `N_t` in Proposition 1 (Eq. `Proposition1`). -/
@[expose] noncomputable def prop1LowerBound (P N_v N_s Q R : ℕ) : ℝ :=
  max (subBoundF1 P N_v N_s Q) (subBoundF2 P N_v N_s Q R)

private theorem horiz_vert_inj_half_lambda (arr : WidebandMimoArray)
    (paths : Fin 2 → PropagationPath) (hw : arr.wavelength ≠ 0)
    (hdh : arr.horizSpacing = arr.wavelength / 2)
    (h0e : (paths 0).eod = 0) (h0a : (paths 0).aod = 0)
    (h1e : (paths 1).eod = 0) (h1a : (paths 1).aod = Real.pi / 6) :
    Function.Injective (fun p ↦ (horizSignature arr (paths p), vertSignature arr (paths p))) := by
  have hs0 : horizSignature arr (paths 0) = 1 := by rw [horizSignature_def, h0e, h0a]; simp
  have hs1 : horizSignature arr (paths 1) = Complex.I := by
    rw [horizSignature_def, h1e, h1a, hdh]; simp only [Real.cos_zero, Real.sin_pi_div_six]
    have harg : Complex.I * ((2 * Real.pi * (arr.wavelength / 2 * 1 * (1 / 2)) /
        arr.wavelength : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by
      field_simp; push_cast; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  intro i j hij; fin_cases i <;> fin_cases j
  · rfl
  · have hre := congrArg Complex.re (hs0.symm.trans ((congrArg Prod.fst hij).trans hs1))
    simp at hre
  · have hre := congrArg Complex.re (hs0.symm.trans ((congrArg Prod.fst hij.symm).trans hs1))
    simp at hre
  · rfl

private noncomputable def prop1WitnessArray : WidebandMimoArray :=
  { speedOfLight := 3e8, carrierFreq := 3.5e9, numHoriz := 6, numVert := 6, numSubcarriers := 32,
    horizSpacing := 3e8 / (2 * 3.5e9), vertSpacing := 3e8 / (2 * 3.5e9),
    firstSubcarrier := 3.5e9, subcarrierSpacing := 3e4, samplePeriod := 5e-4,
    uePos := ![0, 0, 0], speed := 100 / 3, velElev := 0, velAzim := 0 }

private noncomputable def prop1WitnessPaths : Fin 2 → PropagationPath
  | 0 => { amplitude := 1, eoa := 0, aoa := 0, eod := 0, aod := 0, initDelay := 1e-7 }
  | 1 => { amplitude := 1 / 2, eoa := 0, aoa := Real.pi / 4, eod := 0, aod := Real.pi / 6,
           initDelay := 2e-7 }

private theorem prop1Witness_horiz_inj :
    Function.Injective (fun p ↦ (horizSignature prop1WitnessArray (prop1WitnessPaths p),
      vertSignature prop1WitnessArray (prop1WitnessPaths p))) :=
  horiz_vert_inj_half_lambda prop1WitnessArray prop1WitnessPaths
    (by rw [WidebandMimoArray.wavelength_def]; simp [prop1WitnessArray]; norm_num)
    (by rw [WidebandMimoArray.wavelength_def]; simp [prop1WitnessArray]; norm_num) rfl rfl rfl rfl

private theorem prop1Witness_base :
    prop1WitnessArray.IsPhysical ∧ (∀ p : Fin 2, (prop1WitnessPaths p).amplitude ≠ 0) ∧
    ((prop1WitnessPaths 0).eod, (prop1WitnessPaths 0).aod) ≠
      ((prop1WitnessPaths 1).eod, (prop1WitnessPaths 1).aod) ∧
    ((prop1WitnessPaths 0).eoa, (prop1WitnessPaths 0).aoa) ≠
      ((prop1WitnessPaths 1).eoa, (prop1WitnessPaths 1).aoa) ∧
    funcF1Domain 2 prop1WitnessArray.numVert 27 3 3 ∧
    funcF2Domain 2 prop1WitnessArray.numVert 27 3 3 ∧
    (mp3dAngleDelay prop1WitnessArray prop1WitnessPaths 0 3 3 3
      (by decide) (by decide) (by decide)).rank = 2 ∧
    (mp3dAngleDoppler prop1WitnessArray prop1WitnessPaths 3 3 27 29
      (by decide) (by decide)).rank = 2 ∧
    (realMPMatrix (mp3dAngleDelayFlat prop1WitnessArray prop1WitnessPaths 0 3 3 3)).rank = 2 ∧
    (realMPMatrix (mp3dAngleDopplerFlat prop1WitnessArray prop1WitnessPaths 3 3 27 29)).rank =
      2 := by
  have hamp : ∀ p : Fin 2, (prop1WitnessPaths p).amplitude ≠ 0 :=
    fun p ↦ by fin_cases p <;> simp [prop1WitnessPaths]
  refine ⟨?_, hamp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [WidebandMimoArray.isPhysical_def]; simp only [prop1WitnessArray]; norm_num
  · intro h; have h2 := congrArg Prod.snd h; dsimp [prop1WitnessPaths] at h2; linarith [Real.pi_pos]
  · intro h; have h2 := congrArg Prod.snd h; dsimp [prop1WitnessPaths] at h2; linarith [Real.pi_pos]
  · rw [funcF1Domain, calQ]; simp only [prop1WitnessArray]; norm_num
  · rw [funcF2Domain]; simp only [prop1WitnessArray]; norm_num
  · exact rank_mp3dAngleDelay_eq prop1WitnessArray prop1WitnessPaths 0 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      prop1Witness_horiz_inj hamp
  · exact rank_mp3dAngleDoppler_eq prop1WitnessArray prop1WitnessPaths (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) prop1Witness_horiz_inj hamp
  · exact rank_realMPMatrix_mp3dAngleDelayFlat_eq prop1WitnessArray prop1WitnessPaths 0
      (by decide) (by decide) (by decide) (by decide) (by decide)
      prop1Witness_horiz_inj hamp
  · exact rank_realMPMatrix_mp3dAngleDopplerFlat_eq prop1WitnessArray prop1WitnessPaths
      (by decide) (by decide) (by decide) (by decide) (by decide)
      prop1Witness_horiz_inj hamp

/-- Case-2 disproof of Proposition 1 (`proposition1`, Eq. `Proposition1`): on a physical 5G-like
6 × 6 wideband array (`N_t = 36`, `P = 2`, `L = R = K = 3`, `N_s = 29`, `Q = 27`, `N_f = 32`),
all positivity, wideband, strict pencil, necessary rank-dimension, Definition 2 domain, and full
complex + real UMP rank `= 2` hypotheses hold, yet `N_t = 36 < 52 ≤ prop1LowerBound 2 6 29 27 3`. -/
theorem disproof_proposition1 :
    ∃ (arr : WidebandMimoArray) (paths : Fin 2 → PropagationPath) (t : ℝ)
      (L R K Q N_s : ℕ) (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert)
      (hK : K ≤ arr.numSubcarriers),
      arr.IsPhysical ∧ (∀ p : Fin 2, (paths p).amplitude ≠ 0) ∧
      ((paths 0).eod, (paths 0).aod) ≠ ((paths 1).eod, (paths 1).aod) ∧
      Function.Injective (fun p ↦ (horizSignature arr (paths p), vertSignature arr (paths p))) ∧
      N_s < arr.numSubcarriers ∧
      (2 < L ∧ L < arr.numHoriz - 2 + 1) ∧ (2 < R ∧ R < arr.numVert - 2 + 1) ∧
      (2 < K ∧ K < arr.numSubcarriers - 2 + 1) ∧ (2 < Q ∧ Q < N_s - 2 + 1) ∧
      (L * R * (K - 1) ≥ 2 ∧ L * K * (R - 1) ≥ 2 ∧ R * K * (L - 1) ≥ 2 ∧
        (arr.numHoriz - L + 1) * (arr.numVert - R + 1) * (arr.numSubcarriers - K + 1) ≥ 2) ∧
      (L * R * (Q - 1) ≥ 2 ∧ L * Q * (R - 1) ≥ 2 ∧ R * Q * (L - 1) ≥ 2 ∧
        (arr.numHoriz - L + 1) * (arr.numVert - R + 1) * (N_s - Q + 1) ≥ 2) ∧
      funcF1Domain 2 arr.numVert Q L R ∧ funcF2Domain 2 arr.numVert Q L R ∧
      (mp3dAngleDelay arr paths t L R K hL hR hK).rank = 2 ∧
      (mp3dAngleDoppler arr paths L R Q N_s hL hR).rank = 2 ∧
      (realMPMatrix (mp3dAngleDelayFlat arr paths t L R K)).rank = 2 ∧
      (realMPMatrix (mp3dAngleDopplerFlat arr paths L R Q N_s)).rank = 2 ∧
      (arr.numAntennas : ℝ) < prop1LowerBound 2 arr.numVert N_s Q R := by
  obtain ⟨hp, hamp, heod, _, hf1, hf2, hr1, hr2, hrr1, hrr2⟩ := prop1Witness_base
  refine ⟨prop1WitnessArray, prop1WitnessPaths, 0, 3, 3, 3, 27, 29,
    by decide, by decide, by decide, hp, hamp, heod, prop1Witness_horiz_inj,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    hf1, hf2, hr1, hr2, hrr1, hrr2, ?_⟩
  have h52 : (36 : ℝ) < (prop1WitnessArray.numVert : ℝ) * funcF1 prop1WitnessArray.numVert 29 27
      (candL5 2 prop1WitnessArray.numVert 27) (candR5 prop1WitnessArray.numVert) := by
    rw [funcF1, calNs, candL5, candR5, calQ]; simp only [prop1WitnessArray]; norm_num
  have hsub : (prop1WitnessArray.numVert : ℝ) * funcF1 prop1WitnessArray.numVert 29 27
        (candL5 2 prop1WitnessArray.numVert 27) (candR5 prop1WitnessArray.numVert) ≤
      subBoundF1 2 prop1WitnessArray.numVert 29 27 :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hprop : subBoundF1 2 prop1WitnessArray.numVert 29 27 ≤
      prop1LowerBound 2 prop1WitnessArray.numVert 29 27 3 :=
    le_max_left _ _
  have hant : (prop1WitnessArray.numAntennas : ℝ) = 36 := by
    rw [WidebandMimoArray.numAntennas_def]; simp [prop1WitnessArray]
  linarith

/-- Non-vacuity witness showing that a single concrete non-degenerate 2-path physical wideband
array simultaneously satisfies all standing and local hypotheses of Theorem 1, Theorem 2, and
Proposition 1 (including Assumption 1, strict pencil bounds, Eqs. `NC_3D-MP` and
`NC_3D-MP_angular_frequency`, Definition 2 domain conditions, and full complex + real UMP
ranks `= 2`). -/
theorem standing_hypotheses_nonvacuity :
    ∃ (arr : WidebandMimoArray) (paths : Fin 2 → PropagationPath) (t : ℝ)
      (L R K Q N_s : ℕ) (hL : L ≤ arr.numHoriz) (hR : R ≤ arr.numVert)
      (hK : K ≤ arr.numSubcarriers),
      arr.IsPhysical ∧ (∀ p : Fin 2, (paths p).amplitude ≠ 0) ∧
      ((paths 0).eod, (paths 0).aod) ≠ ((paths 1).eod, (paths 1).aod) ∧
      ((paths 0).eoa, (paths 0).aoa) ≠ ((paths 1).eoa, (paths 1).aoa) ∧
      Function.Injective (fun p ↦ (horizSignature arr (paths p), vertSignature arr (paths p))) ∧
      N_s < arr.numSubcarriers ∧
      (2 < L ∧ L < arr.numHoriz - 2 + 1) ∧ (2 < R ∧ R < arr.numVert - 2 + 1) ∧
      (2 < K ∧ K < arr.numSubcarriers - 2 + 1) ∧ (2 < Q ∧ Q < N_s - 2 + 1) ∧
      (L * R * (K - 1) ≥ 2 ∧ L * K * (R - 1) ≥ 2 ∧ R * K * (L - 1) ≥ 2 ∧
        (arr.numHoriz - L + 1) * (arr.numVert - R + 1) * (arr.numSubcarriers - K + 1) ≥ 2) ∧
      (L * R * (Q - 1) ≥ 2 ∧ L * Q * (R - 1) ≥ 2 ∧ R * Q * (L - 1) ≥ 2 ∧
        (arr.numHoriz - L + 1) * (arr.numVert - R + 1) * (N_s - Q + 1) ≥ 2) ∧
      funcF1Domain 2 arr.numVert Q L R ∧ funcF2Domain 2 arr.numVert Q L R ∧
      SatisfiesAssumption1 arr paths t (fun _ _ _ _ ↦ 0) (fun _ _ _ ↦ 0) ∧
      SatisfiesAssumption1FixedNf arr paths t arr.numSubcarriers (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      (mp3dAngleDelay arr paths t L R K hL hR hK).rank = 2 ∧
      (mp3dAngleDoppler arr paths L R Q N_s hL hR).rank = 2 ∧
      (realMPMatrix (mp3dAngleDelayFlat arr paths t L R K)).rank = 2 ∧
      (realMPMatrix (mp3dAngleDopplerFlat arr paths L R Q N_s)).rank = 2 := by
  obtain ⟨hp, hamp, heod, heoa, hf1, hf2, hr1, hr2, hrr1, hrr2⟩ := prop1Witness_base
  have hzero := satisfiesAssumption1_zero_noise prop1WitnessArray prop1WitnessPaths 0
    prop1WitnessArray.numSubcarriers
  exact ⟨prop1WitnessArray, prop1WitnessPaths, 0, 3, 3, 3, 27, 29,
    by decide, by decide, by decide, hp, hamp, heod, heoa, prop1Witness_horiz_inj,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    hf1, hf2, hzero.1, hzero.2, hr1, hr2, hrr1, hrr2⟩

end Papers.arxiv_2208_01935
