module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pongpisit Thanasutives, Takashi Morita,
   Masayuki Numao, Ken-ichi Fukui, "Noise-aware Physics-informed Machine Learning for Robust PDE
   Discovery", arXiv:2206.12901v5, https://arxiv.org/abs/2206.12901, DOI:
   https://doi.org/10.1088/2632-2153/acb1f0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.ComplexOLS
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Papers.arxiv_2206_12901.CanonicalPDEs
public import Papers.arxiv_2206_12901.DenoisingDFT
public import Papers.arxiv_2206_12901.SolverPreselector

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Denoising Physics-Informed Neural Networks (dPINNs) and Least-Squares Finetuning

Formalization of Step (3) of the noise-aware Physics-Informed Machine Learning (nPIML) framework
(`arXiv:2206.12901`): double affine denoising and space-time pair operators,
high-noise standardization and clamping (`method.tex` lines 117–123, `ALG2.tex` lines 8–12,
`result.tex` lines 203–206), real and complex dPINNs total losses (`method.tex` lines 23–24,
105–115, `eq:burgers_example`), Algorithm 2 real and complex ordinary least-squares (OLS) global
optimality and uniqueness (`ALG2.tex` line 17), and non-vacuity witnesses for viscous Burgers'
equation and the Quantum Harmonic Oscillator (QHO), all proved under standard Lean axioms.

## Main declarations

- **Double affine denoising and high-noise scaling**: `Papers.arxiv_2206_12901.affineDenoiseVar`,
  `Papers.arxiv_2206_12901.betaCoordScale`, `Papers.arxiv_2206_12901.betaClamp`,
  `Papers.arxiv_2206_12901.denoiseSpaceTime`,
  `Papers.arxiv_2206_12901.unbiasedStandardize`, `Papers.arxiv_2206_12901.highNoiseProj`,
  `Papers.arxiv_2206_12901.unbiasedStandardize_eq_sqrt_smul_standardizeVec`,
  `Papers.arxiv_2206_12901.unbiasedSampleStdDev_sub_affineDenoiseVar_highNoiseProj_le`.
- **Real dPINNs loss, Burgers alignment, and Algorithm 2 real OLS optimality**:
  `Papers.arxiv_2206_12901.dpinnTotalLoss`,
  `Papers.arxiv_2206_12901.burgersEffectiveCandidates`,
  `Papers.arxiv_2206_12901.burgersEffectiveCandidates_mulVec_eq_spatialOp`,
  `Papers.arxiv_2206_12901.unsupLoss_linear_eq_olsObjective_div`,
  `Papers.arxiv_2206_12901.isMinOn_dpinnTotalLoss_iff_normalEq`,
  `Papers.arxiv_2206_12901.isMinOn_dpinnTotalLoss_iff_eq_multipleOlsEstimate`.
- **Complex dPINNs loss and Algorithm 2 complex OLS optimality**:
  `Papers.arxiv_2206_12901.complexDpinnTotalLoss`,
  `Papers.arxiv_2206_12901.complexUnsupLoss_linear_eq_complexOlsObjective_div`,
  `Papers.arxiv_2206_12901.isMinOn_complexDpinnTotalLoss_iff_normalEq`,
  `Papers.arxiv_2206_12901.isMinOn_complexDpinnTotalLoss_iff_eq_complexOlsEstimate`.
- **Non-vacuity witnesses**: `Papers.arxiv_2206_12901.exists_nontrivial_woodBurgers_alg2_witness`,
  `Papers.arxiv_2206_12901.exists_nontrivial_qho_complex_alg2_witness`.
-/

public section

namespace Papers.arxiv_2206_12901

open scoped BigOperators Matrix

private lemma sum_sub_sampleMean_div_std_pinn {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    ∑ i : ι, (y i - ProbabilityTheory.sampleMean y) /
      ProbabilityTheory.unbiasedSampleStdDev y = 0 := by
  simp_rw [← Finset.sum_div]
  have hsum : ∑ i : ι, (y i - ProbabilityTheory.sampleMean y) = 0 := by
    simpa only [ProbabilityTheory.centerVec_apply] using ProbabilityTheory.sum_centerVec y
  rw [hsum, zero_div]

private lemma unbiasedSampleVariance_sub_sampleMean_div_std_pinn {ι : Type*} [Fintype ι]
    {y : ι → ℝ} (hV : 0 < ProbabilityTheory.unbiasedSampleVariance y) :
    ProbabilityTheory.unbiasedSampleVariance
      (fun i ↦ (y i - ProbabilityTheory.sampleMean y) /
        ProbabilityTheory.unbiasedSampleStdDev y) = 1 := by
  let z : ι → ℝ := fun i ↦ (y i - ProbabilityTheory.sampleMean y) /
    ProbabilityTheory.unbiasedSampleStdDev y
  have hm : ProbabilityTheory.sampleMean z = 0 := by
    rw [ProbabilityTheory.sampleMean_apply, sum_sub_sampleMean_div_std_pinn, zero_div]
  have hvar : ProbabilityTheory.unbiasedSampleVariance z =
      ProbabilityTheory.unbiasedSampleVariance y /
        ProbabilityTheory.unbiasedSampleVariance y := by
    rw [ProbabilityTheory.unbiasedSampleVariance_def, hm]
    simp only [sub_zero, z, div_pow, ← Finset.sum_div,
      ProbabilityTheory.unbiasedSampleStdDev_sq]
    rw [div_right_comm]
    simp only [← ProbabilityTheory.unbiasedSampleVariance_def]
  rw [hvar, div_self hV.ne']

/-! ### 1. Double Affine Denoising, Space-Time Operator, and High-Noise Scaling -/

section AffineDenoisingAndProj

/-- Affine denoising transformation `v~ = v - β * P_S`. -/
def affineDenoiseVar {ι : Type*} (v : ι → ℝ) (β : ℝ) (P_S : ι → ℝ) : ι → ℝ :=
  fun i ↦ v i - β * P_S i

lemma affineDenoiseVar_def {ι : Type*} (v : ι → ℝ) (β : ℝ) (P_S : ι → ℝ) :
    affineDenoiseVar v β P_S = fun i ↦ v i - β * P_S i := by rfl

@[simp, grind =]
lemma affineDenoiseVar_apply {ι : Type*} (v : ι → ℝ) (β : ℝ) (P_S : ι → ℝ) (i : ι) :
    affineDenoiseVar v β P_S i = v i - β * P_S i := by rfl

/-- Zero-perturbation identity: `β = 0` leaves `v` unchanged. -/
theorem affineDenoiseVar_zero_beta {ι : Type*} (v P_S : ι → ℝ) :
    affineDenoiseVar v 0 P_S = v := by ext i; simp [affineDenoiseVar_apply]

/-- Zero-noise identity: `P_S = 0` leaves `v` unchanged. -/
theorem affineDenoiseVar_zero_proj {ι : Type*} (v : ι → ℝ) (β : ℝ) :
    affineDenoiseVar v β 0 = v := by ext i; simp [affineDenoiseVar_apply]

/-- Residual shift induced by `affineDenoiseVar`. -/
theorem sub_affineDenoiseVar {ι : Type*} (v : ι → ℝ) (β : ℝ) (P_S : ι → ℝ) (i : ι) :
    v i - affineDenoiseVar v β P_S i = β * P_S i := by
  rw [affineDenoiseVar_apply, sub_sub_cancel]

/-- Coordinatewise denoising intensity `β = √V(v) * β'`. -/
noncomputable def betaCoordScale {ι : Type*} [Fintype ι] (v : ι → ℝ) (β' : ℝ) : ℝ :=
  ProbabilityTheory.unbiasedSampleStdDev v * β'

lemma betaCoordScale_def {ι : Type*} [Fintype ι] (v : ι → ℝ) (β' : ℝ) :
    betaCoordScale v β' = ProbabilityTheory.unbiasedSampleStdDev v * β' := by rfl

@[simp, grind =]
lemma betaCoordScale_apply {ι : Type*} [Fintype ι] (v : ι → ℝ) (β' : ℝ) :
    betaCoordScale v β' = ProbabilityTheory.unbiasedSampleStdDev v * β' := by rfl

/-- Zero scale parameter `β' = 0` yields `betaCoordScale v 0 = 0`. -/
theorem betaCoordScale_zero {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    betaCoordScale v 0 = 0 := by rw [betaCoordScale_apply, mul_zero]

/-- Constant data vectors have `betaCoordScale (fun _ ↦ c) β' = 0`. -/
theorem betaCoordScale_const {ι : Type*} [Fintype ι] (c β' : ℝ) :
    betaCoordScale (fun _ : ι ↦ c) β' = 0 := by
  rw [betaCoordScale_apply, ProbabilityTheory.unbiasedSampleStdDev_def,
    ProbabilityTheory.unbiasedSampleVariance_const, Real.sqrt_zero, zero_mul]

/-- Bound `|betaCoordScale v β'| ≤ √V(v)` whenever `β' ∈ [-1, 1]`. -/
theorem abs_betaCoordScale_le_of_mem_Icc {ι : Type*} [Fintype ι] (v : ι → ℝ) {β' : ℝ}
    (hβ' : β' ∈ Set.Icc (-1 : ℝ) 1) :
    |betaCoordScale v β'| ≤ ProbabilityTheory.unbiasedSampleStdDev v := by
  rw [betaCoordScale_apply, abs_mul,
    abs_of_nonneg (ProbabilityTheory.unbiasedSampleStdDev_nonneg v)]
  exact mul_le_of_le_one_right (ProbabilityTheory.unbiasedSampleStdDev_nonneg v) (abs_le.mpr hβ')

/-- High-noise clamping of `β'` to `[-1, 1]`: `max (-1) (min 1 β')`. -/
def betaClamp (β' : ℝ) : ℝ := max (-1) (min 1 β')

lemma betaClamp_def (β' : ℝ) : betaClamp β' = max (-1) (min 1 β') := by rfl

@[simp, grind =]
lemma betaClamp_apply (β' : ℝ) : betaClamp β' = max (-1) (min 1 β') := by rfl

/-- `betaClamp β'` always lies in `Set.Icc (-1) 1`. -/
theorem betaClamp_mem_Icc (β' : ℝ) : betaClamp β' ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [betaClamp_apply, Set.mem_Icc]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Fixed-point characterization: `betaClamp β' = β' ↔ β' ∈ Set.Icc (-1) 1`. -/
theorem betaClamp_eq_self_iff (β' : ℝ) : betaClamp β' = β' ↔ β' ∈ Set.Icc (-1 : ℝ) 1 := by
  refine ⟨fun h ↦ h ▸ betaClamp_mem_Icc β', fun ⟨hlo, hhi⟩ ↦ ?_⟩
  rw [betaClamp_apply, min_eq_right hhi, max_eq_right hlo]

/-- Absolute value bound `|betaClamp β'| ≤ 1`. -/
theorem abs_betaClamp_le_one (β' : ℝ) : |betaClamp β'| ≤ 1 := abs_le.mpr (betaClamp_mem_Icc β')

/-- Clamped coordinate scale satisfies `|betaCoordScale v (betaClamp β')| ≤ √V(v)`. -/
theorem abs_betaCoordScale_betaClamp_le {ι : Type*} [Fintype ι] (v : ι → ℝ) (β' : ℝ) :
    |betaCoordScale v (betaClamp β')| ≤ ProbabilityTheory.unbiasedSampleStdDev v :=
  abs_betaCoordScale_le_of_mem_Icc v (betaClamp_mem_Icc β')

/-- Space-time pair denoising operator applying `affineDenoiseVar` with coordinatewise scales
`√V(x) * β'` and `√V(t) * β'`. -/
noncomputable def denoiseSpaceTime {ι : Type*} [Fintype ι] (x t : ι → ℝ) (β' : ℝ)
    (P_Sx P_St : ι → ℝ) : (ι → ℝ) × (ι → ℝ) :=
  (affineDenoiseVar x (betaCoordScale x β') P_Sx,
    affineDenoiseVar t (betaCoordScale t β') P_St)

lemma denoiseSpaceTime_def {ι : Type*} [Fintype ι] (x t : ι → ℝ) (β' : ℝ)
    (P_Sx P_St : ι → ℝ) :
    denoiseSpaceTime x t β' P_Sx P_St =
      (affineDenoiseVar x (betaCoordScale x β') P_Sx,
        affineDenoiseVar t (betaCoordScale t β') P_St) := by rfl

@[simp, grind =]
lemma denoiseSpaceTime_fst {ι : Type*} [Fintype ι] (x t : ι → ℝ) (β' : ℝ)
    (P_Sx P_St : ι → ℝ) :
    (denoiseSpaceTime x t β' P_Sx P_St).1 =
      affineDenoiseVar x (betaCoordScale x β') P_Sx := by rfl

@[simp, grind =]
lemma denoiseSpaceTime_snd {ι : Type*} [Fintype ι] (x t : ι → ℝ) (β' : ℝ)
    (P_Sx P_St : ι → ℝ) :
    (denoiseSpaceTime x t β' P_Sx P_St).2 =
      affineDenoiseVar t (betaCoordScale t β') P_St := by rfl

/-- Zero intensity `β' = 0` leaves the space-time pair `(x, t)` unchanged. -/
theorem denoiseSpaceTime_zero_beta {ι : Type*} [Fintype ι] (x t P_Sx P_St : ι → ℝ) :
    denoiseSpaceTime x t 0 P_Sx P_St = (x, t) := by
  rw [denoiseSpaceTime_def, betaCoordScale_zero, betaCoordScale_zero,
    affineDenoiseVar_zero_beta, affineDenoiseVar_zero_beta]

/-- Zero noise projections leave the space-time pair `(x, t)` unchanged. -/
theorem denoiseSpaceTime_zero_proj {ι : Type*} [Fintype ι] (x t : ι → ℝ) (β' : ℝ) :
    denoiseSpaceTime x t β' 0 0 = (x, t) := by
  rw [denoiseSpaceTime_def, affineDenoiseVar_zero_proj, affineDenoiseVar_zero_proj]

/-- Constant spatial coordinates are preserved by `denoiseSpaceTime`. -/
theorem denoiseSpaceTime_const_x {ι : Type*} [Fintype ι] (c : ℝ) (t : ι → ℝ) (β' : ℝ)
    (P_Sx P_St : ι → ℝ) :
    (denoiseSpaceTime (fun _ ↦ c) t β' P_Sx P_St).1 = fun _ ↦ c := by
  rw [denoiseSpaceTime_fst, betaCoordScale_const, affineDenoiseVar_zero_beta]

/-- Unbiased sample standardization `(y i - sampleMean y) / unbiasedSampleStdDev y`. Totalized
to `0` when `y` is constant or `Fintype.card ι ≤ 1`. -/
noncomputable def unbiasedStandardize {ι : Type*} [Fintype ι] (y : ι → ℝ) (i : ι) : ℝ :=
  (y i - ProbabilityTheory.sampleMean y) / ProbabilityTheory.unbiasedSampleStdDev y

lemma unbiasedStandardize_def {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    unbiasedStandardize y = fun i ↦
      (y i - ProbabilityTheory.sampleMean y) / ProbabilityTheory.unbiasedSampleStdDev y := by rfl

@[simp, grind =]
lemma unbiasedStandardize_apply {ι : Type*} [Fintype ι] (y : ι → ℝ) (i : ι) :
    unbiasedStandardize y i =
      (y i - ProbabilityTheory.sampleMean y) / ProbabilityTheory.unbiasedSampleStdDev y := by rfl

/-- The sample mean of `unbiasedStandardize y` is unconditionally `0`. -/
theorem sampleMean_unbiasedStandardize {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    ProbabilityTheory.sampleMean (unbiasedStandardize y) = 0 := by
  rw [ProbabilityTheory.sampleMean_apply,
    show ∑ i : ι, unbiasedStandardize y i = 0 from by
      simpa only [unbiasedStandardize_def] using sum_sub_sampleMean_div_std_pinn y, zero_div]

/-- Constant vectors standardize to `0`. -/
theorem unbiasedStandardize_eq_zero_of_const {ι : Type*} [Fintype ι] {y : ι → ℝ}
    (hconst : ∀ i j : ι, y i = y j) : unbiasedStandardize y = 0 := by
  ext i
  rw [unbiasedStandardize_apply, Pi.zero_apply]
  have hV : ProbabilityTheory.unbiasedSampleVariance y = 0 := by
    by_cases hcard : 2 ≤ Fintype.card ι
    · exact (ProbabilityTheory.unbiasedSampleVariance_eq_zero_iff hcard y).mpr hconst
    · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact ProbabilityTheory.unbiasedSampleVariance_of_subsingleton y
  rw [ProbabilityTheory.unbiasedSampleStdDev_def, hV, Real.sqrt_zero, div_zero]

/-- Exact bridge to L2-normalized `ProbabilityTheory.standardizeVec` for `2 ≤ Fintype.card ι`:
`unbiasedStandardize y = √(card ι - 1) • standardizeVec y`. -/
theorem unbiasedStandardize_eq_sqrt_smul_standardizeVec {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (y : ι → ℝ) :
    unbiasedStandardize y =
      Real.sqrt ((Fintype.card ι : ℝ) - 1) • ProbabilityTheory.standardizeVec y := by
  ext i
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [unbiasedStandardize_apply, Pi.smul_apply, smul_eq_mul,
    ProbabilityTheory.standardizeVec_apply, ProbabilityTheory.unbiasedSampleStdDev_def,
    ProbabilityTheory.unbiasedSampleVariance_def]
  by_cases hc : ProbabilityTheory.centeredL2Norm y = 0
  · obtain ⟨j₀⟩ := ‹Nonempty ι›
    have hy : y = fun _ ↦ y j₀ :=
      funext fun j ↦ (ProbabilityTheory.centeredL2Norm_eq_zero_iff_const y).mp hc j j₀
    rw [hy, ProbabilityTheory.sampleMean_const]; simp
  · simp only [← ProbabilityTheory.centerVec_apply, ProbabilityTheory.sum_sq_centerVec]
    have hn1 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
      linarith
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (ProbabilityTheory.centeredL2Norm_nonneg y)]
    have hsq : Real.sqrt ((Fintype.card ι : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hn1).ne'
    field_simp [hc, hsq]

/-- Specialization of `unbiasedStandardize_eq_sqrt_smul_standardizeVec` to `Fin N` (`2 ≤ N`). -/
theorem unbiasedStandardize_fin_eq_sqrt_smul_standardizeVec {N : ℕ} (hN : 2 ≤ N)
    (y : Fin N → ℝ) :
    unbiasedStandardize y =
      Real.sqrt ((N : ℝ) - 1) • ProbabilityTheory.standardizeVec y := by
  simpa [Fintype.card_fin] using
    unbiasedStandardize_eq_sqrt_smul_standardizeVec (by simpa [Fintype.card_fin] using hN) y

/-- When `y` is nonconstant (`∃ i j, y i ≠ y j`), `unbiasedStandardize y` has unit unbiased
sample variance. -/
theorem unbiasedSampleVariance_unbiasedStandardize {ι : Type*} [Fintype ι] {y : ι → ℝ}
    (hnc : ∃ i j : ι, y i ≠ y j) :
    ProbabilityTheory.unbiasedSampleVariance (unbiasedStandardize y) = 1 := by
  obtain ⟨i, j, hij⟩ := hnc
  have hcard : 2 ≤ Fintype.card ι := by
    by_contra hlt
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hij (congrArg y (Subsingleton.elim i j))
  have hVpos : 0 < ProbabilityTheory.unbiasedSampleVariance y :=
    lt_of_le_of_ne (ProbabilityTheory.unbiasedSampleVariance_nonneg y) fun h0 ↦
      hij ((ProbabilityTheory.unbiasedSampleVariance_eq_zero_iff hcard y).mp h0.symm i j)
  rw [unbiasedStandardize_def]
  exact unbiasedSampleVariance_sub_sampleMean_div_std_pinn hVpos

/-- Shift invariance of `unbiasedStandardize` on nonempty index sets. -/
theorem unbiasedStandardize_add_const {ι : Type*} [Fintype ι] [Nonempty ι] (y : ι → ℝ)
    (c : ℝ) : unbiasedStandardize (fun i ↦ y i + c) = unbiasedStandardize y := by
  ext i
  rw [unbiasedStandardize_apply, unbiasedStandardize_apply,
    ProbabilityTheory.sampleMean_add_const, ProbabilityTheory.unbiasedSampleStdDev_add_const]
  ring

/-- Positive scaling invariance of `unbiasedStandardize`. -/
theorem unbiasedStandardize_const_mul_pos {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (y : ι → ℝ) : unbiasedStandardize (fun i ↦ c * y i) = unbiasedStandardize y := by
  ext i
  rw [unbiasedStandardize_apply, unbiasedStandardize_apply,
    ProbabilityTheory.sampleMean_const_mul, ProbabilityTheory.unbiasedSampleStdDev_const_mul,
    abs_of_pos hc, ← mul_sub, mul_div_mul_left _ _ hc.ne']

/-- Negative scaling reverses the sign of `unbiasedStandardize`. -/
theorem unbiasedStandardize_const_mul_neg {ι : Type*} [Fintype ι] {c : ℝ} (hc : c < 0)
    (y : ι → ℝ) : unbiasedStandardize (fun i ↦ c * y i) = -unbiasedStandardize y := by
  ext i
  rw [unbiasedStandardize_apply, Pi.neg_apply, unbiasedStandardize_apply,
    ProbabilityTheory.sampleMean_const_mul, ProbabilityTheory.unbiasedSampleStdDev_const_mul,
    abs_of_neg hc, ← mul_sub]
  calc c * (y i - ProbabilityTheory.sampleMean y) /
        (-c * ProbabilityTheory.unbiasedSampleStdDev y)
      = c * (y i - ProbabilityTheory.sampleMean y) /
          (c * -ProbabilityTheory.unbiasedSampleStdDev y) := by ring
    _ = (y i - ProbabilityTheory.sampleMean y) / -ProbabilityTheory.unbiasedSampleStdDev y :=
        mul_div_mul_left _ _ hc.ne
    _ = -((y i - ProbabilityTheory.sampleMean y) / ProbabilityTheory.unbiasedSampleStdDev y) :=
        div_neg _

/-- `normalizedPSD ψ` coincides with `unbiasedStandardize (dftPSD ψ)`. -/
theorem normalizedPSD_eq_unbiasedStandardize {N : ℕ} [NeZero N] (ψ : ZMod N → ℂ) :
    normalizedPSD ψ = unbiasedStandardize (dftPSD ψ) := by
  ext k; rw [normalizedPSD_apply, unbiasedStandardize_apply]

/-- High-noise gradual projection scaling `0.01 * unbiasedStandardize rawOut`. -/
noncomputable def highNoiseProj {ι : Type*} [Fintype ι] (rawOut : ι → ℝ) (i : ι) : ℝ :=
  0.01 * unbiasedStandardize rawOut i

lemma highNoiseProj_def {ι : Type*} [Fintype ι] (rawOut : ι → ℝ) :
    highNoiseProj rawOut = fun i ↦ 0.01 * unbiasedStandardize rawOut i := by rfl

@[simp, grind =]
lemma highNoiseProj_apply {ι : Type*} [Fintype ι] (rawOut : ι → ℝ) (i : ι) :
    highNoiseProj rawOut i = 0.01 * unbiasedStandardize rawOut i := by rfl

/-- `highNoiseProj rawOut` has zero sample mean. -/
theorem sampleMean_highNoiseProj {ι : Type*} [Fintype ι] (rawOut : ι → ℝ) :
    ProbabilityTheory.sampleMean (highNoiseProj rawOut) = 0 := by
  rw [highNoiseProj_def, ProbabilityTheory.sampleMean_const_mul,
    sampleMean_unbiasedStandardize, mul_zero]

/-- Constant raw projection outputs yield identically zero `highNoiseProj`. -/
theorem highNoiseProj_eq_zero_of_const {ι : Type*} [Fintype ι] {rawOut : ι → ℝ}
    (hconst : ∀ i j : ι, rawOut i = rawOut j) : highNoiseProj rawOut = 0 := by
  ext i
  rw [highNoiseProj_apply, unbiasedStandardize_eq_zero_of_const hconst, Pi.zero_apply, mul_zero]

/-- Nonconstant raw projection outputs give `highNoiseProj` unbiased variance `0.01^2`. -/
theorem unbiasedSampleVariance_highNoiseProj {ι : Type*} [Fintype ι] {rawOut : ι → ℝ}
    (hnc : ∃ i j : ι, rawOut i ≠ rawOut j) :
    ProbabilityTheory.unbiasedSampleVariance (highNoiseProj rawOut) = 0.01 ^ 2 := by
  rw [highNoiseProj_def, ProbabilityTheory.unbiasedSampleVariance_const_mul,
    unbiasedSampleVariance_unbiasedStandardize hnc, mul_one]

/-- Nonconstant raw projection outputs give `highNoiseProj` unbiased standard deviation `0.01`. -/
theorem unbiasedSampleStdDev_highNoiseProj {ι : Type*} [Fintype ι] {rawOut : ι → ℝ}
    (hnc : ∃ i j : ι, rawOut i ≠ rawOut j) :
    ProbabilityTheory.unbiasedSampleStdDev (highNoiseProj rawOut) = 0.01 := by
  rw [ProbabilityTheory.unbiasedSampleStdDev_def, unbiasedSampleVariance_highNoiseProj hnc,
    Real.sqrt_sq (by norm_num)]

/-- With `betaClamp` and `highNoiseProj`, the induced denoising perturbation has unbiased standard
deviation at most `0.01 * √V(v)`. -/
theorem unbiasedSampleStdDev_sub_affineDenoiseVar_highNoiseProj_le {ι : Type*} [Fintype ι]
    (v rawOut : ι → ℝ) (β' : ℝ) :
    ProbabilityTheory.unbiasedSampleStdDev
        (fun i ↦ v i - affineDenoiseVar v (betaCoordScale v (betaClamp β'))
          (highNoiseProj rawOut) i) ≤
      0.01 * ProbabilityTheory.unbiasedSampleStdDev v := by
  have hfun : (fun i ↦ v i - affineDenoiseVar v (betaCoordScale v (betaClamp β'))
      (highNoiseProj rawOut) i) =
      fun i ↦ betaCoordScale v (betaClamp β') * highNoiseProj rawOut i := by
    ext i; rw [sub_affineDenoiseVar]
  rw [hfun, ProbabilityTheory.unbiasedSampleStdDev_const_mul]
  have hproj : ProbabilityTheory.unbiasedSampleStdDev (highNoiseProj rawOut) ≤ 0.01 := by
    by_cases hnc : ∃ i j : ι, rawOut i ≠ rawOut j
    · rw [unbiasedSampleStdDev_highNoiseProj hnc]
    · push Not at hnc
      rw [highNoiseProj_eq_zero_of_const hnc, show (0 : ι → ℝ) = fun _ ↦ 0 from rfl,
        ProbabilityTheory.unbiasedSampleStdDev_def,
        ProbabilityTheory.unbiasedSampleVariance_const, Real.sqrt_zero]
      norm_num
  calc |betaCoordScale v (betaClamp β')| *
        ProbabilityTheory.unbiasedSampleStdDev (highNoiseProj rawOut)
      ≤ ProbabilityTheory.unbiasedSampleStdDev v * 0.01 :=
        mul_le_mul (abs_betaCoordScale_betaClamp_le v β') hproj
          (ProbabilityTheory.unbiasedSampleStdDev_nonneg _)
          (ProbabilityTheory.unbiasedSampleStdDev_nonneg _)
    _ = 0.01 * ProbabilityTheory.unbiasedSampleStdDev v := mul_comm _ _

end AffineDenoisingAndProj

/-! ### 2. Real dPINNs Total Loss, Burgers Alignment, and Algorithm 2 Real OLS Optimality -/

section RealDpinnLossAndOLS

/-- Total real denoising PINNs objective `L_sup^{D~}(θ) + L_unsup^{D~'}(θ, N_ξ)`. -/
noncomputable def dpinnTotalLoss {Nf C : ℕ} (uNet : ℝ → ℝ → ℝ) (N_xi : (Fin C → ℝ) → ℝ)
    (Phi_E : Matrix (Fin Nf) (Fin C) ℝ) (xDenoised tDenoised uDenoised : Fin Nf → ℝ) : ℝ :=
  realSupLoss uNet xDenoised tDenoised uDenoised +
    unsupLoss uNet N_xi Phi_E xDenoised tDenoised

lemma dpinnTotalLoss_def {Nf C : ℕ} (uNet : ℝ → ℝ → ℝ) (N_xi : (Fin C → ℝ) → ℝ)
    (Phi_E : Matrix (Fin Nf) (Fin C) ℝ) (xDenoised tDenoised uDenoised : Fin Nf → ℝ) :
    dpinnTotalLoss uNet N_xi Phi_E xDenoised tDenoised uDenoised =
      realSupLoss uNet xDenoised tDenoised uDenoised +
        unsupLoss uNet N_xi Phi_E xDenoised tDenoised := by rfl

@[simp, grind =]
lemma dpinnTotalLoss_apply {Nf C : ℕ} (uNet : ℝ → ℝ → ℝ) (N_xi : (Fin C → ℝ) → ℝ)
    (Phi_E : Matrix (Fin Nf) (Fin C) ℝ) (xDenoised tDenoised uDenoised : Fin Nf → ℝ) :
    dpinnTotalLoss uNet N_xi Phi_E xDenoised tDenoised uDenoised =
      realSupLoss uNet xDenoised tDenoised uDenoised +
        unsupLoss uNet N_xi Phi_E xDenoised tDenoised := by rfl

/-- `dpinnTotalLoss` is always nonnegative. -/
theorem dpinnTotalLoss_nonneg {Nf C : ℕ} (uNet : ℝ → ℝ → ℝ) (N_xi : (Fin C → ℝ) → ℝ)
    (Phi_E : Matrix (Fin Nf) (Fin C) ℝ) (xDenoised tDenoised uDenoised : Fin Nf → ℝ) :
    0 ≤ dpinnTotalLoss uNet N_xi Phi_E xDenoised tDenoised uDenoised := by
  rw [dpinnTotalLoss_apply]
  exact add_nonneg (realSupLoss_nonneg uNet xDenoised tDenoised uDenoised)
    (unsupLoss_nonneg uNet N_xi Phi_E xDenoised tDenoised)

/-- Empty-grid guard: when `Nf = 0`, `dpinnTotalLoss` totalizes to `0`. -/
theorem dpinnTotalLoss_zero_nf {C : ℕ} (uNet : ℝ → ℝ → ℝ) (N_xi : (Fin C → ℝ) → ℝ)
    (Phi_E : Matrix (Fin 0) (Fin C) ℝ) (xDenoised tDenoised uDenoised : Fin 0 → ℝ) :
    dpinnTotalLoss uNet N_xi Phi_E xDenoised tDenoised uDenoised = 0 := by
  rw [dpinnTotalLoss_apply, realSupLoss_zero_nf, unsupLoss_zero_n uNet N_xi Phi_E, add_zero]

/-- Exact vanishing characterization of `dpinnTotalLoss` on nonempty collocation grids
(`0 < Nf`). -/
theorem dpinnTotalLoss_eq_zero_iff {Nf C : ℕ} (hNf : 0 < Nf) (uNet : ℝ → ℝ → ℝ)
    (N_xi : (Fin C → ℝ) → ℝ) (Phi_E : Matrix (Fin Nf) (Fin C) ℝ)
    (xDenoised tDenoised uDenoised : Fin Nf → ℝ) :
    dpinnTotalLoss uNet N_xi Phi_E xDenoised tDenoised uDenoised = 0 ↔
      (∀ i : Fin Nf, uNet (xDenoised i) (tDenoised i) = uDenoised i) ∧
        (∀ i : Fin Nf, solverTimeDeriv uNet (xDenoised i) (tDenoised i) = N_xi (Phi_E i)) := by
  rw [dpinnTotalLoss_apply,
    add_eq_zero_iff_of_nonneg (realSupLoss_nonneg uNet xDenoised tDenoised uDenoised)
      (unsupLoss_nonneg uNet N_xi Phi_E xDenoised tDenoised),
    realSupLoss_eq_zero_iff hNf]
  exact and_congr_right fun _ ↦ unsupLoss_eq_zero_iff hNf uNet N_xi Phi_E xDenoised tDenoised

/-- Burgers' effective candidate matrix `Φ_E = [u_{xx}, u * u_x]`. -/
noncomputable def burgersEffectiveCandidates {Nf : ℕ} (uNet : ℝ → ℝ → ℝ)
    (x t : Fin Nf → ℝ) : Matrix (Fin Nf) (Fin 2) ℝ :=
  ProbabilityTheory.designMatrixTwo
    (fun i ↦ deriv (deriv (fun y ↦ uNet y (t i))) (x i))
    (fun i ↦ uNet (x i) (t i) * deriv (fun y ↦ uNet y (t i)) (x i))

lemma burgersEffectiveCandidates_def {Nf : ℕ} (uNet : ℝ → ℝ → ℝ) (x t : Fin Nf → ℝ) :
    burgersEffectiveCandidates uNet x t =
      ProbabilityTheory.designMatrixTwo
        (fun i ↦ deriv (deriv (fun y ↦ uNet y (t i))) (x i))
        (fun i ↦ uNet (x i) (t i) * deriv (fun y ↦ uNet y (t i)) (x i)) := by rfl

@[simp, grind =]
lemma burgersEffectiveCandidates_apply_zero {Nf : ℕ} (uNet : ℝ → ℝ → ℝ)
    (x t : Fin Nf → ℝ) (i : Fin Nf) :
    burgersEffectiveCandidates uNet x t i 0 =
      deriv (deriv (fun y ↦ uNet y (t i))) (x i) := by rfl

@[simp, grind =]
lemma burgersEffectiveCandidates_apply_one {Nf : ℕ} (uNet : ℝ → ℝ → ℝ)
    (x t : Fin Nf → ℝ) (i : Fin Nf) :
    burgersEffectiveCandidates uNet x t i 1 =
      uNet (x i) (t i) * deriv (fun y ↦ uNet y (t i)) (x i) := by rfl

/-- Exact Burgers physics-constraint expansion: `(Φ_E *ᵥ ξ)_i = ξ_0 u_{xx} + ξ_1 u u_x`. -/
theorem burgersEffectiveCandidates_mulVec {Nf : ℕ} (uNet : ℝ → ℝ → ℝ) (x t : Fin Nf → ℝ)
    (ξ : Fin 2 → ℝ) (i : Fin Nf) :
    (burgersEffectiveCandidates uNet x t *ᵥ ξ) i =
      ξ 0 * deriv (deriv (fun y ↦ uNet y (t i))) (x i) +
        ξ 1 * (uNet (x i) (t i) * deriv (fun y ↦ uNet y (t i)) (x i)) := by
  rw [burgersEffectiveCandidates_def, ProbabilityTheory.designMatrixTwo_mulVec]

/-- Exact alignment between `burgersEffectiveCandidates *ᵥ ![ν, -1]` and
`TauCeti.PDE.viscousBurgersSpatialOp ν`. -/
theorem burgersEffectiveCandidates_mulVec_eq_spatialOp {Nf : ℕ} (ν : ℝ)
    (uNet : ℝ → ℝ → ℝ) (x t : Fin Nf → ℝ) (i : Fin Nf) :
    (burgersEffectiveCandidates uNet x t *ᵥ ![ν, -1]) i =
      TauCeti.PDE.viscousBurgersSpatialOp ν (fun y ↦ uNet y (t i)) (x i) := by
  rw [burgersEffectiveCandidates_mulVec, TauCeti.PDE.viscousBurgersSpatialOp_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Pointwise Burgers `unsupLoss` with `ξ = ![ν, -1]` equals the mean-squared
`TauCeti.PDE.viscousBurgersResidual ν uNet`. -/
theorem unsupLoss_burgersEffectiveCandidates_eq_sum_residual_sq {Nf : ℕ} (ν : ℝ)
    (uNet : ℝ → ℝ → ℝ) (x t : Fin Nf → ℝ) :
    unsupLoss uNet (fun v ↦ v ⬝ᵥ ![ν, -1]) (burgersEffectiveCandidates uNet x t) x t =
      (∑ i : Fin Nf, TauCeti.PDE.viscousBurgersResidual ν uNet (x i) (t i) ^ 2) / (Nf : ℝ) := by
  have hdef := unsupLoss_def uNet (fun v ↦ v ⬝ᵥ ![ν, -1])
    (burgersEffectiveCandidates uNet x t) x t
  rw [hdef]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdot : burgersEffectiveCandidates uNet x t i ⬝ᵥ ![ν, -1] =
      (burgersEffectiveCandidates uNet x t *ᵥ ![ν, -1]) i := rfl
  rw [hdot, burgersEffectiveCandidates_mulVec_eq_spatialOp, solverTimeDeriv_def,
    TauCeti.PDE.viscousBurgersSpatialOp_apply, TauCeti.PDE.viscousBurgersResidual_apply]
  ring_nf

/-- Any classical viscous Burgers solution on `Ω × I` has zero Burgers `unsupLoss` on grids in
`Ω × I`. -/
theorem unsupLoss_burgersEffectiveCandidates_eq_zero_of_isClassical {Nf : ℕ} {ν : ℝ}
    {uNet : ℝ → ℝ → ℝ} {Ω I : Set ℝ}
    (hu : TauCeti.PDE.IsClassicalViscousBurgersOn ν uNet Ω I) {x t : Fin Nf → ℝ}
    (hx : ∀ i : Fin Nf, x i ∈ Ω) (ht : ∀ i : Fin Nf, t i ∈ I) :
    unsupLoss uNet (fun v ↦ v ⬝ᵥ ![ν, -1]) (burgersEffectiveCandidates uNet x t) x t = 0 := by
  rw [unsupLoss_burgersEffectiveCandidates_eq_sum_residual_sq]
  have hsum : ∑ i : Fin Nf, TauCeti.PDE.viscousBurgersResidual ν uNet (x i) (t i) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [(hu.2 (x i) (hx i) (t i) (ht i)).2.2.2, sq_eq_zero_iff]
  rw [hsum, zero_div]

/-- Exact equivalence between linear-in-`ξ` `unsupLoss` and `ProbabilityTheory.olsObjective`
normalized by `Nf`. -/
theorem unsupLoss_linear_eq_olsObjective_div {Nf C : ℕ} (uNet : ℝ → ℝ → ℝ)
    (Phi_E : Matrix (Fin Nf) (Fin C) ℝ) (xDenoised tDenoised : Fin Nf → ℝ) (ξ : Fin C → ℝ) :
    unsupLoss uNet (fun v ↦ v ⬝ᵥ ξ) Phi_E xDenoised tDenoised =
      ProbabilityTheory.olsObjective Phi_E
        (fun i ↦ solverTimeDeriv uNet (xDenoised i) (tDenoised i)) ξ / (Nf : ℝ) := by
  have hdef := unsupLoss_def uNet (fun v ↦ v ⬝ᵥ ξ) Phi_E xDenoised tDenoised
  rw [hdef, ProbabilityTheory.olsObjective_def]; rfl

/-- Exact decomposition of linear-in-`ξ` `dpinnTotalLoss` into a `ξ`-independent supervised term
and scaled `ProbabilityTheory.olsObjective`. -/
theorem dpinnTotalLoss_linear_eq {Nf C : ℕ} (uNet : ℝ → ℝ → ℝ)
    (Phi_E : Matrix (Fin Nf) (Fin C) ℝ) (xDenoised tDenoised uDenoised : Fin Nf → ℝ)
    (ξ : Fin C → ℝ) :
    dpinnTotalLoss uNet (fun v ↦ v ⬝ᵥ ξ) Phi_E xDenoised tDenoised uDenoised =
      realSupLoss uNet xDenoised tDenoised uDenoised +
        ProbabilityTheory.olsObjective Phi_E
          (fun i ↦ solverTimeDeriv uNet (xDenoised i) (tDenoised i)) ξ / (Nf : ℝ) := by
  rw [dpinnTotalLoss_apply, unsupLoss_linear_eq_olsObjective_div]

private lemma isMinOn_dpinnTotalLoss_iff_isMinOn_ols {Nf C : ℕ} (hNf : 0 < Nf)
    (uNet : ℝ → ℝ → ℝ) (Phi_E : Matrix (Fin Nf) (Fin C) ℝ)
    (xDenoised tDenoised uDenoised : Fin Nf → ℝ) (ξ : Fin C → ℝ) :
    IsMinOn (fun η ↦ dpinnTotalLoss uNet (fun v ↦ v ⬝ᵥ η) Phi_E xDenoised tDenoised uDenoised)
        Set.univ ξ ↔
      IsMinOn (ProbabilityTheory.olsObjective Phi_E
        (fun i ↦ solverTimeDeriv uNet (xDenoised i) (tDenoised i))) Set.univ ξ := by
  have hNfpos : (0 : ℝ) < Nf := Nat.cast_pos.mpr hNf
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    dpinnTotalLoss_linear_eq]
  refine ⟨fun h η ↦ (div_le_div_iff_of_pos_right hNfpos).mp (by linarith [h η]),
    fun h η ↦ add_le_add_right (div_le_div_of_nonneg_right (h η) hNfpos.le) _⟩

/-- Normal-equation global optimality equivalence for `dpinnTotalLoss` when `0 < Nf`. -/
theorem isMinOn_dpinnTotalLoss_iff_normalEq {Nf C : ℕ} (hNf : 0 < Nf) (uNet : ℝ → ℝ → ℝ)
    (Phi_E : Matrix (Fin Nf) (Fin C) ℝ) (xDenoised tDenoised uDenoised : Fin Nf → ℝ)
    (ξ : Fin C → ℝ) :
    IsMinOn (fun η ↦ dpinnTotalLoss uNet (fun v ↦ v ⬝ᵥ η) Phi_E xDenoised tDenoised uDenoised)
        Set.univ ξ ↔
      ProbabilityTheory.gramMatrix Phi_E *ᵥ ξ =
        Phi_Eᵀ *ᵥ (fun i ↦ solverTimeDeriv uNet (xDenoised i) (tDenoised i)) := by
  rw [isMinOn_dpinnTotalLoss_iff_isMinOn_ols hNf]
  exact ProbabilityTheory.isMinOn_olsObjective_iff_normalEq Phi_E
    (fun i ↦ solverTimeDeriv uNet (xDenoised i) (tDenoised i)) ξ

/-- Under invertible Gram matrix (`IsUnit (gramMatrix Phi_E).det`), `multipleOlsEstimate`
achieves the global minimum of `dpinnTotalLoss`. -/
theorem dpinnTotalLoss_multipleOlsEstimate_le {Nf C : ℕ}
    (uNet : ℝ → ℝ → ℝ) (Phi_E : Matrix (Fin Nf) (Fin C) ℝ)
    (hunit : IsUnit (ProbabilityTheory.gramMatrix Phi_E).det)
    (xDenoised tDenoised uDenoised : Fin Nf → ℝ) (ξ : Fin C → ℝ) :
    dpinnTotalLoss uNet
        (fun v ↦ v ⬝ᵥ ProbabilityTheory.multipleOlsEstimate Phi_E
          (fun i ↦ solverTimeDeriv uNet (xDenoised i) (tDenoised i)))
        Phi_E xDenoised tDenoised uDenoised ≤
      dpinnTotalLoss uNet (fun v ↦ v ⬝ᵥ ξ) Phi_E xDenoised tDenoised uDenoised := by
  rw [dpinnTotalLoss_linear_eq, dpinnTotalLoss_linear_eq]
  have hmin := (ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit
    (fun i ↦ solverTimeDeriv uNet (xDenoised i) (tDenoised i))
    (ProbabilityTheory.multipleOlsEstimate Phi_E
      (fun i ↦ solverTimeDeriv uNet (xDenoised i) (tDenoised i)))).mpr rfl
  exact add_le_add_right
    (div_le_div_of_nonneg_right (hmin (Set.mem_univ ξ)) (Nat.cast_nonneg Nf)) _

/-- Real OLS global optimality and strict uniqueness: for `0 < Nf` and full column rank
(`IsUnit (gramMatrix Phi_E).det`), `ξ` minimizes `dpinnTotalLoss` over all `ξ : Fin C → ℝ` iff
`ξ = ProbabilityTheory.multipleOlsEstimate Phi_E u_t`. -/
theorem isMinOn_dpinnTotalLoss_iff_eq_multipleOlsEstimate {Nf C : ℕ} (hNf : 0 < Nf)
    (uNet : ℝ → ℝ → ℝ) (Phi_E : Matrix (Fin Nf) (Fin C) ℝ)
    (hunit : IsUnit (ProbabilityTheory.gramMatrix Phi_E).det)
    (xDenoised tDenoised uDenoised : Fin Nf → ℝ) (ξ : Fin C → ℝ) :
    IsMinOn (fun η ↦ dpinnTotalLoss uNet (fun v ↦ v ⬝ᵥ η) Phi_E xDenoised tDenoised uDenoised)
        Set.univ ξ ↔
      ξ = ProbabilityTheory.multipleOlsEstimate Phi_E
        (fun i ↦ solverTimeDeriv uNet (xDenoised i) (tDenoised i)) := by
  rw [isMinOn_dpinnTotalLoss_iff_isMinOn_ols hNf]
  exact ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit
    (fun i ↦ solverTimeDeriv uNet (xDenoised i) (tDenoised i)) ξ

/-- Degeneracy guard for `Nf = 0`: on an empty collocation grid, every `ξ` vacuously minimizes
`dpinnTotalLoss`. -/
theorem isMinOn_dpinnTotalLoss_zero_nf {C : ℕ} (uNet : ℝ → ℝ → ℝ)
    (Phi_E : Matrix (Fin 0) (Fin C) ℝ) (xDenoised tDenoised uDenoised : Fin 0 → ℝ)
    (ξ : Fin C → ℝ) :
    IsMinOn (fun η ↦ dpinnTotalLoss uNet (fun v ↦ v ⬝ᵥ η) Phi_E xDenoised tDenoised uDenoised)
      Set.univ ξ := fun _ _ ↦ by
  change dpinnTotalLoss _ _ _ _ _ _ ≤ dpinnTotalLoss _ _ _ _ _ _
  rw [dpinnTotalLoss_zero_nf, dpinnTotalLoss_zero_nf]

end RealDpinnLossAndOLS

/-! ### 3. Complex dPINNs Total Loss and Algorithm 2 Complex OLS Optimality -/

section ComplexDpinnLossAndOLS

/-- Total complex denoising PINNs objective `L_sup^{D~}(θ) + L_unsup^{D~'}(θ, N_ξ)`. -/
noncomputable def complexDpinnTotalLoss {Nf C : ℕ} (uNet : ℝ → ℝ → ℂ) (N_xi : (Fin C → ℂ) → ℂ)
    (Phi_E : Matrix (Fin Nf) (Fin C) ℂ) (xDenoised tDenoised : Fin Nf → ℝ)
    (uDenoised : Fin Nf → ℂ) : ℝ :=
  complexReImSupLoss uNet xDenoised tDenoised uDenoised +
    complexUnsupLoss uNet N_xi Phi_E xDenoised tDenoised

lemma complexDpinnTotalLoss_def {Nf C : ℕ} (uNet : ℝ → ℝ → ℂ) (N_xi : (Fin C → ℂ) → ℂ)
    (Phi_E : Matrix (Fin Nf) (Fin C) ℂ) (xDenoised tDenoised : Fin Nf → ℝ)
    (uDenoised : Fin Nf → ℂ) :
    complexDpinnTotalLoss uNet N_xi Phi_E xDenoised tDenoised uDenoised =
      complexReImSupLoss uNet xDenoised tDenoised uDenoised +
        complexUnsupLoss uNet N_xi Phi_E xDenoised tDenoised := by rfl

@[simp, grind =]
lemma complexDpinnTotalLoss_apply {Nf C : ℕ} (uNet : ℝ → ℝ → ℂ) (N_xi : (Fin C → ℂ) → ℂ)
    (Phi_E : Matrix (Fin Nf) (Fin C) ℂ) (xDenoised tDenoised : Fin Nf → ℝ)
    (uDenoised : Fin Nf → ℂ) :
    complexDpinnTotalLoss uNet N_xi Phi_E xDenoised tDenoised uDenoised =
      complexReImSupLoss uNet xDenoised tDenoised uDenoised +
        complexUnsupLoss uNet N_xi Phi_E xDenoised tDenoised := by rfl

/-- `complexDpinnTotalLoss` is always nonnegative. -/
theorem complexDpinnTotalLoss_nonneg {Nf C : ℕ} (uNet : ℝ → ℝ → ℂ) (N_xi : (Fin C → ℂ) → ℂ)
    (Phi_E : Matrix (Fin Nf) (Fin C) ℂ) (xDenoised tDenoised : Fin Nf → ℝ)
    (uDenoised : Fin Nf → ℂ) :
    0 ≤ complexDpinnTotalLoss uNet N_xi Phi_E xDenoised tDenoised uDenoised := by
  rw [complexDpinnTotalLoss_apply]
  exact add_nonneg (complexReImSupLoss_nonneg uNet xDenoised tDenoised uDenoised)
    (complexUnsupLoss_nonneg uNet N_xi Phi_E xDenoised tDenoised)

/-- Empty-grid guard: when `Nf = 0`, `complexDpinnTotalLoss` totalizes to `0`. -/
theorem complexDpinnTotalLoss_zero_nf {C : ℕ} (uNet : ℝ → ℝ → ℂ) (N_xi : (Fin C → ℂ) → ℂ)
    (Phi_E : Matrix (Fin 0) (Fin C) ℂ) (xDenoised tDenoised : Fin 0 → ℝ)
    (uDenoised : Fin 0 → ℂ) :
    complexDpinnTotalLoss uNet N_xi Phi_E xDenoised tDenoised uDenoised = 0 := by
  rw [complexDpinnTotalLoss_apply, complexReImSupLoss_zero_nf,
    complexUnsupLoss_zero_n uNet N_xi Phi_E, add_zero]

/-- Exact vanishing characterization of `complexDpinnTotalLoss` on nonempty collocation grids
(`0 < Nf`). -/
theorem complexDpinnTotalLoss_eq_zero_iff {Nf C : ℕ} (hNf : 0 < Nf) (uNet : ℝ → ℝ → ℂ)
    (N_xi : (Fin C → ℂ) → ℂ) (Phi_E : Matrix (Fin Nf) (Fin C) ℂ)
    (xDenoised tDenoised : Fin Nf → ℝ) (uDenoised : Fin Nf → ℂ) :
    complexDpinnTotalLoss uNet N_xi Phi_E xDenoised tDenoised uDenoised = 0 ↔
      (∀ i : Fin Nf, uNet (xDenoised i) (tDenoised i) = uDenoised i) ∧
        (∀ i : Fin Nf, complexSolverTimeDeriv uNet (xDenoised i) (tDenoised i) =
          N_xi (Phi_E i)) := by
  rw [complexDpinnTotalLoss_apply,
    add_eq_zero_iff_of_nonneg (complexReImSupLoss_nonneg uNet xDenoised tDenoised uDenoised)
      (complexUnsupLoss_nonneg uNet N_xi Phi_E xDenoised tDenoised),
    complexReImSupLoss_eq_zero_iff hNf]
  exact and_congr_right fun _ ↦
    complexUnsupLoss_eq_zero_iff hNf uNet N_xi Phi_E xDenoised tDenoised

/-- Exact equivalence between linear-in-`ξ` `complexUnsupLoss` and
`ProbabilityTheory.complexOlsObjective` normalized by `Nf`. -/
theorem complexUnsupLoss_linear_eq_complexOlsObjective_div {Nf C : ℕ} (uNet : ℝ → ℝ → ℂ)
    (Phi_E : Matrix (Fin Nf) (Fin C) ℂ) (xDenoised tDenoised : Fin Nf → ℝ) (ξ : Fin C → ℂ) :
    complexUnsupLoss uNet (fun v ↦ v ⬝ᵥ ξ) Phi_E xDenoised tDenoised =
      ProbabilityTheory.complexOlsObjective Phi_E
        (fun i ↦ complexSolverTimeDeriv uNet (xDenoised i) (tDenoised i)) ξ / (Nf : ℝ) := by
  have hdef := complexUnsupLoss_def uNet (fun v ↦ v ⬝ᵥ ξ) Phi_E xDenoised tDenoised
  rw [hdef, ProbabilityTheory.complexOlsObjective_def]; rfl

/-- Exact decomposition of linear-in-`ξ` `complexDpinnTotalLoss` into a `ξ`-independent supervised
term and scaled `ProbabilityTheory.complexOlsObjective`. -/
theorem complexDpinnTotalLoss_linear_eq {Nf C : ℕ} (uNet : ℝ → ℝ → ℂ)
    (Phi_E : Matrix (Fin Nf) (Fin C) ℂ) (xDenoised tDenoised : Fin Nf → ℝ)
    (uDenoised : Fin Nf → ℂ) (ξ : Fin C → ℂ) :
    complexDpinnTotalLoss uNet (fun v ↦ v ⬝ᵥ ξ) Phi_E xDenoised tDenoised uDenoised =
      complexReImSupLoss uNet xDenoised tDenoised uDenoised +
        ProbabilityTheory.complexOlsObjective Phi_E
          (fun i ↦ complexSolverTimeDeriv uNet (xDenoised i) (tDenoised i)) ξ / (Nf : ℝ) := by
  rw [complexDpinnTotalLoss_apply, complexUnsupLoss_linear_eq_complexOlsObjective_div]

private lemma isMinOn_complexDpinnTotalLoss_iff_isMinOn_ols {Nf C : ℕ} (hNf : 0 < Nf)
    (uNet : ℝ → ℝ → ℂ) (Phi_E : Matrix (Fin Nf) (Fin C) ℂ)
    (xDenoised tDenoised : Fin Nf → ℝ) (uDenoised : Fin Nf → ℂ) (ξ : Fin C → ℂ) :
    IsMinOn
        (fun η ↦ complexDpinnTotalLoss uNet (fun v ↦ v ⬝ᵥ η) Phi_E xDenoised tDenoised uDenoised)
        Set.univ ξ ↔
      IsMinOn (ProbabilityTheory.complexOlsObjective Phi_E
        (fun i ↦ complexSolverTimeDeriv uNet (xDenoised i) (tDenoised i))) Set.univ ξ := by
  have hNfpos : (0 : ℝ) < Nf := Nat.cast_pos.mpr hNf
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    complexDpinnTotalLoss_linear_eq]
  refine ⟨fun h η ↦ (div_le_div_iff_of_pos_right hNfpos).mp (by linarith [h η]),
    fun h η ↦ add_le_add_right (div_le_div_of_nonneg_right (h η) hNfpos.le) _⟩

/-- Complex normal-equation global optimality equivalence for `complexDpinnTotalLoss` when
`0 < Nf`. -/
theorem isMinOn_complexDpinnTotalLoss_iff_normalEq {Nf C : ℕ} (hNf : 0 < Nf) (uNet : ℝ → ℝ → ℂ)
    (Phi_E : Matrix (Fin Nf) (Fin C) ℂ) (xDenoised tDenoised : Fin Nf → ℝ)
    (uDenoised : Fin Nf → ℂ) (ξ : Fin C → ℂ) :
    IsMinOn
        (fun η ↦ complexDpinnTotalLoss uNet (fun v ↦ v ⬝ᵥ η) Phi_E xDenoised tDenoised uDenoised)
        Set.univ ξ ↔
      ProbabilityTheory.complexGramMatrix Phi_E *ᵥ ξ =
        Phi_Eᴴ *ᵥ (fun i ↦ complexSolverTimeDeriv uNet (xDenoised i) (tDenoised i)) := by
  rw [isMinOn_complexDpinnTotalLoss_iff_isMinOn_ols hNf]
  exact ProbabilityTheory.isMinOn_complexOlsObjective_iff_normalEq Phi_E
    (fun i ↦ complexSolverTimeDeriv uNet (xDenoised i) (tDenoised i)) ξ

/-- Complex OLS global optimality and strict uniqueness: for `0 < Nf` and full column rank
(`IsUnit (complexGramMatrix Phi_E).det`), `ξ` minimizes `complexDpinnTotalLoss` over all
`ξ : Fin C → ℂ` iff `ξ = ProbabilityTheory.complexOlsEstimate Phi_E u_t`. -/
theorem isMinOn_complexDpinnTotalLoss_iff_eq_complexOlsEstimate {Nf C : ℕ} (hNf : 0 < Nf)
    (uNet : ℝ → ℝ → ℂ) (Phi_E : Matrix (Fin Nf) (Fin C) ℂ)
    (hunit : IsUnit (ProbabilityTheory.complexGramMatrix Phi_E).det)
    (xDenoised tDenoised : Fin Nf → ℝ) (uDenoised : Fin Nf → ℂ) (ξ : Fin C → ℂ) :
    IsMinOn
        (fun η ↦ complexDpinnTotalLoss uNet (fun v ↦ v ⬝ᵥ η) Phi_E xDenoised tDenoised uDenoised)
        Set.univ ξ ↔
      ξ = ProbabilityTheory.complexOlsEstimate Phi_E
        (fun i ↦ complexSolverTimeDeriv uNet (xDenoised i) (tDenoised i)) := by
  rw [isMinOn_complexDpinnTotalLoss_iff_isMinOn_ols hNf]
  exact ProbabilityTheory.isMinOn_complexOlsObjective_iff_eq_complexOlsEstimate hunit
    (fun i ↦ complexSolverTimeDeriv uNet (xDenoised i) (tDenoised i)) ξ

/-- Degeneracy guard for `Nf = 0`: on an empty collocation grid, every `ξ` vacuously minimizes
`complexDpinnTotalLoss`. -/
theorem isMinOn_complexDpinnTotalLoss_zero_nf {C : ℕ} (uNet : ℝ → ℝ → ℂ)
    (Phi_E : Matrix (Fin 0) (Fin C) ℂ) (xDenoised tDenoised : Fin 0 → ℝ)
    (uDenoised : Fin 0 → ℂ) (ξ : Fin C → ℂ) :
    IsMinOn
      (fun η ↦ complexDpinnTotalLoss uNet (fun v ↦ v ⬝ᵥ η) Phi_E xDenoised tDenoised uDenoised)
      Set.univ ξ := fun _ _ ↦ by
  change complexDpinnTotalLoss _ _ _ _ _ _ ≤ complexDpinnTotalLoss _ _ _ _ _ _
  rw [complexDpinnTotalLoss_zero_nf, complexDpinnTotalLoss_zero_nf]

end ComplexDpinnLossAndOLS

/-! ### 4. Non-Vacuity Intended-Domain Witnesses -/

section Witnesses

private lemma woodBurgers_timeZero_eq (ν y : ℝ) :
    TauCeti.PDE.woodBurgersSol 2 ν y 0 =
      2 * ν * Real.pi * Real.sin (Real.pi * y) / (2 + Real.cos (Real.pi * y)) := by
  rw [TauCeti.PDE.woodBurgersSol_eq, TauCeti.PDE.woodHeatPotential_apply]; simp [mul_assoc]

private lemma woodBurgers_den_pos (y : ℝ) : 0 < 2 + Real.cos (Real.pi * y) := by
  linarith [Real.neg_one_le_cos (Real.pi * y)]

private lemma woodBurgers_timeZero_hasDerivAt (ν y : ℝ) :
    HasDerivAt (fun z ↦ TauCeti.PDE.woodBurgersSol 2 ν z 0)
      (2 * ν * Real.pi ^ 2 * (2 * Real.cos (Real.pi * y) + 1) /
        (2 + Real.cos (Real.pi * y)) ^ 2) y := by
  have hfun : (fun z ↦ TauCeti.PDE.woodBurgersSol 2 ν z 0) =
      fun z ↦ (2 * ν * Real.pi * Real.sin (Real.pi * z)) / (2 + Real.cos (Real.pi * z)) :=
    funext (woodBurgers_timeZero_eq ν)
  rw [hfun]
  have hlin : HasDerivAt (fun z : ℝ ↦ Real.pi * z) Real.pi y := by
    simpa using (hasDerivAt_id y).const_mul Real.pi
  have hnum : HasDerivAt (fun z ↦ 2 * ν * Real.pi * Real.sin (Real.pi * z))
      (2 * ν * Real.pi ^ 2 * Real.cos (Real.pi * y)) y :=
    (((Real.hasDerivAt_sin (Real.pi * y)).comp y hlin).const_mul (2 * ν * Real.pi)).congr_deriv
      (by ring)
  have hden : HasDerivAt (fun z ↦ 2 + Real.cos (Real.pi * z))
      (-Real.pi * Real.sin (Real.pi * y)) y :=
    (((Real.hasDerivAt_cos (Real.pi * y)).comp y hlin).const_add 2).congr_deriv (by ring)
  refine (hnum.div hden (woodBurgers_den_pos y).ne').congr_deriv ?_
  have hnum_eq : 2 * ν * Real.pi ^ 2 * Real.cos (Real.pi * y) * (2 + Real.cos (Real.pi * y)) -
      2 * ν * Real.pi * Real.sin (Real.pi * y) * (-Real.pi * Real.sin (Real.pi * y)) =
      2 * ν * Real.pi ^ 2 * (2 * Real.cos (Real.pi * y) + 1) := by
    linear_combination (2 * ν * Real.pi ^ 2) * Real.cos_sq_add_sin_sq (Real.pi * y)
  rw [hnum_eq]

private lemma woodBurgers_timeZero_hasDerivAt_second (ν y : ℝ) :
    HasDerivAt (deriv (fun z ↦ TauCeti.PDE.woodBurgersSol 2 ν z 0))
      (4 * ν * Real.pi ^ 3 * Real.sin (Real.pi * y) * (Real.cos (Real.pi * y) - 1) /
        (2 + Real.cos (Real.pi * y)) ^ 3) y := by
  have hfun : deriv (fun z ↦ TauCeti.PDE.woodBurgersSol 2 ν z 0) =
      fun z ↦ 2 * ν * Real.pi ^ 2 * (2 * Real.cos (Real.pi * z) + 1) /
        (2 + Real.cos (Real.pi * z)) ^ 2 :=
    funext fun z ↦ (woodBurgers_timeZero_hasDerivAt ν z).deriv
  rw [hfun]
  have hlin : HasDerivAt (fun z : ℝ ↦ Real.pi * z) Real.pi y := by
    simpa using (hasDerivAt_id y).const_mul Real.pi
  have hcos_d : HasDerivAt (fun z ↦ 2 + Real.cos (Real.pi * z))
      (-Real.pi * Real.sin (Real.pi * y)) y :=
    (((Real.hasDerivAt_cos (Real.pi * y)).comp y hlin).const_add 2).congr_deriv (by ring)
  have hnum : HasDerivAt (fun z ↦ 2 * ν * Real.pi ^ 2 * (2 * Real.cos (Real.pi * z) + 1))
      (-4 * ν * Real.pi ^ 3 * Real.sin (Real.pi * y)) y :=
    (((((Real.hasDerivAt_cos (Real.pi * y)).comp y hlin).const_mul 2).add_const 1).const_mul
      (2 * ν * Real.pi ^ 2)).congr_deriv (by ring)
  have hden : HasDerivAt (fun z ↦ (2 + Real.cos (Real.pi * z)) ^ 2)
      (2 * (2 + Real.cos (Real.pi * y)) * (-Real.pi * Real.sin (Real.pi * y))) y := by
    simpa using hcos_d.fun_pow 2
  refine (hnum.div hden (pow_ne_zero 2 (woodBurgers_den_pos y).ne')).congr_deriv ?_
  have hne : 2 + Real.cos (Real.pi * y) ≠ 0 := (woodBurgers_den_pos y).ne'
  field_simp [hne]; ring

/-- Concrete Cole–Hopf Burgers joint witness (`TauCeti.PDE.woodBurgersSol 2 burgersNu`) on
`(1 / 2, 0)` and `(2 / 3, 0)` in `[-1, 1] × [0, 1]`: `Phi_E` has full column rank,
`multipleOlsEstimate Phi_E u_t = ![burgersNu, -1]`, `dpinnTotalLoss = 0`, and `![burgersNu, -1]`
is the unique global minimizer of `dpinnTotalLoss`. -/
theorem exists_nontrivial_woodBurgers_alg2_witness :
    ∃ (x t uObs : Fin 2 → ℝ),
      (∀ i : Fin 2, x i ∈ Set.Icc (-1) 1 ∧ t i ∈ Set.Icc 0 1) ∧
      (∃ i j : Fin 2, uObs i ≠ uObs j) ∧
      let u := TauCeti.PDE.woodBurgersSol 2 burgersNu
      let Phi_E := burgersEffectiveCandidates u x t
      let u_t := fun i : Fin 2 ↦ solverTimeDeriv u (x i) (t i)
      let ξStar : Fin 2 → ℝ := ![burgersNu, -1]
      IsCanonicalBurgersSolution u ∧
      IsUnit (ProbabilityTheory.gramMatrix Phi_E).det ∧
      ProbabilityTheory.multipleOlsEstimate Phi_E u_t = ξStar ∧
      dpinnTotalLoss u (fun v ↦ v ⬝ᵥ ξStar) Phi_E x t uObs = 0 ∧
      ∀ ξ : Fin 2 → ℝ,
        IsMinOn (fun η ↦ dpinnTotalLoss u (fun v ↦ v ⬝ᵥ η) Phi_E x t uObs) Set.univ ξ ↔
          ξ = ξStar := by
  let x : Fin 2 → ℝ := ![1 / 2, 2 / 3]
  let t : Fin 2 → ℝ := ![0, 0]
  let u := TauCeti.PDE.woodBurgersSol 2 burgersNu
  let uObs : Fin 2 → ℝ := fun i ↦ u (x i) (t i)
  let Phi_E := burgersEffectiveCandidates u x t
  let u_t : Fin 2 → ℝ := fun i ↦ solverTimeDeriv u (x i) (t i)
  let ξStar : Fin 2 → ℝ := ![burgersNu, -1]
  have hpts : ∀ i : Fin 2, x i ∈ Set.Icc (-1) 1 ∧ t i ∈ Set.Icc 0 1 := fun i ↦ by
    fin_cases i <;> simp [x, t] <;> norm_num
  have hpi23_cos : Real.cos (Real.pi * (2 / 3 : ℝ)) = -(1 / 2) := by
    rw [show Real.pi * (2 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hpi23_sin : Real.sin (Real.pi * (2 / 3 : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * (2 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hu0 : uObs 0 = burgersNu * Real.pi := by
    change TauCeti.PDE.woodBurgersSol 2 burgersNu (1 / 2) 0 = burgersNu * Real.pi
    rw [woodBurgers_timeZero_eq, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hu1 : uObs 1 = 2 * Real.sqrt 3 / 3 * (burgersNu * Real.pi) := by
    change TauCeti.PDE.woodBurgersSol 2 burgersNu (2 / 3) 0 =
      2 * Real.sqrt 3 / 3 * (burgersNu * Real.pi)
    rw [woodBurgers_timeZero_eq, hpi23_sin, hpi23_cos]; ring
  have hobs_ne : ∃ i j : Fin 2, uObs i ≠ uObs j := by
    refine ⟨0, 1, ?_⟩; rw [hu0, hu1]
    have hnu_pi : 0 < burgersNu * Real.pi := mul_pos burgersNu_pos Real.pi_pos
    have hsqrt3 : 3 / 2 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    intro heq; nlinarith
  have hPhi01 : Phi_E 0 1 ≠ 0 := by
    change u (1 / 2) 0 * deriv (fun y ↦ u y 0) (1 / 2) ≠ 0
    have hd := (woodBurgers_timeZero_hasDerivAt burgersNu (1 / 2)).deriv
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two] at hd
    rw [show u (1 / 2) 0 = burgersNu * Real.pi from hu0,
      show deriv (fun y ↦ u y 0) (1 / 2) = burgersNu * Real.pi ^ 2 / 2 by rw [hd]; ring]
    have hnu := burgersNu_pos; have hpi := Real.pi_pos; positivity
  have hPhi11 : Phi_E 1 1 = 0 := by
    change u (2 / 3) 0 * deriv (fun y ↦ u y 0) (2 / 3) = 0
    have hd := (woodBurgers_timeZero_hasDerivAt burgersNu (2 / 3)).deriv
    rw [hpi23_cos] at hd
    rw [show deriv (fun y ↦ u y 0) (2 / 3) = 0 by rw [hd]; ring, mul_zero]
  have hPhi10 : Phi_E 1 0 ≠ 0 := by
    change deriv (deriv (fun y ↦ u y 0)) (2 / 3) ≠ 0
    rw [(woodBurgers_timeZero_hasDerivAt_second burgersNu (2 / 3)).deriv, hpi23_sin, hpi23_cos]
    have hnu := burgersNu_pos; have hpi := Real.pi_pos
    have hsq3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (div_ne_zero hsq3 (by norm_num)))
      (by norm_num)) (by norm_num)
  have hinj : Function.Injective Phi_E.mulVec := by
    intro v w hvw
    have hdiff : Phi_E *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    have hrow1 : (Phi_E *ᵥ (v - w)) 1 = 0 := congrFun hdiff 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hPhi11, zero_mul, add_zero, mul_eq_zero]
      at hrow1
    have hc0 : (v - w) 0 = 0 := hrow1.resolve_left hPhi10
    have hrow0 : (Phi_E *ᵥ (v - w)) 0 = 0 := congrFun hdiff 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc0, mul_zero, zero_add, mul_eq_zero]
      at hrow0
    have hc1 : (v - w) 1 = 0 := hrow0.resolve_left hPhi01
    ext k; fin_cases k
    · exact sub_eq_zero.mp hc0
    · exact sub_eq_zero.mp hc1
  have hunit : IsUnit (ProbabilityTheory.gramMatrix Phi_E).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective Phi_E).mpr hinj
  have hcan : IsCanonicalBurgersSolution u := isCanonicalBurgersSolution_woodBurgersSol
  have hut_eq : u_t = Phi_E *ᵥ ξStar := by
    ext i
    have hsol := hcan.2 (x i) (hpts i).1 (t i) (hpts i).2
    rw [TauCeti.PDE.viscousBurgersResidual_eq_zero_iff] at hsol
    change solverTimeDeriv u (x i) (t i) = (Phi_E *ᵥ ![burgersNu, -1]) i
    rw [solverTimeDeriv_def, burgersEffectiveCandidates_mulVec_eq_spatialOp]
    exact hsol.2.2.2
  have hols : ProbabilityTheory.multipleOlsEstimate Phi_E u_t = ξStar := by
    rw [hut_eq]; exact ProbabilityTheory.multipleOlsEstimate_mulVec hunit ξStar
  have hloss0 : dpinnTotalLoss u (fun v ↦ v ⬝ᵥ ξStar) Phi_E x t uObs = 0 := by
    rw [dpinnTotalLoss_apply, (realSupLoss_eq_zero_iff (by norm_num) u x t uObs).mpr fun _ ↦ rfl,
      unsupLoss_burgersEffectiveCandidates_eq_zero_of_isClassical hcan (fun i ↦ (hpts i).1)
        (fun i ↦ (hpts i).2),
      add_zero]
  refine ⟨x, t, uObs, hpts, hobs_ne, hcan, hunit, hols, hloss0, fun ξ ↦ ?_⟩
  rw [isMinOn_dpinnTotalLoss_iff_eq_multipleOlsEstimate (by norm_num) u Phi_E hunit x t uObs ξ,
    hols]

/-- Concrete complex QHO joint witness (`qhoEigenstate 0`) on `(0, 0)` and `(1, 0)` in
`[-7.5, 7.5] × [0, 4]`: `Phi_E = [u_{xx}, x^2 u]` is diagonal with full column rank,
`complexOlsEstimate Phi_E u_t = ![Complex.I / 2, -Complex.I / 2]`, `complexDpinnTotalLoss = 0`,
and `![Complex.I / 2, -Complex.I / 2]` is the unique global minimizer. -/
theorem exists_nontrivial_qho_complex_alg2_witness :
    ∃ (x t : Fin 2 → ℝ) (uObs : Fin 2 → ℂ),
      (∀ i : Fin 2, x i ∈ Set.Icc (-7.5) 7.5 ∧ t i ∈ Set.Icc 0 4) ∧
      (∃ i j : Fin 2, uObs i ≠ uObs j) ∧
      let u := qhoEigenstate 0
      let Phi_E : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun i j ↦ if j = 0 then iteratedDeriv 2 (fun y ↦ u y (t i)) (x i)
          else ((x i ^ 2 : ℝ) : ℂ) * u (x i) (t i)
      let u_t : Fin 2 → ℂ := fun i ↦ complexSolverTimeDeriv u (x i) (t i)
      let ξStar : Fin 2 → ℂ := ![Complex.I / 2, -Complex.I / 2]
      IsCanonicalQHOSolution u ∧
      IsUnit (ProbabilityTheory.complexGramMatrix Phi_E).det ∧
      ProbabilityTheory.complexOlsEstimate Phi_E u_t = ξStar ∧
      complexDpinnTotalLoss u (fun v ↦ v ⬝ᵥ ξStar) Phi_E x t uObs = 0 ∧
      ∀ ξ : Fin 2 → ℂ,
        IsMinOn (fun η ↦ complexDpinnTotalLoss u (fun v ↦ v ⬝ᵥ η) Phi_E x t uObs) Set.univ ξ ↔
          ξ = ξStar := by
  let x : Fin 2 → ℝ := ![0, 1]
  let t : Fin 2 → ℝ := ![0, 0]
  let u := qhoEigenstate 0
  let uObs : Fin 2 → ℂ := fun i ↦ u (x i) (t i)
  let Phi_E : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if j = 0 then iteratedDeriv 2 (fun y ↦ u y (t i)) (x i)
      else ((x i ^ 2 : ℝ) : ℂ) * u (x i) (t i)
  let u_t : Fin 2 → ℂ := fun i ↦ complexSolverTimeDeriv u (x i) (t i)
  let ξStar : Fin 2 → ℂ := ![Complex.I / 2, -Complex.I / 2]
  have hpts : ∀ i : Fin 2, x i ∈ Set.Icc (-7.5) 7.5 ∧ t i ∈ Set.Icc 0 4 := fun i ↦ by
    fin_cases i <;> simp [x, t] <;> norm_num
  have hψ0_eq (y : ℝ) : Real.harmonicOscillatorEigenfun 1 0 y =
      (Real.sqrt Real.pi) ^ (-1 / 2 : ℝ) * Real.exp (-(y ^ 2 / 2)) := by
    rw [Real.harmonicOscillatorEigenfun_eq_physicistsHermite (by norm_num : (0 : ℝ) < 1) 0 y]
    simp [PaperLib.Polynomial.physicistsHermite_zero]
  have hψ0_pos (y : ℝ) : 0 < Real.harmonicOscillatorEigenfun 1 0 y := by
    rw [hψ0_eq y]
    exact mul_pos (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr Real.pi_pos) _) (Real.exp_pos _)
  have hu_t0 (y : ℝ) : u y 0 = (Real.harmonicOscillatorEigenfun 1 0 y : ℂ) := by
    dsimp only [u]; rw [qhoEigenstate_apply]; simp
  have hobs_ne : ∃ i j : Fin 2, uObs i ≠ uObs j := by
    refine ⟨0, 1, ?_⟩
    change u 0 0 ≠ u 1 0
    rw [hu_t0 0, hu_t0 1]
    intro heq
    have hre : Real.harmonicOscillatorEigenfun 1 0 0 = Real.harmonicOscillatorEigenfun 1 0 1 := by
      exact_mod_cast heq
    rw [hψ0_eq 0, hψ0_eq 1] at hre
    have hcpos : 0 < (Real.sqrt Real.pi) ^ (-1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (Real.sqrt_pos.mpr Real.pi_pos) _
    have hexp : Real.exp (-(1 ^ 2 / 2 : ℝ)) < Real.exp (-(0 ^ 2 / 2 : ℝ)) :=
      Real.exp_lt_exp.mpr (by norm_num)
    nlinarith
  have hd2_t0 (y : ℝ) : iteratedDeriv 2 (fun z ↦ u z 0) y =
      (((y ^ 2 - 1) * Real.harmonicOscillatorEigenfun 1 0 y : ℝ) : ℂ) := by
    have hfun : (fun z ↦ u z 0) = fun z ↦ (Real.harmonicOscillatorEigenfun 1 0 z : ℂ) :=
      funext hu_t0
    rw [hfun]
    have hcd : ContDiff ℝ 2 (fun z ↦ (Real.harmonicOscillatorEigenfun 1 0 z : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        ((Real.contDiff_harmonicOscillatorEigenfun 1 0).of_le (by simp))
    rw [iteratedDeriv_complex_eq_re_add_im_mul_I_of_contDiff hcd y]
    simp only [Complex.ofReal_re, Complex.ofReal_im, iteratedDeriv_succ, iteratedDeriv_zero]
    have h0 : deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) y = 0 := by simp
    rw [h0, Complex.ofReal_zero, zero_mul, add_zero]
    have hode := Real.harmonicOscillatorEigenfun_ode (by norm_num : (0 : ℝ) < 1) 0 y
    rw [Real.harmonicOscillatorEigenvalue_one_left] at hode
    exact_mod_cast show deriv (deriv (Real.harmonicOscillatorEigenfun 1 0)) y =
        (y ^ 2 - 1) * Real.harmonicOscillatorEigenfun 1 0 y by push_cast at hode; linarith
  have hPhi00 : Phi_E 0 0 ≠ 0 := by
    dsimp only [Phi_E, x, t]
    simp only [Matrix.of_apply, ↓reduceIte, Matrix.cons_val_zero]
    rw [hd2_t0 0]
    exact_mod_cast (by linarith [hψ0_pos 0] :
      ((0 : ℝ) ^ 2 - 1) * Real.harmonicOscillatorEigenfun 1 0 0 ≠ 0)
  have hPhi01 : Phi_E 0 1 = 0 := by
    dsimp only [Phi_E, x, t]
    simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero]
    norm_num
  have hPhi10 : Phi_E 1 0 = 0 := by
    dsimp only [Phi_E, x, t]
    simp only [Matrix.of_apply, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hd2_t0 1]; norm_num
  have hPhi11 : Phi_E 1 1 ≠ 0 := by
    dsimp only [Phi_E, x, t]
    simp only [Matrix.of_apply, one_ne_zero, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hu_t0 1]
    simp only [one_pow, Complex.ofReal_one, one_mul]
    exact_mod_cast (hψ0_pos 1).ne'
  have hinj : Function.Injective Phi_E.mulVec := by
    intro v w hvw
    have hdiff : Phi_E *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    have hrow0 : (Phi_E *ᵥ (v - w)) 0 = 0 := congrFun hdiff 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hPhi01, zero_mul, add_zero, mul_eq_zero]
      at hrow0
    have hc0 : (v - w) 0 = 0 := hrow0.resolve_left hPhi00
    have hrow1 : (Phi_E *ᵥ (v - w)) 1 = 0 := congrFun hdiff 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hPhi10, zero_mul, zero_add, mul_eq_zero]
      at hrow1
    have hc1 : (v - w) 1 = 0 := hrow1.resolve_left hPhi11
    ext k; fin_cases k
    · exact sub_eq_zero.mp hc0
    · exact sub_eq_zero.mp hc1
  have hunit : IsUnit (ProbabilityTheory.complexGramMatrix Phi_E).det :=
    (ProbabilityTheory.isUnit_det_complexGramMatrix_iff_injective Phi_E).mpr hinj
  have hcan : IsCanonicalQHOSolution u := isCanonicalQHOSolution_qhoEigenstate 0
  have hut_eq : u_t = Phi_E *ᵥ ξStar := by
    have hdyn := isCanonicalQHOSolution_satisfiesComplexDynamicalForm hcan
    ext i
    have hsol := (hdyn (x i) (by rw [canonicalSpatialDomain_qho]; exact (hpts i).1)
      (t i) (by rw [canonicalTimeDomain_qho]; exact (hpts i).2)).2
    change complexSolverTimeDeriv u (x i) (t i) = (Phi_E *ᵥ ξStar) i
    rw [complexSolverTimeDeriv_def, hsol, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    dsimp only [Phi_E, ξStar]
    simp only [Matrix.of_apply, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hols : ProbabilityTheory.complexOlsEstimate Phi_E u_t = ξStar := by
    rw [hut_eq]; exact ProbabilityTheory.complexOlsEstimate_mulVec hunit ξStar
  have hloss0 : complexDpinnTotalLoss u (fun v ↦ v ⬝ᵥ ξStar) Phi_E x t uObs = 0 := by
    rw [complexDpinnTotalLoss_apply,
      (complexReImSupLoss_eq_zero_iff (by norm_num) u x t uObs).mpr fun _ ↦ rfl,
      (complexUnsupLoss_eq_zero_iff (by norm_num) u (fun v ↦ v ⬝ᵥ ξStar) Phi_E x t).mpr
        (fun i ↦ congrFun hut_eq i),
      add_zero]
  refine ⟨x, t, uObs, hpts, hobs_ne, hcan, hunit, hols, hloss0, fun ξ ↦ ?_⟩
  rw [isMinOn_complexDpinnTotalLoss_iff_eq_complexOlsEstimate (by norm_num) u Phi_E hunit x t uObs
    ξ, hols]

end Witnesses

end Papers.arxiv_2206_12901
