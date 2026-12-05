module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Zaid Abdullah,
   Pandelis Kourtessis, Steven Kisseleff, and Ioannis Krikidis, "Coverage Probability of STAR-RIS
   assisted Massive MIMO systems with Correlation and Phase Errors", arXiv:2205.15710 (v1),
   https://arxiv.org/abs/2205.15710v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15710.WirtingerGrad

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Projected Gradient Ascent (PGA) Update Rules and Strict Local Ascent

This module formalizes the Projected Gradient Ascent (PGA) projection and update rules
(Section III.C, Eqs. (11)–(12)) and proves strict local ascent for sufficiently small positive step
sizes and backtracking line search (`[Boyd2004]`) at any non-stationary phase configuration for
Anastasios Papazafeiropoulos, Zaid Abdullah, Pandelis Kourtessis, Steven Kisseleff, and Ioannis
Krikidis, *"Coverage Probability of STAR-RIS assisted Massive MIMO systems with Correlation and
Phase Errors"* (`arXiv:2205.15710v1`):

1. **Constant-modulus PBM projection**: `Papers.arxiv_2205_15710.projectComplexPBM` (defined via
   `Complex.unitCircleProj`), `Papers.arxiv_2205_15710.projectComplexPBM_eq_unitCircleProj`,
   `Papers.arxiv_2205_15710.projectComplexPBM_one`,
   `Papers.arxiv_2205_15710.norm_projectComplexPBM`,
   `Papers.arxiv_2205_15710.projectComplexPBM_eq_div_norm`, and
   `Papers.arxiv_2205_15710.projectComplexPBM_minimizes_sq_dist` (minimizing `∑_n ‖w_n - z_n‖²`
   over the constant-modulus torus `{w | ∀ n, ‖w_n‖ = √(β_n)}`, repairing `β_n^t` in Eq. (12) to
   `√(β_n^k)`).
2. **PGA update steps, strict local ascent, and backtracking line search**:
   `Papers.arxiv_2205_15710.pgaComplexStep`, `Papers.arxiv_2205_15710.pgaPhaseStep`,
   `Papers.arxiv_2205_15710.exists_pgaPhaseStep_strict_increase`,
   `Papers.arxiv_2205_15710.exists_pgaComplexStep_strict_increase`,
   `Papers.arxiv_2205_15710.exists_backtracking_pgaPhaseStep_strict_increase`, and
   `Papers.arxiv_2205_15710.exists_backtracking_pgaComplexStep_strict_increase`.

## Main declarations

* `Papers.arxiv_2205_15710.snrInterfTerm_pos_of_posSemidef`
* `Papers.arxiv_2205_15710.projectComplexPBM`,
  `Papers.arxiv_2205_15710.projectComplexPBM_eq_unitCircleProj`,
  `Papers.arxiv_2205_15710.projectComplexPBM_one`,
  `Papers.arxiv_2205_15710.norm_projectComplexPBM`
* `Papers.arxiv_2205_15710.projectComplexPBM_minimizes_sq_dist`
* `Papers.arxiv_2205_15710.pgaComplexStep`, `Papers.arxiv_2205_15710.pgaPhaseStep`
* `Papers.arxiv_2205_15710.exists_pgaPhaseStep_strict_increase`,
  `Papers.arxiv_2205_15710.exists_pgaComplexStep_strict_increase`
* `Papers.arxiv_2205_15710.exists_backtracking_pgaPhaseStep_strict_increase`,
  `Papers.arxiv_2205_15710.exists_backtracking_pgaComplexStep_strict_increase`

## Source correspondence

* Section III.C (PGA update Eqs. (11)–(12), backtracking line search `[Boyd2004]`):
  `projectComplexPBM`, `projectComplexPBM_minimizes_sq_dist`, `pgaComplexStep`, `pgaPhaseStep`,
  `exists_pgaPhaseStep_strict_increase`, `exists_pgaComplexStep_strict_increase`,
  `exists_backtracking_pgaPhaseStep_strict_increase`,
  `exists_backtracking_pgaComplexStep_strict_increase`.

## Formalization Notes

* Eq. (12) prints `\beta_n^t` instead of `\sqrt{\beta_n^k}`; `projectComplexPBM` uses `√(β n)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ComplexOrder Topology NNReal Matrix

namespace Papers.arxiv_2205_15710

private lemma hermitian_sq_trace_re_pos_local {M : ℕ}
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) (htr : 0 < A.trace.re) :
    0 < (A ^ 2).trace.re := by
  have hsq : (A ^ 2).trace.re = ∑ i : Fin M, ∑ j : Fin M, ‖A i j‖ ^ 2 := by
    rw [sq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hA.apply j i, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hsq]
  by_contra hle
  push Not at hle
  have h0 : ∑ i : Fin M, ∑ j : Fin M, ‖A i j‖ ^ 2 = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hzi : ∀ i ∈ Finset.univ, ∑ j : Fin M, ‖A i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp h0
  have htr0 : A.trace.re = 0 := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hzj : ∀ j ∈ Finset.univ, ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp (hzi i hi)
    have hii0 : A i i = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (hzj i (Finset.mem_univ i)))
    simp [hii0]
  linarith

/-- Helper showing `snrInterfTerm > 0` whenever `R̄_k` is positive semidefinite with `tr(R̄_k) > 0`
and `σ₀ ≥ 0`. -/
theorem snrInterfTerm_pos_of_posSemidef {M N : ℕ} (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ : ℝ)
    (hpsd : (cascadedCovariance β_k G (Matrix.diagonal w) R m).PosSemidef)
    (htr : 0 < (cascadedCovariance β_k G (Matrix.diagonal w) R m).trace.re)
    (hσ : 0 ≤ σ₀) :
    0 < snrInterfTerm β_k G w R m σ₀ := by
  rw [snrInterfTerm_def]
  exact add_pos_of_pos_of_nonneg (hermitian_sq_trace_re_pos_local hpsd.isHermitian htr)
    (mul_nonneg hσ htr.le)

/-- Orthogonal projection of `z : Fin N → ℂ` onto the constant-modulus PBM torus
`{w : Fin N → ℂ | ∀ n, ‖w n‖ = √(β n)}`, repairing `β_n^t` in Eq. (12) to `√(β_n^k)`. -/
def projectComplexPBM {N : ℕ} (β : Fin N → ℝ) (z : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ (Real.sqrt (β n) : ℂ) * Complex.unitCircleProj (z n)

lemma projectComplexPBM_def {N : ℕ} (β : Fin N → ℝ) (z : Fin N → ℂ) :
    projectComplexPBM β z =
      fun n ↦ (Real.sqrt (β n) : ℂ) * Complex.exp (Complex.I * (Complex.arg (z n) : ℂ)) := by
  funext n
  simp only [projectComplexPBM, Complex.unitCircleProj_def]

lemma projectComplexPBM_eq_unitCircleProj {N : ℕ} (β : Fin N → ℝ) (z : Fin N → ℂ) :
    projectComplexPBM β z = fun n ↦ (Real.sqrt (β n) : ℂ) * Complex.unitCircleProj (z n) := rfl

lemma projectComplexPBM_one {N : ℕ} (z : Fin N → ℂ) :
    projectComplexPBM (fun _ ↦ 1) z = fun n ↦ Complex.unitCircleProj (z n) := by
  funext n
  simp [projectComplexPBM]

lemma projectComplexPBM_eq_pbmDiag {N : ℕ} (β : Fin N → ℝ) (z : Fin N → ℂ) :
    projectComplexPBM β z = pbmDiag β (fun n ↦ Complex.arg (z n)) := by
  funext n
  rw [projectComplexPBM_def, pbmDiag_apply]

theorem norm_projectComplexPBM {N : ℕ} (β : Fin N → ℝ) (z : Fin N → ℂ) (n : Fin N) :
    ‖projectComplexPBM β z n‖ = Real.sqrt (β n) := by
  simp only [projectComplexPBM, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_unitCircleProj, mul_one]

theorem projectComplexPBM_eq_div_norm {N : ℕ} (β : Fin N → ℝ) (z : Fin N → ℂ) (n : Fin N)
    (hz : z n ≠ 0) :
    projectComplexPBM β z n = (Real.sqrt (β n) : ℂ) * (z n / (‖z n‖ : ℂ)) := by
  rw [projectComplexPBM, Complex.unitCircleProj_eq_div_norm hz]

/-- `projectComplexPBM β z` minimizes the squared Euclidean distance `∑_n ‖w_n - z_n‖²` over all
`w : Fin N → ℂ` satisfying `‖w_n‖ = √(β_n)` (Section III.C, Eq. (12)). -/
theorem projectComplexPBM_minimizes_sq_dist {N : ℕ} (β : Fin N → ℝ)
    (z w : Fin N → ℂ) (hw : ∀ n, ‖w n‖ = Real.sqrt (β n)) :
    ∑ n : Fin N, ‖projectComplexPBM β z n - z n‖ ^ 2 ≤ ∑ n : Fin N, ‖w n - z n‖ ^ 2 := by
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hsq_diff (a b : ℂ) : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * star b).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
    simp only [Complex.star_def]
  rw [hsq_diff, hsq_diff, norm_projectComplexPBM β z n, hw n]
  have hre_proj :
      (projectComplexPBM β z n * star (z n)).re = Real.sqrt (β n) * ‖z n‖ := by
    have hpol : (‖z n‖ : ℂ) * Complex.exp ((Complex.arg (z n) : ℂ) * Complex.I) = z n :=
      Complex.norm_mul_exp_arg_mul_I (z n)
    have hstar :
        star (z n) = (‖z n‖ : ℂ) * Complex.exp (-(Complex.arg (z n) : ℂ) * Complex.I) := by
      conv_lhs => rw [← hpol]
      rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 2
      ring
    rw [projectComplexPBM_def]
    dsimp only
    rw [hstar]
    have hmul :
        (Real.sqrt (β n) : ℂ) * Complex.exp (Complex.I * (Complex.arg (z n) : ℂ)) *
          ((‖z n‖ : ℂ) * Complex.exp (-(Complex.arg (z n) : ℂ) * Complex.I)) =
        ((Real.sqrt (β n) * ‖z n‖ : ℝ) : ℂ) := by
      have hexp :
          Complex.exp (Complex.I * (Complex.arg (z n) : ℂ)) *
            Complex.exp (-(Complex.arg (z n) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        have hzero : Complex.I * (Complex.arg (z n) : ℂ) +
            (-(Complex.arg (z n) : ℂ) * Complex.I) = 0 := by ring
        rw [hzero, Complex.exp_zero]
      calc
        (Real.sqrt (β n) : ℂ) * Complex.exp (Complex.I * (Complex.arg (z n) : ℂ)) *
            ((‖z n‖ : ℂ) * Complex.exp (-(Complex.arg (z n) : ℂ) * Complex.I))
          = (Real.sqrt (β n) : ℂ) * (‖z n‖ : ℂ) *
              (Complex.exp (Complex.I * (Complex.arg (z n) : ℂ)) *
                Complex.exp (-(Complex.arg (z n) : ℂ) * Complex.I)) := by ring
        _ = ((Real.sqrt (β n) * ‖z n‖ : ℝ) : ℂ) := by
          rw [hexp, mul_one, Complex.ofReal_mul]
    rw [hmul, Complex.ofReal_re]
  have hre_w : (w n * star (z n)).re ≤ Real.sqrt (β n) * ‖z n‖ := by
    calc
      (w n * star (z n)).re ≤ ‖w n * star (z n)‖ := Complex.re_le_norm _
      _ = ‖w n‖ * ‖z n‖ := by rw [norm_mul, norm_star]
      _ = Real.sqrt (β n) * ‖z n‖ := by rw [hw n]
  linarith

/-- Unprojected complex Wirtinger gradient step `w + μ v` (Section III.C, Eq. (11)). -/
def pgaComplexStep {N : ℕ} (w v : Fin N → ℂ) (μ : ℝ) : Fin N → ℂ :=
  fun n ↦ w n + (μ : ℂ) * v n

/-- Real-phase projected gradient ascent step `φ_n ↦ wrapPhase(φ_n + μ d_n)` into `[0, 2π)`. -/
def pgaPhaseStep {N : ℕ} (φ d : Fin N → ℝ) (μ : ℝ) : Fin N → ℝ :=
  fun n ↦ wrapPhase (φ n + μ * d n)

lemma pbmMatrix_pgaPhaseStep {N : ℕ} (β φ d : Fin N → ℝ) (μ : ℝ) :
    pbmMatrix β (pgaPhaseStep φ d μ) = pbmMatrix β (fun n ↦ φ n + μ * d n) :=
  pbmMatrix_wrapPhase β (fun n ↦ φ n + μ * d n)

private lemma exists_local_pos_and_strict_increase {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' 0) (hf0 : 0 < f 0) (hg : HasDerivAt g g' 0) (hg' : 0 < g') :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ ∈ Set.Ioo 0 μ₀, 0 < f μ ∧ g 0 < g μ := by
  have hf_ev : ∀ᶠ μ in 𝓝 (0 : ℝ), 0 < f μ :=
    hf.continuousAt.eventually (Ioi_mem_nhds hf0)
  have hg_ev : ∀ᶠ μ in 𝓝[≠] (0 : ℝ), g' / 2 < μ⁻¹ * (g μ - g 0) := by
    have h := hg.tendsto_slope_zero.eventually (Ioi_mem_nhds (half_lt_self hg'))
    simpa only [zero_add, smul_eq_mul] using h
  rw [Metric.eventually_nhds_iff] at hf_ev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hg_ev
  rcases hf_ev with ⟨δ₁, hδ₁, h1⟩
  rcases hg_ev with ⟨δ₂, hδ₂, h2⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun μ hμ ↦ ?_⟩
  have hμ_pos : 0 < μ := hμ.1
  have hμ_lt1 : μ < δ₁ := lt_of_lt_of_le hμ.2 (min_le_left _ _)
  have hμ_lt2 : μ < δ₂ := lt_of_lt_of_le hμ.2 (min_le_right _ _)
  have hf_pos : 0 < f μ := h1 (by simpa [Real.dist_eq, abs_of_pos hμ_pos] using hμ_lt1)
  have hg_slope : g' / 2 < μ⁻¹ * (g μ - g 0) :=
    h2 (by simpa [Real.dist_eq, abs_of_pos hμ_pos] using hμ_lt2) hμ_pos.ne'
  have hg_diff : 0 < g μ - g 0 := by
    have hmul := mul_lt_mul_of_pos_left hg_slope hμ_pos
    have hcancel : μ * (μ⁻¹ * (g μ - g 0)) = g μ - g 0 := by field_simp [hμ_pos.ne']
    rw [hcancel] at hmul
    exact lt_trans (mul_pos hμ_pos (half_pos hg')) hmul
  exact ⟨hf_pos, sub_pos.mp hg_diff⟩

/-- **Strict local ascent for real-phase PGA** (Section III.C): at any non-stationary phase vector
`φ` (`realPhaseGradCoverage ≠ 0`) with positive SNR, sufficiently small positive step sizes
`μ ∈ (0, μ₀)` strictly increase `starRISCoverage` while preserving positive SNR. -/
theorem exists_pgaPhaseStep_strict_increase {M N L : ℕ} (hL : 1 ≤ L) (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (β φ : Fin N → ℝ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) (m σ₀ T : ℝ)
    (hI : snrInterfTerm β_k G (pbmDiag β φ) R m σ₀ ≠ 0)
    (hγ : 0 < closedFormSNR (cascadedCovariance β_k G (pbmMatrix β φ) R m) σ₀)
    (hd : realPhaseGradCoverage L β_k G β φ R m σ₀ T ≠ 0) :
    let d := realPhaseGradCoverage L β_k G β φ R m σ₀ T
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ ∈ Set.Ioo 0 μ₀,
      0 < closedFormSNR (cascadedCovariance β_k G (pbmMatrix β (pgaPhaseStep φ d μ)) R m) σ₀ ∧
        starRISCoverage L β_k G (pbmMatrix β φ) R m σ₀ T <
          starRISCoverage L β_k G (pbmMatrix β (pgaPhaseStep φ d μ)) R m σ₀ T := by
  dsimp only
  let d := realPhaseGradCoverage L β_k G β φ R m σ₀ T
  let ray : ℝ → (Fin N → ℝ) := fun μ n ↦ φ n + μ * d n
  have hray_coord (n : Fin N) : HasDerivAt (fun μ : ℝ ↦ ray μ n) (d n) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (d n)).const_add (φ n)).congr_deriv (one_mul (d n))
  have hray : HasDerivAt ray d 0 := by
    have hpi := hasFDerivAt_pi.mpr fun n ↦ (hray_coord n).hasFDerivAt
    refine hpi.hasDerivAt.congr_deriv ?_
    ext n
    simp
  have hray0 : ray 0 = φ := by
    funext n; simp [ray]
  have hsnr_fderiv :=
    (hasFDerivAt_closedFormSNR_pbm β_k G hR m σ₀ (pbmDiag β φ) hI).comp φ
      (hasFDerivAt_pbmDiag β φ)
  have heq_fn :
      ((fun x : Fin N → ℂ ↦
          closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal x) R m) σ₀) ∘
        fun ψ : Fin N → ℝ ↦ pbmDiag β ψ) =
      fun ψ : Fin N → ℝ ↦
        closedFormSNR (cascadedCovariance β_k G (pbmMatrix β ψ) R m) σ₀ := by
    funext ψ
    rw [Function.comp_apply, pbmMatrix_def]
  rw [heq_fn] at hsnr_fderiv
  rw [← hray0] at hsnr_fderiv
  have hf := hsnr_fderiv.comp_hasDerivAt 0 hray
  have hcov_fderiv :
      HasFDerivAt
        (fun ψ : Fin N → ℝ ↦ starRISCoverage L β_k G (pbmMatrix β ψ) R m σ₀ T)
        (realLinearCLM d) (ray 0) := by
    rw [hray0]
    exact hasFDerivAt_coverageApprox_phase hL β_k G β φ hR m σ₀ T hI hγ.ne'
  have hg_raw := hcov_fderiv.comp_hasDerivAt 0 hray
  have hg : HasDerivAt
      (fun μ : ℝ ↦ starRISCoverage L β_k G (pbmMatrix β (ray μ)) R m σ₀ T)
      (∑ n : Fin N, d n * d n) 0 :=
    hg_raw.congr_deriv (realLinearCLM_apply d d)
  rcases Function.ne_iff.mp hd with ⟨n₀, hn₀⟩
  have hg'_pos : 0 < ∑ n : Fin N, d n * d n :=
    Finset.sum_pos' (fun n _ ↦ mul_self_nonneg (d n))
      ⟨n₀, Finset.mem_univ _, mul_self_pos.mpr hn₀⟩
  have hf0 : 0 < closedFormSNR (cascadedCovariance β_k G (pbmMatrix β (ray 0)) R m) σ₀ := by
    rw [hray0]
    exact hγ
  obtain ⟨μ₀, hμ₀, hstep⟩ := exists_local_pos_and_strict_increase hf hf0 hg hg'_pos
  refine ⟨μ₀, hμ₀, fun μ hμ ↦ ?_⟩
  rcases hstep μ hμ with ⟨hsnr_μ, hcov_μ⟩
  dsimp only [Function.comp_def] at hsnr_μ hcov_μ
  rw [hray0] at hcov_μ
  rw [pbmMatrix_pgaPhaseStep]
  exact ⟨hsnr_μ, hcov_μ⟩

private lemma hasDerivAt_projectComplexPBM_coord {N : ℕ} {β : Fin N → ℝ} (hβ : ∀ n, 0 ≤ β n)
    (φ : Fin N → ℝ) (v : Fin N → ℂ) (n : Fin N) :
    HasDerivAt
      (fun μ : ℝ ↦ projectComplexPBM β (pgaComplexStep (pbmDiag β φ) v μ) n)
      (if β n = 0 then 0
       else v n - (((star (pbmDiag β φ n) * v n).re / β n : ℝ) : ℂ) * pbmDiag β φ n)
      0 := by
  let w_n : ℂ := pbmDiag β φ n
  rcases eq_or_lt_of_le (hβ n) with h0 | hpos
  · have hconst : (fun μ : ℝ ↦ projectComplexPBM β (pgaComplexStep (pbmDiag β φ) v μ) n) =
        fun _ : ℝ ↦ (0 : ℂ) := by
      funext μ
      simp [projectComplexPBM_def, ← h0]
    rw [hconst, ite_eq_left h0.symm]
    exact hasDerivAt_const 0 0
  · rw [ite_eq_right hpos.ne']
    let q : ℝ → ℝ := fun μ ↦ Complex.normSq (w_n + (μ : ℂ) * v n)
    have hq_eq (μ : ℝ) :
        q μ = Complex.normSq w_n + 2 * μ * (star w_n * v n).re + μ ^ 2 * Complex.normSq (v n) := by
      dsimp [q]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have hw_normSq : Complex.normSq w_n = β n := by
      dsimp only [w_n]
      rw [pbmDiag_apply, Complex.normSq_mul, Complex.normSq_ofReal,
        Complex.normSq_eq_norm_sq, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
        one_pow, mul_one, Real.mul_self_sqrt hpos.le]
    have hq0 : q 0 = β n := by
      simpa [q] using hw_normSq
    have hq_deriv : HasDerivAt q (2 * (star w_n * v n).re) 0 := by
      have heq_q : q = fun μ : ℝ ↦
          Complex.normSq w_n + 2 * μ * (star w_n * v n).re + μ ^ 2 * Complex.normSq (v n) :=
        funext hq_eq
      rw [heq_q]
      have h1 : HasDerivAt (fun μ : ℝ ↦ Complex.normSq w_n + 2 * μ * (star w_n * v n).re)
          (2 * (star w_n * v n).re) 0 := by
        simpa using
          (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (star w_n * v n).re).const_add
            (Complex.normSq w_n)
      have h2 : HasDerivAt (fun μ : ℝ ↦ μ ^ 2 * Complex.normSq (v n)) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const (Complex.normSq (v n))
      simpa using h1.fun_add h2
    have hq_cont : ContinuousAt q 0 := hq_deriv.continuousAt
    have hev_eq :
        (fun μ : ℝ ↦ projectComplexPBM β (pgaComplexStep (pbmDiag β φ) v μ) n) =ᶠ[𝓝 (0 : ℝ)]
        fun μ : ℝ ↦ (Real.sqrt (β n) : ℂ) * ((w_n + (μ : ℂ) * v n) / (Real.sqrt (q μ) : ℂ)) := by
      filter_upwards [hq_cont.eventually (Ioi_mem_nhds (by rw [hq0]; exact hpos))] with μ hμ_pos
      have hz_ne : pgaComplexStep (pbmDiag β φ) v μ n ≠ 0 := by
        intro hz0
        have hq0_at_μ : q μ = 0 := by
          change Complex.normSq (pgaComplexStep (pbmDiag β φ) v μ n) = 0
          rw [hz0, Complex.normSq_zero]
        linarith
      rw [projectComplexPBM_eq_div_norm β _ n hz_ne]
      dsimp only [pgaComplexStep, q, w_n]
      rw [Complex.norm_def]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev_eq
    have hsqrt_q : HasDerivAt (fun μ : ℝ ↦ Real.sqrt (q μ))
        ((star w_n * v n).re / Real.sqrt (β n)) 0 := by
      have h := hq_deriv.sqrt (by rw [hq0]; exact hpos.ne')
      have hdiv2 : (2 * (star w_n * v n).re) / (2 * Real.sqrt (q 0)) =
          (star w_n * v n).re / Real.sqrt (β n) := by
        rw [hq0]
        field_simp
      simpa only [hdiv2] using h
    have hsqrt_c : HasDerivAt (fun μ : ℝ ↦ (Real.sqrt (q μ) : ℂ))
        (((star w_n * v n).re / Real.sqrt (β n) : ℝ) : ℂ) 0 :=
      (Complex.ofRealCLM.hasFDerivAt (x := Real.sqrt (q 0))).comp_hasDerivAt 0 hsqrt_q
    have hnum : HasDerivAt (fun μ : ℝ ↦ w_n + (μ : ℂ) * v n) (v n) 0 := by
      have hid_c : HasDerivAt (fun μ : ℝ ↦ (μ : ℂ)) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
      simpa using (hid_c.mul_const (v n)).const_add w_n
    have hden_ne : (Real.sqrt (q 0) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by rw [hq0]; exact hpos))
    have hdiv := hnum.div hsqrt_c hden_ne
    have hfull := hdiv.const_mul (Real.sqrt (β n) : ℂ)
    refine hfull.congr_deriv ?_
    have hsqrt_β_ne : (Real.sqrt (β n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
    have hβ_ne : (β n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hsqrt_sq : (Real.sqrt (β n) : ℂ) ^ 2 = (β n : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
    have hq0_sqrt : (Real.sqrt (q 0) : ℂ) = (Real.sqrt (β n) : ℂ) := by
      rw [hq0]
    simp only [hq0_sqrt]
    push_cast
    field_simp [hsqrt_β_ne, hβ_ne]
    rw [hsqrt_sq]
    ring

private lemma hasDerivAt_projectComplexPBM_step {N : ℕ} {β : Fin N → ℝ} (hβ : ∀ n, 0 ≤ β n)
    (φ : Fin N → ℝ) (v : Fin N → ℂ) :
    HasDerivAt
      (fun μ : ℝ ↦ projectComplexPBM β (pgaComplexStep (pbmDiag β φ) v μ))
      (fun n : Fin N ↦
        if β n = 0 then 0
        else v n - (((star (pbmDiag β φ n) * v n).re / β n : ℝ) : ℂ) * pbmDiag β φ n)
      0 := by
  have hpi := hasFDerivAt_pi.mpr fun n ↦ (hasDerivAt_projectComplexPBM_coord hβ φ v n).hasFDerivAt
  refine hpi.hasDerivAt.congr_deriv ?_
  ext n
  simp

private lemma projectComplexPBM_pgaComplexStep_zero {N : ℕ} {β : Fin N → ℝ} (hβ : ∀ n, 0 ≤ β n)
    (φ : Fin N → ℝ) (v : Fin N → ℂ) :
    projectComplexPBM β (pgaComplexStep (pbmDiag β φ) v 0) = pbmDiag β φ := by
  funext n
  have hpga0 : pgaComplexStep (pbmDiag β φ) v 0 n = pbmDiag β φ n := by
    simp [pgaComplexStep]
  rw [projectComplexPBM_def]
  dsimp only
  rw [hpga0, pbmDiag_apply]
  rcases eq_or_lt_of_le (hβ n) with h0 | hpos
  · simp [← h0]
  · have hnorm :
        ‖(Real.sqrt (β n) : ℂ) * Complex.exp (Complex.I * (φ n : ℂ))‖ = Real.sqrt (β n) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hpol := Complex.norm_mul_exp_arg_mul_I
      ((Real.sqrt (β n) : ℂ) * Complex.exp (Complex.I * (φ n : ℂ)))
    rw [hnorm] at hpol
    simpa only [mul_comm Complex.I] using hpol

private lemma wirtingerRealCLM_proj_tangent_pos {N : ℕ} {β : Fin N → ℝ} (hβ : ∀ n, 0 ≤ β n)
    (w v : Fin N → ℂ) (hw : ∀ n, ‖w n‖ ^ 2 = β n)
    (hnonstat : ∃ n₀ : Fin N, 2 * (star (w n₀) * v n₀).im ≠ 0) :
    0 < wirtingerRealCLM v
      (fun n : Fin N ↦
        if β n = 0 then 0 else v n - (((star (w n) * v n).re / β n : ℝ) : ℂ) * w n) := by
  let h_dir : Fin N → ℂ := fun n ↦
    if β n = 0 then 0 else v n - (((star (w n) * v n).re / β n : ℝ) : ℂ) * w n
  have hterm_val (n : Fin N) :
      2 * (star (h_dir n) * v n).re =
        if β n = 0 then 0 else 2 * (star (w n) * v n).im ^ 2 / β n := by
    dsimp only [h_dir]
    split_ifs with h0
    · simp
    · have hpos : 0 < β n := lt_of_le_of_ne (hβ n) (Ne.symm h0)
      have hw_normSq : Complex.normSq (w n) = β n := by
        rw [Complex.normSq_eq_norm_sq, hw n]
      have hre : (star (v n - (((star (w n) * v n).re / β n : ℝ) : ℂ) * w n) * v n).re =
          Complex.normSq (v n) - (star (w n) * v n).re ^ 2 / β n := by
        have hmul :
            star (v n - (((star (w n) * v n).re / β n : ℝ) : ℂ) * w n) * v n =
              star (v n) * v n -
                (((star (w n) * v n).re / β n : ℝ) : ℂ) * (star (w n) * v n) := by
          rw [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]
          ring
        have hvv : star (v n) * v n = ((Complex.normSq (v n) : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj]
        rw [hmul, hvv, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
        ring
      have hlag : Complex.normSq (v n) - (star (w n) * v n).re ^ 2 / β n =
          (star (w n) * v n).im ^ 2 / β n := by
        have hnsq : Complex.normSq (star (w n) * v n) = β n * Complex.normSq (v n) := by
          rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, hw_normSq]
        have hre_im : Complex.normSq (star (w n) * v n) =
            (star (w n) * v n).re ^ 2 + (star (w n) * v n).im ^ 2 := by
          rw [Complex.normSq_apply]
          ring
        field_simp [hpos.ne']
        linarith
      rw [hre, hlag]
      ring
  rw [wirtingerRealCLM_apply, Finset.mul_sum]
  change 0 < ∑ n : Fin N, 2 * (star (h_dir n) * v n).re
  simp_rw [hterm_val]
  rcases hnonstat with ⟨n₀, hn₀⟩
  have hβ_n0 : β n₀ ≠ 0 := by
    intro h0
    apply hn₀
    have hw0 : w n₀ = 0 := by
      have hsq0 : ‖w n₀‖ ^ 2 = 0 := by rw [hw n₀, h0]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    simp [hw0]
  have him_n0 : (star (w n₀) * v n₀).im ≠ 0 := by
    intro him0
    apply hn₀
    rw [him0, mul_zero]
  refine Finset.sum_pos' (fun n _ ↦ ?_) ⟨n₀, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hβ n)
  · rw [ite_eq_right hβ_n0]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero him_n0))
      (lt_of_le_of_ne (hβ n₀) (Ne.symm hβ_n0))

/-- **Strict local ascent for complex Wirtinger PGA** (Section III.C, Eqs. (11)–(12)): at any
non-stationary phase vector `φ` (`realPhaseGradCoverage ≠ 0`) with `β_n ≥ 0` and positive SNR,
projecting the Wirtinger step `w + μ ∂P_c^k / ∂w*` onto the constant-modulus PBM torus via
`projectComplexPBM` strictly increases the coverage probability for sufficiently small `μ > 0`. -/
theorem exists_pgaComplexStep_strict_increase {M N L : ℕ} (hL : 1 ≤ L) (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) {β : Fin N → ℝ} (hβ : ∀ n, 0 ≤ β n) (φ : Fin N → ℝ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) (m σ₀ T : ℝ)
    (hI : snrInterfTerm β_k G (pbmDiag β φ) R m σ₀ ≠ 0)
    (hγ : 0 < closedFormSNR (cascadedCovariance β_k G (pbmMatrix β φ) R m) σ₀)
    (hd : realPhaseGradCoverage L β_k G β φ R m σ₀ T ≠ 0) :
    let w := pbmDiag β φ
    let v := wirtingerGradCoverage L β_k G w R m σ₀ T
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ ∈ Set.Ioo 0 μ₀,
      let w_next := projectComplexPBM β (pgaComplexStep w v μ)
      0 < closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal w_next) R m) σ₀ ∧
        starRISCoverage L β_k G (pbmMatrix β φ) R m σ₀ T <
          coverageApprox L
            (closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal w_next) R m) σ₀) T := by
  dsimp only
  let w := pbmDiag β φ
  let v := wirtingerGradCoverage L β_k G w R m σ₀ T
  let h_dir : Fin N → ℂ := fun n ↦
    if β n = 0 then 0 else v n - (((star (w n) * v n).re / β n : ℝ) : ℂ) * w n
  let step : ℝ → (Fin N → ℂ) := fun μ ↦ projectComplexPBM β (pgaComplexStep w v μ)
  have hproj0 : step 0 = w := projectComplexPBM_pgaComplexStep_zero hβ φ v
  have hstep_deriv : HasDerivAt step h_dir 0 := hasDerivAt_projectComplexPBM_step hβ φ v
  have hγ_diag : closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal w) R m) σ₀ ≠ 0 := by
    have hγ' := hγ.ne'
    rwa [pbmMatrix_def] at hγ'
  have hf_at :
      HasFDerivAt
        (fun x : Fin N → ℂ ↦
          closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal x) R m) σ₀)
        (wirtingerRealCLM (wirtingerGradSNR β_k G w R m σ₀)) (step 0) := by
    rw [hproj0]
    exact hasFDerivAt_closedFormSNR_pbm β_k G hR m σ₀ w hI
  have hf := hf_at.comp_hasDerivAt 0 hstep_deriv
  have hg_at :
      HasFDerivAt
        (fun x : Fin N → ℂ ↦
          coverageApprox L
            (closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal x) R m) σ₀) T)
        (wirtingerRealCLM v) (step 0) := by
    rw [hproj0]
    exact hasFDerivAt_coverageApprox_pbm hL β_k G hR m σ₀ T w hI hγ_diag
  have hg := hg_at.comp_hasDerivAt 0 hstep_deriv
  have hw_norm (n : Fin N) : ‖w n‖ ^ 2 = β n := by
    dsimp only [w]
    rw [pbmDiag_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Real.sq_sqrt (hβ n)]
  have hnonstat : ∃ n₀ : Fin N, 2 * (star (w n₀) * v n₀).im ≠ 0 := by
    rcases Function.ne_iff.mp hd with ⟨n₀, hn₀⟩
    exact ⟨n₀, hn₀⟩
  have hg'_pos : 0 < wirtingerRealCLM v h_dir :=
    wirtingerRealCLM_proj_tangent_pos hβ w v hw_norm hnonstat
  have hf0 : 0 < closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal (step 0)) R m) σ₀ := by
    rw [hproj0]
    have hγ' := hγ
    rwa [pbmMatrix_def] at hγ'
  obtain ⟨μ₀, hμ₀, hstep⟩ := exists_local_pos_and_strict_increase hf hf0 hg hg'_pos
  refine ⟨μ₀, hμ₀, fun μ hμ ↦ ?_⟩
  rcases hstep μ hμ with ⟨hsnr_μ, hcov_μ⟩
  dsimp only [Function.comp_def] at hsnr_μ hcov_μ
  have hcov0 :
      coverageApprox L
          (closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal (step 0)) R m) σ₀) T =
        starRISCoverage L β_k G (pbmMatrix β φ) R m σ₀ T := by
    rw [hproj0, starRISCoverage_def, pbmMatrix_def]
  rw [hcov0] at hcov_μ
  exact ⟨hsnr_μ, hcov_μ⟩

private lemma exists_backtracking_step_mem_Ioo {μ₀ μ_init ρ : ℝ} (hμ₀ : 0 < μ₀)
    (hμ_init : 0 < μ_init) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ k : ℕ, μ_init * ρ ^ k ∈ Set.Ioo 0 μ₀ := by
  have htend : Tendsto (fun k : ℕ ↦ μ_init * ρ ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1))
  obtain ⟨k, hk⟩ := (htend.eventually (Iio_mem_nhds hμ₀)).exists
  exact ⟨k, mul_pos hμ_init (pow_pos hρ0 k), hk⟩

/-- **Backtracking line-search existence for real-phase PGA** (`[Boyd2004]`, Section III.C):
for any initial step size `μ_init > 0` and contraction factor `ρ ∈ (0, 1)`, finitely many
backtracking steps `μ = μ_init * ρ ^ k` produce a strict increase in `starRISCoverage` with
positive SNR at any non-stationary phase vector `φ`. -/
theorem exists_backtracking_pgaPhaseStep_strict_increase {M N L : ℕ} (hL : 1 ≤ L) (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (β φ : Fin N → ℝ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) (m σ₀ T : ℝ)
    (hI : snrInterfTerm β_k G (pbmDiag β φ) R m σ₀ ≠ 0)
    (hγ : 0 < closedFormSNR (cascadedCovariance β_k G (pbmMatrix β φ) R m) σ₀)
    (hd : realPhaseGradCoverage L β_k G β φ R m σ₀ T ≠ 0)
    {μ_init ρ : ℝ} (hμ_init : 0 < μ_init) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let d := realPhaseGradCoverage L β_k G β φ R m σ₀ T
    ∃ k : ℕ,
      let μ := μ_init * ρ ^ k
      0 < closedFormSNR (cascadedCovariance β_k G (pbmMatrix β (pgaPhaseStep φ d μ)) R m) σ₀ ∧
        starRISCoverage L β_k G (pbmMatrix β φ) R m σ₀ T <
          starRISCoverage L β_k G (pbmMatrix β (pgaPhaseStep φ d μ)) R m σ₀ T := by
  dsimp only
  obtain ⟨μ₀, hμ₀, hstep⟩ :=
    exists_pgaPhaseStep_strict_increase hL β_k G β φ hR m σ₀ T hI hγ hd
  obtain ⟨k, hk⟩ := exists_backtracking_step_mem_Ioo hμ₀ hμ_init hρ0 hρ1
  exact ⟨k, hstep (μ_init * ρ ^ k) hk⟩

/-- **Backtracking line-search existence for complex Wirtinger PGA** (`[Boyd2004]`, Section III.C):
for any initial step size `μ_init > 0` and contraction factor `ρ ∈ (0, 1)`, finitely many
backtracking steps `μ = μ_init * ρ ^ k` followed by `projectComplexPBM` strictly increase the
coverage probability with positive SNR at any non-stationary phase vector `φ`. -/
theorem exists_backtracking_pgaComplexStep_strict_increase {M N L : ℕ} (hL : 1 ≤ L) (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) {β : Fin N → ℝ} (hβ : ∀ n, 0 ≤ β n) (φ : Fin N → ℝ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.IsHermitian) (m σ₀ T : ℝ)
    (hI : snrInterfTerm β_k G (pbmDiag β φ) R m σ₀ ≠ 0)
    (hγ : 0 < closedFormSNR (cascadedCovariance β_k G (pbmMatrix β φ) R m) σ₀)
    (hd : realPhaseGradCoverage L β_k G β φ R m σ₀ T ≠ 0)
    {μ_init ρ : ℝ} (hμ_init : 0 < μ_init) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let w := pbmDiag β φ
    let v := wirtingerGradCoverage L β_k G w R m σ₀ T
    ∃ k : ℕ,
      let μ := μ_init * ρ ^ k
      let w_next := projectComplexPBM β (pgaComplexStep w v μ)
      0 < closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal w_next) R m) σ₀ ∧
        starRISCoverage L β_k G (pbmMatrix β φ) R m σ₀ T <
          coverageApprox L
            (closedFormSNR (cascadedCovariance β_k G (Matrix.diagonal w_next) R m) σ₀) T := by
  dsimp only
  obtain ⟨μ₀, hμ₀, hstep⟩ :=
    exists_pgaComplexStep_strict_increase hL β_k G hβ φ hR m σ₀ T hI hγ hd
  obtain ⟨k, hk⟩ := exists_backtracking_step_mem_Ioo hμ₀ hμ_init hρ0 hρ1
  exact ⟨k, hstep (μ_init * ρ ^ k) hk⟩

end Papers.arxiv_2205_15710
