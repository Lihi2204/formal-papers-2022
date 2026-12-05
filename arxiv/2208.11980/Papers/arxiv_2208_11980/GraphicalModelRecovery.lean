module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Falconi, Augusto Ferrante, Mattia
   Zorzi, "Mean-square consistency of the $f$-truncated $\text{M}^2$-periodogram",
   arXiv:2208.11980, https://arxiv.org/abs/2208.11980. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11980.Applications
public import Papers.arxiv_2208_11980.Unidimensional

/-!
# End-to-End 1D Graphical Model Topology Recovery (`\label{sec:NET}` Remark 3)

Connects the general frequency-domain inverse-spectrum thresholding theory in
`Papers.«arxiv-2208.11980».Applications` directly to 1D Gaussian linear processes
(`realLinearProcess1D` / `realCausalLinearProcess1D`), true spectral densities (`realSpectrum1D`),
and finite-sample biased and unbiased $f$-truncated periodograms (`realBiasedPeriodogram1D`,
`realUnbiasedPeriodogram1D`) from `Papers.«arxiv-2208.11980».Unidimensional`, completing Remark 3
in Subsection 2.2 (`consistency.tex`, lines 218, 370, 374, 406, 413--423) together with an
intended-domain 3-node causal Gaussian witness on `stdGaussianFieldMeasure 1 3`.

## Main declarations

- `Papers.«arxiv-2208.11980».remark4_graphicalModel_recovery_bias`: topology recovery in
  probability for `realBiasedPeriodogram1D` from uniform spectral coercivity, known `‖R_k‖` tail
  decay, radial envelope Markov bounds, and slow-vanishing threshold `g(N)`.
- `Papers.«arxiv-2208.11980».remark4_graphicalModel_recovery_unbias`: corresponding topology
  recovery in probability for `realUnbiasedPeriodogram1D`.
- `Papers.«arxiv-2208.11980».remark4_exists_threshold_graphicalModel_recovery_bias`: automatic
  construction of a slow-vanishing threshold `c = g(N)` guaranteeing topology recovery in
  probability.
- `Papers.«arxiv-2208.11980».nondegGraphFilter1D`,
  `Papers.«arxiv-2208.11980».remark4_graphicalModel_recovery_nondeg3Node`: concrete 3-node causal
  1D Gaussian process realizing a non-empty, non-complete conditional-independence graph.

## Source correspondence

- `consistency.tex` (`arXiv:2208.11980`):
  - Subsection 2.2 (`\label{sec:NET}`, lines 218, 370, 374, 406, and Remark 3 on lines 413--423):
    `remark4_graphicalModel_recovery_bias`, `remark4_graphicalModel_recovery_unbias`,
    `remark4_exists_threshold_graphicalModel_recovery_bias`, `nondegGraphFilter1D`,
    `remark4_graphicalModel_recovery_nondeg3Node` (the Lean identifiers retain the `remark4_`
    prefix while corresponding to compiled Remark 3 on lines 413--423).
-/

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

namespace Papers.arxiv_2208_11980

public section

section Remark4GraphicalModels
variable {m p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- End-to-end 1D Gaussian linear process specialization of Remark 3 in Subsection 2.2
(`consistency.tex`, lines 370, 374, 406, 413--423, biased covariances `\eqref{eq:biasedACS}`):
if `M` is 1D BIBO-stable, `realSpectrum1D M` is uniformly coercive on `[0, 2π)` with constant
`c > 0`, `τ n` bounds the covariance tail `∑_{|k| > n} ‖R_k‖` (`τ n ≥ 0`), `f` is an admissible
truncation sequence, and `g N > 0` tends to `0` slowly enough that
`(((2 f(N) + 1)² / N) + (f(N) / N)² + τ(f(N))²) / g(N)² → 0`, then the thresholded inverse biased
$f$-truncated periodogram recovers `graphicalModelGraph (realSpectrum1D M ·)⁻¹` in probability. -/
theorem remark4_graphicalModel_recovery_bias
    {M : ℤ → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable1D M)
    {e : ℤ → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoise1D P e)
    {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f)
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ v : Fin m → ℂ,
      c * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (realSpectrum1D M θ *ᵥ v)).re)
    {τ : ℕ → ℝ}
    (hτ : ∀ n : ℕ,
      (∑' k : ℤ, if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then 0 else ‖realCovLag1D M k‖) ≤ τ n)
    {g : ℕ → ℝ} (hg_pos : ∀ N, 0 < g N) (hg_lim : Tendsto g atTop (𝓝 0))
    (hrate : Tendsto (fun N ↦
      ((((2 * (f N : ℝ) + 1) ^ 2) / (N : ℝ)) + ((f N : ℝ) / (N : ℝ)) ^ 2 + (τ (f N)) ^ 2) /
        (g N) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (P {ω |
      thresholdedGraphicalModelGraph
        (fun θ ↦ (realBiasedPeriodogram1D (realLinearProcess1D M e) (f N) N θ ω)⁻¹) (g N) =
        graphicalModelGraph (fun θ ↦ (realSpectrum1D M θ)⁻¹)}).toReal) atTop (𝓝 1) := by
  let M' := liftImpulse1D M
  let e' := liftNoise1D e
  have hM' : IsBIBOStable M' := isBIBOStable_liftImpulse1D_iff.mpr hM
  let R : ℤ → Matrix (Fin m) (Fin m) ℂ := fun k ↦ (realCovLag1D M k).map Complex.ofReal
  let Rhat : ℕ → ℤ → Ω → Matrix (Fin m) (Fin m) ℂ :=
    fun N k ω ↦ (realBiasedSampleCov1D (realLinearProcess1D M e) N k ω).map Complex.ofReal
  have hR_norm (k : ℤ) : ‖R k‖ = ‖realCovLag1D M k‖ := frobenius_norm_map_ofReal _
  have hR_sum' : Summable fun k : Fin 1 → ℤ ↦ ‖(realCovLag M' k).map Complex.ofReal‖ := by
    simpa only [frobenius_norm_map_ofReal] using hM'.summable_realCovLag
  let eqv : ℤ ≃ (Fin 1 → ℤ) :=
    { toFun := intToFin1
      invFun := fun v ↦ v 0
      left_inv := fun _ ↦ intToFin1_apply _ 0
      right_inv := fun v ↦ by ext j; rw [Fin.eq_zero j]; exact intToFin1_apply _ 0 }
  have hcov_k (k : Fin 1 → ℤ) : realCovLag M' k = realCovLag1D M (k 0) := by
    have hk : k = intToFin1 (k 0) := by ext j; rw [Fin.eq_zero j]; exact (intToFin1_apply _ 0).symm
    dsimp [M']; nth_rw 1 [hk]; exact realCovLag_liftImpulse1D_eq M (k 0)
  have hR_sum : Summable fun k : ℤ ↦ ‖R k‖ := by
    refine (eqv.symm.summable_iff (f := fun k : ℤ ↦ ‖R k‖)).mp (hR_sum'.congr fun k ↦ ?_)
    dsimp [Function.comp_def, R, eqv]; rw [hcov_k]
  have hτ_R (n : ℕ) :
      (∑' k : ℤ, if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then 0 else ‖R k‖) ≤ τ n := by
    simpa only [hR_norm] using hτ n
  have hdiff_eq (N : ℕ) (k : ℤ) (ω : Ω) :
      R k - Rhat N k ω =
        (realCovLag M' (intToFin1 k)).map Complex.ofReal -
          (realBiasedSampleCov (realLinearField M' e') N (intToFin1 k) ω).map Complex.ofReal := by
    dsimp [R, Rhat, M', e']
    rw [realCovLag_liftImpulse1D_eq, ← liftProcess1D_realLinearProcess1D_eq,
      realBiasedSampleCov_liftProcess1D_eq]
  have hLp (N : ℕ) (k : ℤ) (_ : k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ)) :
      MemLp (fun ω ↦ ‖R k - Rhat N k ω‖) 2 P := by
    simp_rw [hdiff_eq, realBiasedSampleCov_def]
    exact memLp_norm_sub_realSampleCov hM' he N (intToFin1 k) (((N : ℝ) ^ 1)⁻¹)
  rcases integral_norm_sq_sub_realBiasedSampleCov_le hM' he with ⟨C, hC0, hC⟩
  let Rtot : ℝ := ∑' k : Fin 1 → ℤ, ‖(realCovLag M' k).map Complex.ofReal‖
  let K : ℝ := max 2 (max (4 * Rtot ^ 2) (4 * C))
  have hK_ge2 : 2 ≤ K := le_max_left _ _
  let r0 (N : ℕ) : ℝ :=
    (((2 * (f N : ℝ) + 1) ^ 2) / (N : ℝ)) + ((f N : ℝ) / (N : ℝ)) ^ 2 + (τ (f N)) ^ 2
  let v (N : ℕ) : ℝ := K * r0 N
  have hv_nn (N : ℕ) : 0 ≤ v N := by
    have hr0_nn : 0 ≤ r0 N := by dsimp [r0]; positivity
    exact mul_nonneg (by linarith) hr0_nn
  have hv_bound : ∀ᶠ N in atTop,
      ∫ ω, (∑ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ), ‖R k - Rhat N k ω‖) ^ 2 ∂P ≤ v N := by
    filter_upwards [hf.eventually_lt, eventually_gt_atTop 0] with N hlt hNpos
    let A (N' : ℕ) (k : Fin 1 → ℤ) (ω : Ω) : Matrix (Fin m) (Fin m) ℂ :=
      (realBiasedSampleCov (realLinearField M' e') N' k ω).map Complex.ofReal
    have hsum_eq (ω : Ω) :
        (∑ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ), ‖R k - Rhat N k ω‖) =
          ∑ k ∈ lambdaBox 1 (f N), ‖(realCovLag M' k).map Complex.ofReal - A N k ω‖ := by
      refine (Finset.sum_bij (fun (k : Fin 1 → ℤ) _ ↦ k 0)
        (fun k hk ↦ Finset.mem_Icc.mpr (mem_lambdaBox.mp hk 0))
        (fun k₁ _ k₂ _ h ↦ by ext j; rw [Fin.eq_zero j]; exact h)
        (fun k hk ↦ ⟨intToFin1 k, mem_lambdaBox.mpr fun _ ↦ by
          simpa only [intToFin1_apply] using Finset.mem_Icc.mp hk, intToFin1_apply k 0⟩)
        (fun k _ ↦ ?_)).symm
      have hk : intToFin1 (k 0) = k := by ext j; rw [Fin.eq_zero j]; exact intToFin1_apply _ 0
      rw [hdiff_eq, hk]
    let bN : ℝ := ∑' k : Fin 1 → ℤ,
      if k ∈ lambdaBox 1 (f N) then 0 else ‖(realCovLag M' k).map Complex.ofReal‖
    have hbN_nn : 0 ≤ bN := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    have hbN_le : bN ≤ τ (f N) := by
      have hmem (k : Fin 1 → ℤ) :
          k ∈ lambdaBox 1 (f N) ↔ k 0 ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ) := by
        rw [mem_lambdaBox, Finset.mem_Icc]
        exact ⟨fun h ↦ h 0, fun h j ↦ by rw [Fin.eq_zero j]; exact h⟩
      have heq_b : bN = ∑' k : ℤ,
          if k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ) then 0 else ‖R k‖ := by
        dsimp [bN, R]
        simp_rw [hmem, frobenius_norm_map_ofReal, hcov_k]
        exact eqv.symm.tsum_eq
          (fun k : ℤ ↦ if k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ) then 0 else ‖realCovLag1D M k‖)
      rw [heq_b]; exact hτ_R (f N)
    have hLp_box (k : Fin 1 → ℤ) (_ : k ∈ lambdaBox 1 (f N)) :
        MemLp (fun ω ↦ ‖(realCovLag M' k).map Complex.ofReal - A N k ω‖) 2 P := by
      simp_rw [A, realBiasedSampleCov_def]
      exact memLp_norm_sub_realSampleCov hM' he N k (((N : ℝ) ^ 1)⁻¹)
    have hS1Lp : MemLp (fun ω ↦
        ∑ k ∈ lambdaBox 1 (f N), ‖(realCovLag M' k).map Complex.ofReal - A N k ω‖) 2 P :=
      memLp_finsetSum _ hLp_box
    have hmono : ∫ ω, (∑ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ), ‖R k - Rhat N k ω‖) ^ 2 ∂P ≤
        ∫ ω, (∑ k ∈ lambdaBox 1 (f N),
          ‖(realCovLag M' k).map Complex.ofReal - A N k ω‖ + bN) ^ 2 ∂P := by
      simp_rw [hsum_eq]
      refine integral_mono hS1Lp.integrable_sq (hS1Lp.add (memLp_const bN)).integrable_sq
        fun ω ↦ pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by linarith) 2
    have henv := integral_biased_envelope_sq_le (P := P) (R := fun k ↦
      (realCovLag M' k).map Complex.ofReal) hC0 hNpos hlt.le hLp_box
      (fun k hk ↦ hC N k hNpos hk hlt.le)
    have hB1 : (∑ j ∈ Finset.Icc 1 1, (Nat.choose 1 j : ℝ) * ((f N : ℝ) / (N : ℝ)) ^ j) =
        (f N : ℝ) / (N : ℝ) := by simp
    rw [hB1, mul_one, pow_one] at henv
    have hbox_le : ∑ k ∈ lambdaBox 1 (f N), ‖(realCovLag M' k).map Complex.ofReal‖ ≤ Rtot :=
      hR_sum'.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
    have hsq_box : (∑ k ∈ lambdaBox 1 (f N), ‖(realCovLag M' k).map Complex.ofReal‖) ^ 2 ≤
        Rtot ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hbox_le 2
    have hsq_b : bN ^ 2 ≤ (τ (f N)) ^ 2 := pow_le_pow_left₀ hbN_nn hbN_le 2
    have hK1 : 4 * Rtot ^ 2 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have hK2 : 4 * C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    refine hmono.trans (henv.trans ?_)
    dsimp [v, r0]
    nlinarith [sq_nonneg ((f N : ℝ) / (N : ℝ)),
      show (0 : ℝ) ≤ ((2 * (f N : ℝ) + 1) ^ 2) / (N : ℝ) by positivity, sq_nonneg (τ (f N))]
  have hrate_v : Tendsto (fun N ↦ (v N + (τ (f N)) ^ 2) / (g N) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hrate.const_mul (K + 1))
      (Filter.Eventually.of_forall fun N ↦ div_nonneg (add_nonneg (hv_nn N) (sq_nonneg _))
        (sq_nonneg _))
      (Filter.Eventually.of_forall fun N ↦ ?_)
    have hnum : v N + (τ (f N)) ^ 2 ≤ (K + 1) * r0 N := by
      dsimp [v, r0]
      nlinarith [show (0 : ℝ) ≤ ((2 * (f N : ℝ) + 1) ^ 2) / (N : ℝ) by positivity,
        sq_nonneg ((f N : ℝ) / (N : ℝ)), sq_nonneg (τ (f N))]
    calc (v N + (τ (f N)) ^ 2) / (g N) ^ 2
        ≤ ((K + 1) * r0 N) / (g N) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = (K + 1) * (r0 N / (g N) ^ 2) := by ring
  exact tendsto_prob_support_recovery_of_threshold hR_sum hc hcoerc hτ_R hLp hv_bound
    hg_pos hg_lim hrate_v

/-- End-to-end 1D Gaussian linear process specialization of Remark 3 in Subsection 2.2 for the
unbiased $f$-truncated periodogram (`\eqref{eq:unbiasedACS}`). -/
theorem remark4_graphicalModel_recovery_unbias
    {M : ℤ → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable1D M)
    {e : ℤ → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoise1D P e)
    {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f)
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ v : Fin m → ℂ,
      c * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (realSpectrum1D M θ *ᵥ v)).re)
    {τ : ℕ → ℝ}
    (hτ : ∀ n : ℕ,
      (∑' k : ℤ, if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then 0 else ‖realCovLag1D M k‖) ≤ τ n)
    {g : ℕ → ℝ} (hg_pos : ∀ N, 0 < g N) (hg_lim : Tendsto g atTop (𝓝 0))
    (hrate : Tendsto (fun N ↦
      ((((2 * (f N : ℝ) + 1) ^ 2) / ((N : ℝ) - (f N : ℝ))) + (τ (f N)) ^ 2) /
        (g N) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (P {ω |
      thresholdedGraphicalModelGraph
        (fun θ ↦ (realUnbiasedPeriodogram1D (realLinearProcess1D M e) (f N) N θ ω)⁻¹) (g N) =
        graphicalModelGraph (fun θ ↦ (realSpectrum1D M θ)⁻¹)}).toReal) atTop (𝓝 1) := by
  let M' := liftImpulse1D M
  let e' := liftNoise1D e
  have hM' : IsBIBOStable M' := isBIBOStable_liftImpulse1D_iff.mpr hM
  let R : ℤ → Matrix (Fin m) (Fin m) ℂ := fun k ↦ (realCovLag1D M k).map Complex.ofReal
  let Rhat : ℕ → ℤ → Ω → Matrix (Fin m) (Fin m) ℂ :=
    fun N k ω ↦ (realUnbiasedSampleCov1D (realLinearProcess1D M e) N k ω).map Complex.ofReal
  have hR_sum' : Summable fun k : Fin 1 → ℤ ↦ ‖(realCovLag M' k).map Complex.ofReal‖ := by
    simpa only [frobenius_norm_map_ofReal] using hM'.summable_realCovLag
  let eqv : ℤ ≃ (Fin 1 → ℤ) :=
    { toFun := intToFin1
      invFun := fun v ↦ v 0
      left_inv := fun _ ↦ intToFin1_apply _ 0
      right_inv := fun v ↦ by ext j; rw [Fin.eq_zero j]; exact intToFin1_apply _ 0 }
  have hcov_k (k : Fin 1 → ℤ) : realCovLag M' k = realCovLag1D M (k 0) := by
    have hk : k = intToFin1 (k 0) := by ext j; rw [Fin.eq_zero j]; exact (intToFin1_apply _ 0).symm
    dsimp [M']; nth_rw 1 [hk]; exact realCovLag_liftImpulse1D_eq M (k 0)
  have hR_sum : Summable fun k : ℤ ↦ ‖R k‖ := by
    refine (eqv.symm.summable_iff (f := fun k : ℤ ↦ ‖R k‖)).mp (hR_sum'.congr fun k ↦ ?_)
    dsimp [Function.comp_def, R, eqv]; rw [hcov_k]
  have hτ_R (n : ℕ) :
      (∑' k : ℤ, if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then 0 else ‖R k‖) ≤ τ n := by
    simpa only [R, frobenius_norm_map_ofReal] using hτ n
  have hdiff_eq (N : ℕ) (k : ℤ) (ω : Ω) :
      R k - Rhat N k ω =
        (realCovLag M' (intToFin1 k)).map Complex.ofReal -
          (realUnbiasedSampleCov (realLinearField M' e') N (intToFin1 k) ω).map Complex.ofReal := by
    dsimp [R, Rhat, M', e']
    rw [realCovLag_liftImpulse1D_eq, ← liftProcess1D_realLinearProcess1D_eq,
      realUnbiasedSampleCov_liftProcess1D_eq]
  have hLp (N : ℕ) (k : ℤ) (_ : k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ)) :
      MemLp (fun ω ↦ ‖R k - Rhat N k ω‖) 2 P := by
    simp_rw [hdiff_eq, realUnbiasedSampleCov_def]
    exact memLp_norm_sub_realSampleCov hM' he N (intToFin1 k) ((lagCount 1 N (intToFin1 k) : ℝ)⁻¹)
  rcases integral_norm_sq_sub_realUnbiasedSampleCov_le hM' he with ⟨C, hC0, hC⟩
  let v (N : ℕ) : ℝ :=
    if f N < N then 2 * C * (((2 * (f N : ℝ) + 1) ^ 2) / ((N : ℝ) - (f N : ℝ))) +
      2 * (∑' k : ℤ, if k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ) then 0 else ‖R k‖) ^ 2
    else 0
  have hv_nn (N : ℕ) : 0 ≤ v N := by
    dsimp [v]; split_ifs with hlt
    · have hsub : (0 : ℝ) < (N : ℝ) - (f N : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
      positivity
    · exact le_rfl
  have hv_bound : ∀ᶠ N in atTop,
      ∫ ω, (∑ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ), ‖R k - Rhat N k ω‖) ^ 2 ∂P ≤ v N := by
    filter_upwards [hf.eventually_lt] with N hlt
    let A (N' : ℕ) (k : Fin 1 → ℤ) (ω : Ω) : Matrix (Fin m) (Fin m) ℂ :=
      (realUnbiasedSampleCov (realLinearField M' e') N' k ω).map Complex.ofReal
    have hsum_eq (ω : Ω) :
        (∑ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ), ‖R k - Rhat N k ω‖) =
          ∑ k ∈ lambdaBox 1 (f N), ‖(realCovLag M' k).map Complex.ofReal - A N k ω‖ := by
      refine (Finset.sum_bij (fun (k : Fin 1 → ℤ) _ ↦ k 0)
        (fun k hk ↦ Finset.mem_Icc.mpr (mem_lambdaBox.mp hk 0))
        (fun k₁ _ k₂ _ h ↦ by ext j; rw [Fin.eq_zero j]; exact h)
        (fun k hk ↦ ⟨intToFin1 k, mem_lambdaBox.mpr fun _ ↦ by
          simpa only [intToFin1_apply] using Finset.mem_Icc.mp hk, intToFin1_apply k 0⟩)
        (fun k _ ↦ ?_)).symm
      have hk : intToFin1 (k 0) = k := by ext j; rw [Fin.eq_zero j]; exact intToFin1_apply _ 0
      rw [hdiff_eq, hk]
    let bN : ℝ := ∑' k : Fin 1 → ℤ,
      if k ∈ lambdaBox 1 (f N) then 0 else ‖(realCovLag M' k).map Complex.ofReal‖
    have hbN_nn : 0 ≤ bN := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    have hbN_eq : bN = ∑' k : ℤ,
        if k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ) then 0 else ‖R k‖ := by
      have hmem (k : Fin 1 → ℤ) :
          k ∈ lambdaBox 1 (f N) ↔ k 0 ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ) := by
        rw [mem_lambdaBox, Finset.mem_Icc]
        exact ⟨fun h ↦ h 0, fun h j ↦ by rw [Fin.eq_zero j]; exact h⟩
      dsimp [bN, R]; simp_rw [hmem, frobenius_norm_map_ofReal, hcov_k]
      exact eqv.symm.tsum_eq
        (fun k : ℤ ↦ if k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ) then 0 else ‖realCovLag1D M k‖)
    have hLp_box (k : Fin 1 → ℤ) (_ : k ∈ lambdaBox 1 (f N)) :
        MemLp (fun ω ↦ ‖(realCovLag M' k).map Complex.ofReal - A N k ω‖) 2 P := by
      simp_rw [A, realUnbiasedSampleCov_def]
      exact memLp_norm_sub_realSampleCov hM' he N k ((lagCount 1 N k : ℝ)⁻¹)
    have hS1Lp : MemLp (fun ω ↦
        ∑ k ∈ lambdaBox 1 (f N), ‖(realCovLag M' k).map Complex.ofReal - A N k ω‖) 2 P :=
      memLp_finsetSum _ hLp_box
    have hmono : ∫ ω, (∑ k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ), ‖R k - Rhat N k ω‖) ^ 2 ∂P ≤
        ∫ ω, (∑ k ∈ lambdaBox 1 (f N),
          ‖(realCovLag M' k).map Complex.ofReal - A N k ω‖ + bN) ^ 2 ∂P := by
      simp_rw [hsum_eq]
      refine integral_mono hS1Lp.integrable_sq (hS1Lp.add (memLp_const bN)).integrable_sq
        fun ω ↦ pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by linarith) 2
    have henv := integral_unbiased_envelope_sq_le (P := P) (R := fun k ↦
      (realCovLag M' k).map Complex.ofReal) hC0 hlt hLp_box
      (fun k hk ↦ hC N k (lagCount_pos hk hlt))
    rw [mul_one, pow_one] at henv
    refine hmono.trans (henv.trans_eq ?_)
    simp only [v, hlt, ↓reduceIte, ← hbN_eq]; rfl
  have hrate_v : Tendsto (fun N ↦ (v N + (τ (f N)) ^ 2) / (g N) ^ 2) atTop (𝓝 0) := by
    let K : ℝ := 2 * C + 3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hrate.const_mul K)
      (Filter.Eventually.of_forall fun N ↦ div_nonneg (add_nonneg (hv_nn N) (sq_nonneg _))
        (sq_nonneg _)) ?_
    filter_upwards [hf.eventually_lt] with N hlt
    have hsub : (0 : ℝ) < (N : ℝ) - (f N : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
    let tailN := ∑' k : ℤ, if k ∈ Finset.Icc (-(f N : ℤ)) (f N : ℤ) then 0 else ‖R k‖
    have htail_nn : 0 ≤ tailN := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    have htail_sq : tailN ^ 2 ≤ (τ (f N)) ^ 2 := pow_le_pow_left₀ htail_nn (hτ_R (f N)) 2
    have hvN_le : v N + (τ (f N)) ^ 2 ≤
        K * ((((2 * (f N : ℝ) + 1) ^ 2) / ((N : ℝ) - (f N : ℝ))) + (τ (f N)) ^ 2) := by
      simp only [v, K, hlt, ↓reduceIte]
      have hpos_div : 0 ≤ ((2 * (f N : ℝ) + 1) ^ 2) / ((N : ℝ) - (f N : ℝ)) := by positivity
      change 2 * C * (((2 * (f N : ℝ) + 1) ^ 2) / ((N : ℝ) - (f N : ℝ))) +
        2 * tailN ^ 2 + (τ (f N)) ^ 2 ≤ _
      nlinarith
    calc (v N + (τ (f N)) ^ 2) / (g N) ^ 2
        ≤ (K * ((((2 * (f N : ℝ) + 1) ^ 2) / ((N : ℝ) - (f N : ℝ))) + (τ (f N)) ^ 2)) /
            (g N) ^ 2 := div_le_div_of_nonneg_right hvN_le (sq_nonneg _)
      _ = K * (((((2 * (f N : ℝ) + 1) ^ 2) / ((N : ℝ) - (f N : ℝ))) + (τ (f N)) ^ 2) /
            (g N) ^ 2) := by ring
  exact tendsto_prob_support_recovery_of_threshold hR_sum hc hcoerc hτ_R hLp hv_bound
    hg_pos hg_lim hrate_v

/-- Automatic existence of a slow-vanishing threshold `c = g(N)` for 1D Gaussian linear processes
recovering `graphicalModelGraph (realSpectrum1D M ·)⁻¹` in probability from known covariance tail
decay (`consistency.tex`, lines 418--423). -/
theorem remark4_exists_threshold_graphicalModel_recovery_bias
    {M : ℤ → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable1D M)
    {e : ℤ → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoise1D P e)
    {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f)
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ v : Fin m → ℂ,
      c * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ (realSpectrum1D M θ *ᵥ v)).re)
    {τ : ℕ → ℝ} (hτ_lim : Tendsto τ atTop (𝓝 0))
    (hτ : ∀ n : ℕ,
      (∑' k : ℤ, if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then 0 else ‖realCovLag1D M k‖) ≤ τ n) :
    ∃ g : ℕ → ℝ, (∀ N, 0 < g N) ∧ Tendsto g atTop (𝓝 0) ∧
      Tendsto (fun N ↦ (P {ω |
        thresholdedGraphicalModelGraph
          (fun θ ↦ (realBiasedPeriodogram1D (realLinearProcess1D M e) (f N) N θ ω)⁻¹) (g N) =
          graphicalModelGraph (fun θ ↦ (realSpectrum1D M θ)⁻¹)}).toReal) atTop (𝓝 1) := by
  let r (N : ℕ) : ℝ :=
    (((2 * (f N : ℝ) + 1) ^ 2) / (N : ℝ)) + ((f N : ℝ) / (N : ℝ)) ^ 2 + (τ (f N)) ^ 2
  have hr_nn (N : ℕ) : 0 ≤ r N := by dsimp [r]; positivity
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ ((2 * (f N : ℝ) + 1) ^ 2) / (N : ℝ)) atTop (𝓝 0) := by
      simpa using hf.tendsto_card_lambdaBox_sq_div_pow (d := 1) (by decide)
    have h2 : Tendsto (fun N ↦ ((f N : ℝ) / (N : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using hf.tendsto_div_zero.pow 2
    have h3 : Tendsto (fun N ↦ (τ (f N)) ^ 2) atTop (𝓝 0) := by
      have hf_nat : Tendsto f atTop atTop := tendsto_natCast_atTop_iff.mp hf.tendsto_atTop
      simpa using (hτ_lim.comp hf_nat).pow 2
    simpa [r] using (h1.add h2).add h3
  let w (N : ℕ) : ℝ := r N + 1 / ((N : ℝ) + 1)
  have hw_pos (N : ℕ) : 0 < w N := by
    have h1 := hr_nn N
    have h2 : 0 < 1 / ((N : ℝ) + 1) := by positivity
    dsimp [w]; linarith
  have hw_lim : Tendsto w atTop (𝓝 0) := by
    simpa [w] using hr_lim.add tendsto_one_div_add_atTop_nhds_zero_nat
  let g (N : ℕ) : ℝ := (w N) ^ ((1 : ℝ) / 4)
  have hg_pos (N : ℕ) : 0 < g N := Real.rpow_pos_of_pos (hw_pos N) _
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hc4 : Continuous fun x : ℝ ↦ x ^ ((1 : ℝ) / 4) :=
      Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)
    simpa [Function.comp_def, g, Real.zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0)] using
      (hc4.tendsto 0).comp hw_lim
  have hrate : Tendsto (fun N ↦ r N / (g N) ^ 2) atTop (𝓝 0) := by
    have hw_sqrt : Tendsto (fun N ↦ (w N) ^ ((1 : ℝ) / 2)) atTop (𝓝 0) := by
      have hc2 : Continuous fun x : ℝ ↦ x ^ ((1 : ℝ) / 2) :=
        Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0)] using
        (hc2.tendsto 0).comp hw_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw_sqrt
      (Filter.Eventually.of_forall fun N ↦ div_nonneg (hr_nn N) (sq_nonneg _))
      (Filter.Eventually.of_forall fun N ↦ ?_)
    have hg2 : (g N) ^ 2 = (w N) ^ ((1 : ℝ) / 2) := by
      dsimp [g]; rw [← Real.rpow_natCast ((w N) ^ _), ← Real.rpow_mul (hw_pos N).le]; norm_num
    rw [hg2]
    have hle : r N ≤ w N := by
      dsimp [w]; linarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity]
    calc r N / (w N) ^ ((1 : ℝ) / 2)
        ≤ w N / (w N) ^ ((1 : ℝ) / 2) :=
          div_le_div_of_nonneg_right hle (Real.rpow_nonneg (hw_pos N).le _)
      _ = (w N) ^ ((1 : ℝ) / 2) := by
          nth_rw 1 [← Real.rpow_one (w N)]; rw [← Real.rpow_sub (hw_pos N)]; norm_num
  exact ⟨g, hg_pos, hg_lim, remark4_graphicalModel_recovery_bias hM he hf hc hcoerc hτ
    hg_pos hg_lim hrate⟩

end Remark4GraphicalModels

section Remark4NonVacuity

/-- Concrete 3-node causal 1D filter (`m = 3, p = 3`) realizing a non-empty, non-complete
graphical model (edge `{0, 1}` present, `{0, 2}` absent) for Remark 3 in Subsection 2.2. -/
noncomputable def nondegGraphFilter1D (σ : ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if σ = 0 then !![(1 : ℝ), (1 / 2 : ℝ), 0; 0, (1 : ℝ), 0; 0, 0, (1 : ℝ)] else 0

/-- Intended-domain 3-node instantiation of Remark 3 in Subsection 2.2 on
`(stdGaussianFieldMeasure 1 3)`
with `f(N) = ⌊N^{1/3}⌋`: `graphicalModelGraph` is nontrivial (`Adj 0 1` and `¬ Adj 0 2`) and
recovered in probability by a vanishing threshold `g(N) → 0`. -/
theorem remark4_graphicalModel_recovery_nondeg3Node :
    let G := graphicalModelGraph (fun θ ↦ (realSpectrum1D nondegGraphFilter1D θ)⁻¹)
    G.Adj 0 1 ∧ ¬ G.Adj 0 2 ∧
      ∃ g : ℕ → ℝ, (∀ N, 0 < g N) ∧ Tendsto g atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ ↦ ((stdGaussianFieldMeasure 1 3) {ω |
          thresholdedGraphicalModelGraph
            (fun θ ↦ (realBiasedPeriodogram1D
              (realCausalLinearProcess1D nondegGraphFilter1D
                (fun (t : ℤ) (ω : (Fin 1 → ℤ) × Fin 3 → ℝ) (i : Fin 3) ↦ ω (intToFin1 t, i)))
              (Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 3))) N θ ω)⁻¹) (g N) = G}).toReal)
          atTop (𝓝 1) := by
  intro G
  have hcausal : IsCausalBIBOStable1D nondegGraphFilter1D :=
    ⟨fun σ hσ ↦ by simp [nondegGraphFilter1D, hσ.ne],
      summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun n hn ↦ by
        simp [nondegGraphFilter1D, Finset.mem_singleton.not.mp hn]⟩
  have hcov_zero (k : ℤ) (hk : k ≠ 0) : realCovLag1D nondegGraphFilter1D k = 0 := by
    ext q z; rw [realCovLag1D_apply]
    rw [tsum_eq_single (0 : ℤ) fun σ hσ ↦ by simp [nondegGraphFilter1D, hσ]]
    simp [nondegGraphFilter1D, hk]
  let A0 : Matrix (Fin 3) (Fin 3) ℂ :=
    !![(5 / 4 : ℂ), (1 / 2 : ℂ), 0; (1 / 2 : ℂ), 1, 0; 0, 0, 1]
  have hcov0 : (realCovLag1D nondegGraphFilter1D 0).map Complex.ofReal = A0 := by
    ext q z
    simp only [Matrix.map_apply, realCovLag1D_apply, add_zero]
    rw [tsum_eq_single (0 : ℤ) fun σ hσ ↦ by simp [nondegGraphFilter1D, hσ]]
    fin_cases q <;> fin_cases z <;>
      simp [nondegGraphFilter1D, A0, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hspec (θ : ℝ) : realSpectrum1D nondegGraphFilter1D θ = A0 := by
    rw [realSpectrum1D_def, tsum_eq_single (0 : ℤ) fun k hk ↦ by simp [hcov_zero k hk]]
    simp [hcov0]
  let A0Inv : Matrix (Fin 3) (Fin 3) ℂ :=
    !![(1 : ℂ), -(1 / 2 : ℂ), 0; -(1 / 2 : ℂ), (5 / 4 : ℂ), 0; 0, 0, 1]
  have hA0_mul : A0 * A0Inv = 1 := by
    ext q z; fin_cases q <;> fin_cases z <;>
      simp [A0, A0Inv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hA0_inv : A0⁻¹ = A0Inv := Matrix.inv_eq_right_inv hA0_mul
  have hadj01 : G.Adj 0 1 := by
    refine ⟨by decide, 0, ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩, Or.inl ?_⟩
    dsimp only; rw [hspec 0, hA0_inv]; simp [A0Inv]
  have hnadj02 : ¬ G.Adj 0 2 := by
    rintro ⟨_, θ, _, hor⟩
    dsimp only at hor; rw [hspec θ, hA0_inv] at hor
    rcases hor with h | h <;> apply h <;> simp [A0Inv]
  have hcoerc : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ v : Fin 3 → ℂ,
      (1 / 4 : ℝ) * ∑ i, ‖v i‖ ^ 2 ≤
        (star v ⬝ᵥ (realSpectrum1D nondegGraphFilter1D θ *ᵥ v)).re := by
    intro θ _ v
    rw [hspec θ]
    have hnorm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp only [Fin.sum_univ_three, dotProduct, Matrix.mulVec, A0, Pi.star_apply,
      Complex.star_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hnorm_sq, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    norm_num
    nlinarith [sq_nonneg ((v 0).re + (2 / 3) * (v 1).re),
      sq_nonneg ((v 0).im + (2 / 3) * (v 1).im), sq_nonneg (v 1).re, sq_nonneg (v 1).im,
      sq_nonneg (v 2).re, sq_nonneg (v 2).im]
  have htail : ∀ n : ℕ,
      (∑' k : ℤ, if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then 0
        else ‖realCovLag1D nondegGraphFilter1D k‖) ≤ (0 : ℝ) := fun n ↦ by
    have hz (k : ℤ) : (if k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) then 0
        else ‖realCovLag1D nondegGraphFilter1D k‖) = 0 := by
      split_ifs with hmem
      · rfl
      · exact norm_eq_zero.mpr (hcov_zero k fun h0 ↦ hmem (by subst h0; simp))
    simp_rw [hz, tsum_zero]; exact le_rfl
  rw [realCausalLinearProcess1D_eq_realLinearProcess1D hcausal.1]
  exact ⟨hadj01, hnadj02, remark4_exists_threshold_graphicalModel_recovery_bias
    hcausal.isBIBOStable1D (isStdGaussianWhiteNoise1D_eval 3) isAdmissibleTruncation_cbrt
    (by norm_num) hcoerc tendsto_const_nhds htail⟩

end Remark4NonVacuity

end

end Papers.arxiv_2208_11980
