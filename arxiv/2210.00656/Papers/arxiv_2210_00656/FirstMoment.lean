module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Pittel, "Perfect partitions of a
   random set of integers", arXiv:2210.00656, https://arxiv.org/abs/2210.00656, DOI:
   https://doi.org/10.1017/jpr.2026.10086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00656.CentralAsymptotics
public import Papers.arxiv_2210_00656.PeripheralRegimes

/-!
# First-Moment Phase Transition, Gaussian Asymptotic, and Exponential Growth

This module completes the first-moment analysis in Boris Pittel, *Perfect partitions of a random
set of integers* (`arXiv:2210.00656`), under standard Lean axioms.

Combining the central-union Gaussian asymptotic (`CentralAsymptotics`) with the three-regime and
unrestricted peripheral remainder bounds (`PeripheralRegimes`), we establish:

* **Normalized second-moment coefficient**: `abs_secondMomentCoeff_sub_one_third_le` (`|c_M - 1/3|
  ≤ 1 / M`) and `tendsto_secondMomentCoeff` (`c_M → 1 / 3` as `M → ∞`).
* **Subcritical vanishing**: `tendsto_expectation_perfectPartitionCount_zero_of_subcritical`
  (`𝔼[Z_n] → 0`) and `tendsto_prob_perfectPartitionCount_pos_zero_of_subcritical` (`ℙ(Z_n > 0) → 0`
  via Markov's inequality) whenever `3 ≤ ν`, `M(n) → ∞`, and `n / log M(n) → κ < 2 / log ν`.
* **Supercritical first-moment asymptotic**: both the exact three-regime statement
  `tendsto_expectation_perfectPartitionCount_div_asymptotic` (excluding `κ ∈ {2, 4}` for `ν = 3`
  and `κ = 2(ν - 1)` for `4 ≤ ν`, routed via
  `tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero`) and the unrestricted statement
  `tendsto_expectation_perfectPartitionCount_div_asymptotic_unrestricted` resolving the boundary
  values `κ = 2` (`ν = 3`) and `κ = 2(ν - 1)` (`3 ≤ ν`). Neither formulation requires the redundant
  `M = exp(O(n))` hypothesis.
* **Exponential growth and divergence**: `exists_exp_le_expectation_perfectPartitionCount`,
  `tendsto_expectation_perfectPartitionCount_atTop`, their unrestricted counterparts, and explicit
  boundary corollaries `exists_exp_le_expectation_perfectPartitionCount_boundary` and
  `tendsto_expectation_perfectPartitionCount_atTop_boundary`.
* **Concrete intended-domain witnesses**: sequences `expScaleSeq` (satisfying `M(n) → ∞` and
  `M(n) = exp(O(n))`) across subcritical, supercritical (`ν = 3` and `ν = 4`), boundary (`κ = 2`
  and `κ = 4` for `ν = 3`), and sub-exponential (`M(n) = n + 1`, `n / log M(n) → ∞`) regimes.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.00656`):
* Section 1, lines 108–116 (`Theorem \ref{main}` and following conjecture).
* Section 3, lines 245–276 and 968–1041 (`Theorem \ref{newthm1}`, `\eqref{?}`, `\eqref{clear1}`,
  `\eqref{newclose}`, and following note).
* Section 4, lines 1043–1044 (`ℙ(Z_n > 0) ≤ 𝔼[Z_n] → 0`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2210_00656

/-! ### Normalized second-moment coefficient asymptotic and scale comparison -/

/-- For `1 ≤ M`, the normalized second-moment coefficient satisfies `|c_M - 1 / 3| ≤ 1 / M`. -/
theorem abs_secondMomentCoeff_sub_one_third_le {M : ℕ} (hM : 1 ≤ M) :
    |secondMomentCoeff M - 1 / 3| ≤ 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1M : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hdiff_nn : 0 ≤ secondMomentCoeff M - 1 / 3 := by
    linarith [one_third_le_secondMomentCoeff hM]
  rw [abs_of_nonneg hdiff_nn, secondMomentCoeff_sub_one_third hM]
  rw [div_le_div_iff₀ (by positivity) hM_pos]
  nlinarith

/-- As `M → ∞`, the normalized second-moment coefficient `c_M` converges to `1 / 3`. -/
theorem tendsto_secondMomentCoeff :
    Tendsto secondMomentCoeff atTop (𝓝 (1 / 3 : ℝ)) := by
  have hinv : Tendsto (fun M : ℕ ↦ 1 / 3 + (M : ℝ)⁻¹) atTop (𝓝 (1 / 3 : ℝ)) := by
    simpa only [add_zero, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_add (1 / 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hM
    exact one_third_le_secondMomentCoeff hM
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hle := (abs_le.mp (abs_secondMomentCoeff_sub_one_third_le hM)).2
    linarith [show 1 / (M : ℝ) = (M : ℝ)⁻¹ by exact one_div _]

/-- Along any sequence `M(n) → ∞`, `secondMomentCoeff (M n) → 1 / 3`. -/
theorem tendsto_secondMomentCoeff_comp {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) :
    Tendsto (fun n : ℕ ↦ secondMomentCoeff (M n)) atTop (𝓝 (1 / 3 : ℝ)) :=
  tendsto_secondMomentCoeff.comp hM

private lemma firstMomentAsymptotic_div_mainScale_eq {ν n M : ℕ} (hν : 1 ≤ ν) (hn : 1 ≤ n)
    (hM : 1 ≤ M) :
    firstMomentAsymptotic ν n M / firstMomentMainScale ν n M =
      (ν : ℝ) ^ ((ν : ℝ) - 3 / 2) /
        (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ (((ν : ℝ) - 1) / 2) := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hc_pos : 0 < secondMomentCoeff M := secondMomentCoeff_pos hM
  have hrpow :
      (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M * (n : ℝ)) ^ (((ν : ℝ) - 1) / 2) =
        (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ (((ν : ℝ) - 1) / 2) *
          (n : ℝ) ^ (((ν : ℝ) - 1) / 2) :=
    Real.mul_rpow (by positivity) hn_pos.le
  rw [firstMomentAsymptotic_def, firstMomentMainScale_def, hrpow]
  have h1 : (0 : ℝ) < (ν : ℝ) ^ n := by positivity
  have h2 : (0 : ℝ) < (M : ℝ) ^ (ν - 1) := by positivity
  have h3 : (0 : ℝ) < (n : ℝ) ^ (((ν : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hn_pos _
  have h4 : (0 : ℝ) < (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ (((ν : ℝ) - 1) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  field_simp [h1.ne', h2.ne', h3.ne', h4.ne']

private lemma firstMomentMainScale_div_asymptotic_le {ν n M : ℕ} (hν : 1 ≤ ν) (hn : 1 ≤ n)
    (hM : 1 ≤ M) :
    firstMomentMainScale ν n M / firstMomentAsymptotic ν n M ≤
      (2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2) / (ν : ℝ) ^ ((ν : ℝ) - 3 / 2) := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hc_pos : 0 < secondMomentCoeff M := secondMomentCoeff_pos hM
  have hc_le : secondMomentCoeff M ≤ 1 := secondMomentCoeff_le_one hM
  have hexp_nn : 0 ≤ ((ν : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (ν : ℝ) := Nat.one_le_cast.mpr hν
    linarith
  have hratio :
      firstMomentMainScale ν n M / firstMomentAsymptotic ν n M =
        (2 * Real.pi * (ν : ℝ) * secondMomentCoeff M) ^ (((ν : ℝ) - 1) / 2) /
          (ν : ℝ) ^ ((ν : ℝ) - 3 / 2) := by
    rw [← inv_div, firstMomentAsymptotic_div_mainScale_eq hν hn hM, inv_div]
  rw [hratio]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hν_pos _).le
  refine Real.rpow_le_rpow (by positivity) ?_ hexp_nn
  simpa using mul_le_mul_of_nonneg_left hc_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (ν : ℝ))

private lemma const_mul_firstMomentMainScale_le_asymptotic {ν n M : ℕ} (hν : 1 ≤ ν) (hn : 1 ≤ n)
    (hM : 1 ≤ M) :
    ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2) / (2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2)) *
        firstMomentMainScale ν n M ≤
      firstMomentAsymptotic ν n M := by
  have hA_pos : 0 < firstMomentAsymptotic ν n M := firstMomentAsymptotic_pos hν hn hM
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hC_pos :
      0 < (ν : ℝ) ^ ((ν : ℝ) - 3 / 2) / (2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2) :=
    div_pos (Real.rpow_pos_of_pos hν_pos _) (Real.rpow_pos_of_pos (by positivity) _)
  have hle := firstMomentMainScale_div_asymptotic_le hν hn hM
  have hinv := mul_le_mul_of_nonneg_left hle hC_pos.le
  have hC_eq :
      ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2) / (2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2)) *
        ((2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2) / (ν : ℝ) ^ ((ν : ℝ) - 3 / 2)) = 1 := by
    have h1 : (0 : ℝ) < (ν : ℝ) ^ ((ν : ℝ) - 3 / 2) := Real.rpow_pos_of_pos hν_pos _
    have h2 : (0 : ℝ) < (2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    field_simp [h1.ne', h2.ne']
  rw [hC_eq, mul_div_assoc', div_le_one hA_pos] at hinv
  exact hinv

/-- Along `1 ≤ ν` and `M(n) → ∞`, the ratio `firstMomentAsymptotic / firstMomentMainScale`
converges to the strictly positive constant `ν^(ν - 3/2) / (2π ν / 3)^((ν - 1)/2)`. -/
theorem tendsto_firstMomentAsymptotic_div_mainScale {ν : ℕ} (hν : 1 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) :
    Tendsto (fun n : ℕ ↦ firstMomentAsymptotic ν n (M n) / firstMomentMainScale ν n (M n))
      atTop
      (𝓝 ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2) /
        (2 * Real.pi * (ν : ℝ) * (1 / 3)) ^ (((ν : ℝ) - 1) / 2))) := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  have hc_lim := tendsto_secondMomentCoeff_comp hM
  have hden_base :
      Tendsto (fun n : ℕ ↦ 2 * Real.pi * (ν : ℝ) * secondMomentCoeff (M n)) atTop
        (𝓝 (2 * Real.pi * (ν : ℝ) * (1 / 3))) :=
    hc_lim.const_mul (2 * Real.pi * (ν : ℝ))
  have hden_pos : 0 < 2 * Real.pi * (ν : ℝ) * (1 / 3) := by positivity
  have hden_rpow :
      Tendsto (fun n : ℕ ↦
          (2 * Real.pi * (ν : ℝ) * secondMomentCoeff (M n)) ^ (((ν : ℝ) - 1) / 2))
        atTop (𝓝 ((2 * Real.pi * (ν : ℝ) * (1 / 3)) ^ (((ν : ℝ) - 1) / 2))) :=
    hden_base.rpow_const (Or.inl hden_pos.ne')
  have hquot :
      Tendsto (fun n : ℕ ↦
          (ν : ℝ) ^ ((ν : ℝ) - 3 / 2) /
            (2 * Real.pi * (ν : ℝ) * secondMomentCoeff (M n)) ^ (((ν : ℝ) - 1) / 2))
        atTop
        (𝓝 ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2) /
          (2 * Real.pi * (ν : ℝ) * (1 / 3)) ^ (((ν : ℝ) - 1) / 2))) :=
    tendsto_const_nhds.div hden_rpow (Real.rpow_pos_of_pos hden_pos _).ne'
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1] with n hn1 hMn1
  exact (firstMomentAsymptotic_div_mainScale_eq hν hn1 hMn1).symm

/-! ### Subcritical vanishing of expected count and existence probability -/

/-- Subcritical vanishing of the expected number of perfect partitions: whenever `3 ≤ ν`,
`M(n) → ∞`, and `n / log M(n) → κ < 2 / log ν`, the expectation `𝔼[perfectPartitionCount ν n]`
converges to `0` as `n → ∞`. -/
theorem tendsto_expectation_perfectPartitionCount_zero_of_subcritical {ν : ℕ} (hν : 3 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {κ : ℝ} (hκ : κ < 2 / Real.log (ν : ℝ))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ ↦
      ∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) atTop (𝓝 0) := by
  have hcube0 := tendsto_integral_fourierCube_zero_of_subcritical hν hM hκ hlim
  have hup0 :
      Tendsto (fun n : ℕ ↦
          ((2 * Real.pi) ^ ν)⁻¹ *
            ∫ x in fourierCube ν,
              ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n)
        atTop (𝓝 0) := by
    simpa only [mul_zero] using hcube0.const_mul (((2 * Real.pi) ^ ν)⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup0 ?_ ?_
  · filter_upwards with n
    exact integral_nonneg fun _ ↦ Nat.cast_nonneg _
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hsplit := abs_integral_perfectPartitionCount_sub_setIntegral_le ν hn1 (M n)
      MeasurableSet.empty (Set.empty_subset _)
    simp only [setIntegral_empty, Complex.zero_re, mul_zero, sub_zero, Set.sdiff_empty] at hsplit
    exact (le_abs_self _).trans hsplit

/-- Subcritical vanishing of the existence probability: whenever `3 ≤ ν`, `M(n) → ∞`, and
`n / log M(n) → κ < 2 / log ν`, the probability that a perfect partition exists converges to `0`
as `n → ∞`. -/
theorem tendsto_prob_perfectPartitionCount_pos_zero_of_subcritical {ν : ℕ} (hν : 3 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {κ : ℝ} (hκ : κ < 2 / Real.log (ν : ℝ))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ ↦
      (uniformIccPiMeasure n (M n)).real {X : Fin n → ℤ | 0 < perfectPartitionCount ν n X})
      atTop (𝓝 0) := by
  have hexp0 := tendsto_expectation_perfectPartitionCount_zero_of_subcritical hν hM hκ hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0 ?_ ?_
  · filter_upwards with n
    exact measureReal_nonneg
  · filter_upwards with n
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun X ↦ Nat.cast_nonneg (perfectPartitionCount ν n X))
      (integrable_perfectPartitionCount ν n (M n)) 1
    have hset :
        {X : Fin n → ℤ | 0 < perfectPartitionCount ν n X} =
          {X : Fin n → ℤ | (1 : ℝ) ≤ (perfectPartitionCount ν n X : ℝ)} := by
      ext X
      simp only [Set.mem_ofPred_eq, Nat.one_le_cast]
      omega
    rw [one_mul, ← hset] at hmarkov
    exact hmarkov

/-! ### Supercritical first-moment Gaussian asymptotic -/

private lemma tendsto_log_sq_div_atTop_zero :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      tendsto_log_div_sqrt_nat.pow 2
  refine hsq.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_pow, Real.sq_sqrt hn_pos.le]

private lemma tendsto_expectation_div_asymptotic_of_peripheral_zero {ν : ℕ} (hν : 2 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hper : Tendsto (fun n : ℕ ↦
        (∫ x in reducedPeripheralSet ν n (M n),
          ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n) /
        firstMomentMainScale ν n (M n))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) /
        firstMomentAsymptotic ν n (M n)) atTop (𝓝 1) := by
  have hcent := tendsto_centralUnion_div_firstMomentAsymptotic hν hM
  have hν1 : 1 ≤ ν := by omega
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν1
  let K : ℝ := ((2 * Real.pi) ^ ν)⁻¹ *
    ((2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2) / (ν : ℝ) ^ ((ν : ℝ) - 3 / 2))
  have hK_nn : 0 ≤ K := by positivity
  have hdiff0 :
      Tendsto (fun n : ℕ ↦
          (∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) /
            firstMomentAsymptotic ν n (M n) -
          (((2 * Real.pi) ^ ν)⁻¹ *
            (∫ x in centralUnion ν n (M n),
              (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)) ^ n).re) /
            firstMomentAsymptotic ν n (M n))
        atTop (𝓝 0) := by
    have hup0 :
        Tendsto (fun n : ℕ ↦
            K * ((∫ x in reducedPeripheralSet ν n (M n),
                ‖∫ t, perfectCharKernel ν x t ∂uniformIccMeasure (M n)‖ ^ n) /
              firstMomentMainScale ν n (M n)))
          atTop (𝓝 0) := by
      simpa only [mul_zero] using hper.const_mul K
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hup0)
    have hlog_small :
        Tendsto (fun n : ℕ ↦ (ν : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_log_sq_div_atTop_zero.const_mul (ν : ℝ)
    filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1,
      hlog_small.eventually (gt_mem_nhds (by positivity : 0 < 4 * Real.pi ^ 2))]
      with n hn1 hMn1 hloglt
    have hA_pos : 0 < firstMomentAsymptotic ν n (M n) := firstMomentAsymptotic_pos hν1 hn1 hMn1
    have hM_one : (1 : ℝ) ≤ (M n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (M n : ℝ) := Nat.one_le_cast.mpr hMn1
      nlinarith
    have hsmall :
        (ν : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) < 4 * Real.pi ^ 2 * (M n : ℝ) ^ 2 :=
      lt_of_lt_of_le hloglt (le_mul_of_one_le_right (by positivity) hM_one)
    have hsub := fourierCube_sdiff_centralUnion_subset hν1 hMn1 hsmall
    change fourierCube ν \ centralUnion ν n (M n) ⊆ reducedPeripheralSet ν n (M n) at hsub
    have hint_per :
        ∫ x in fourierCube ν \ centralUnion ν n (M n),
            ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)‖ ^ n ≤
          ∫ x in reducedPeripheralSet ν n (M n),
            ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)‖ ^ n := by
      refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ ↦ by positivity)
        (Filter.Eventually.of_forall hsub)
      exact (integrableOn_fourierCube_of_continuous
        ((continuous_integral_perfectCharKernel ν (M n)).norm.pow n)).mono_set
        (reducedPeripheralSet_subset_fourierCube ν n (M n))
    have hsplit := abs_integral_perfectPartitionCount_sub_setIntegral_le ν hn1 (M n)
      (measurableSet_centralUnion ν n (M n)) (centralUnion_subset_fourierCube ν n (M n))
    have hnorm :
        ‖(∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) /
              firstMomentAsymptotic ν n (M n) -
            (((2 * Real.pi) ^ ν)⁻¹ *
              (∫ x in centralUnion ν n (M n),
                (∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)) ^ n).re) /
              firstMomentAsymptotic ν n (M n)‖ ≤
          ((2 * Real.pi) ^ ν)⁻¹ *
            ((∫ x in reducedPeripheralSet ν n (M n),
                ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)‖ ^ n) /
              firstMomentAsymptotic ν n (M n)) := by
      rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hA_pos]
      refine (div_le_div_of_nonneg_right
        (hsplit.trans (mul_le_mul_of_nonneg_left hint_per (by positivity))) hA_pos.le).trans_eq ?_
      ring
    have hrhs_le :
        ((2 * Real.pi) ^ ν)⁻¹ *
            ((∫ x in reducedPeripheralSet ν n (M n),
                ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)‖ ^ n) /
              firstMomentAsymptotic ν n (M n)) ≤
          K * ((∫ x in reducedPeripheralSet ν n (M n),
                ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)‖ ^ n) /
              firstMomentMainScale ν n (M n)) := by
      have hS_pos : 0 < firstMomentMainScale ν n (M n) := by
        rw [firstMomentMainScale_def]
        have hM_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr hMn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        positivity
      have hint_nn :
          0 ≤ ∫ x in reducedPeripheralSet ν n (M n),
            ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)‖ ^ n :=
        setIntegral_nonneg (measurableSet_reducedPeripheralSet ν n (M n)) fun _ _ ↦ by positivity
      have hratio_le := firstMomentMainScale_div_asymptotic_le hν1 hn1 hMn1
      have hfactor :
          ((2 * Real.pi) ^ ν)⁻¹ *
              ((∫ x in reducedPeripheralSet ν n (M n),
                  ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)‖ ^ n) /
                firstMomentAsymptotic ν n (M n)) =
            ((2 * Real.pi) ^ ν)⁻¹ *
              ((∫ x in reducedPeripheralSet ν n (M n),
                  ‖∫ η, perfectCharKernel ν x η ∂uniformIccMeasure (M n)‖ ^ n) /
                firstMomentMainScale ν n (M n)) *
              (firstMomentMainScale ν n (M n) / firstMomentAsymptotic ν n (M n)) := by
        field_simp [hA_pos.ne', hS_pos.ne']
      rw [hfactor]
      refine (mul_le_mul_of_nonneg_left hratio_le (by positivity)).trans_eq ?_
      simp only [K]
      ring
    exact hnorm.trans hrhs_le
  simpa only [sub_add_cancel, zero_add] using hdiff0.add hcent

/-- Unrestricted supercritical first-moment asymptotic: assuming only `M(n) → ∞`, `𝔼[Z_n]` is
asymptotic to `firstMomentAsymptotic ν n (M n)` across all `κ > 2 / log 3` (`ν = 3`, including
`κ ∈ {2, 4}`), all `κ > 2 / criticalEta ν` (`4 ≤ ν`, including `κ = 2(ν - 1)`), and
`n / log M(n) → ∞` (`3 ≤ ν`). -/
theorem tendsto_expectation_perfectPartitionCount_div_asymptotic_unrestricted {ν : ℕ}
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, ((ν = 3 ∧ 2 / Real.log 3 < κ) ∨ (4 ≤ ν ∧ 2 / criticalEta ν < κ)) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      (3 ≤ ν ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)) :
    Tendsto (fun n : ℕ ↦
      (∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) /
        firstMomentAsymptotic ν n (M n)) atTop (𝓝 1) := by
  have hν2 : 2 ≤ ν := by
    rcases hreg with ⟨_, (⟨rfl, _⟩ | ⟨hν4, _⟩), _⟩ | ⟨hν3, _⟩ <;> omega
  exact tendsto_expectation_div_asymptotic_of_peripheral_zero hν2 hM
    (tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero_unrestricted hM hreg)

/-- Three-regime supercritical first-moment asymptotic, routed via
`tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero` across:
(a) `ν = 3` and `κ ∈ (2 / log 3, ∞) \ {2, 4}`,
(b) `4 ≤ ν` and `κ ∈ (2 / criticalEta ν, ∞) \ {2(ν - 1)}`, and
(c) `3 ≤ ν` and `n / log M(n) → ∞`, assuming only `M(n) → ∞`. -/
theorem tendsto_expectation_perfectPartitionCount_div_asymptotic {ν : ℕ} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ ∈ Set.Ioi (2 / Real.log 3) \ ({2, 4} : Set ℝ),
        ν = 3 ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      (∃ κ ∈ Set.Ioi (2 / criticalEta ν) \ ({2 * ((ν : ℝ) - 1)} : Set ℝ),
        4 ≤ ν ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      (3 ≤ ν ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)) :
    Tendsto (fun n : ℕ ↦
      (∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) /
        firstMomentAsymptotic ν n (M n)) atTop (𝓝 1) := by
  have hν2 : 2 ≤ ν := by
    rcases hreg with ⟨_, _, rfl, _⟩ | ⟨_, _, hν4, _⟩ | ⟨hν3, _⟩ <;> omega
  exact tendsto_expectation_div_asymptotic_of_peripheral_zero hν2 hM
    (tendsto_reducedPeripheralSet_div_firstMomentMainScale_zero hM hreg)

/-- Supercritical first-moment asymptotic for `ν = 3` across `(2 / log 3, ∞) \ {2, 4}`. -/
theorem tendsto_expectation_perfectPartitionCount_div_asymptotic_three {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {κ : ℝ}
    (hκ : κ ∈ Set.Ioi (2 / Real.log 3) \ ({2, 4} : Set ℝ))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ ↦
      (∫ X, (perfectPartitionCount 3 n X : ℝ) ∂uniformIccPiMeasure n (M n)) /
        firstMomentAsymptotic 3 n (M n)) atTop (𝓝 1) :=
  tendsto_expectation_perfectPartitionCount_div_asymptotic hM (Or.inl ⟨κ, hκ, rfl, hlim⟩)

/-- Supercritical first-moment asymptotic for `4 ≤ ν` across
`(2 / criticalEta ν, ∞) \ {2(ν - 1)}`. -/
theorem tendsto_expectation_perfectPartitionCount_div_asymptotic_ge_four {ν : ℕ} (hν : 4 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {κ : ℝ}
    (hκ : κ ∈ Set.Ioi (2 / criticalEta ν) \ ({2 * ((ν : ℝ) - 1)} : Set ℝ))
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ ↦
      (∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) /
        firstMomentAsymptotic ν n (M n)) atTop (𝓝 1) :=
  tendsto_expectation_perfectPartitionCount_div_asymptotic hM
    (Or.inr (Or.inl ⟨κ, hκ, hν, hlim⟩))

/-- Supercritical first-moment asymptotic with the limiting normalized second moment `1 / 3`
replacing `secondMomentCoeff (M n)`. -/
theorem tendsto_expectation_perfectPartitionCount_div_limit_form {ν : ℕ} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, ((ν = 3 ∧ 2 / Real.log 3 < κ) ∨ (4 ≤ ν ∧ 2 / criticalEta ν < κ)) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      (3 ≤ ν ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)) :
    Tendsto (fun n : ℕ ↦
      (∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) /
        (((ν : ℝ) ^ n / (M n : ℝ) ^ (ν - 1)) *
          ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2) /
            (2 * Real.pi * (ν : ℝ) * (1 / 3) * (n : ℝ)) ^ (((ν : ℝ) - 1) / 2))))
      atTop (𝓝 1) := by
  have hν1 : 1 ≤ ν := by
    rcases hreg with ⟨_, (⟨rfl, _⟩ | ⟨hν4, _⟩), _⟩ | ⟨hν3, _⟩ <;> omega
  have hmain := tendsto_expectation_perfectPartitionCount_div_asymptotic_unrestricted hM hreg
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν1
  have hbase_pos : 0 < 2 * Real.pi * (ν : ℝ) * (1 / 3) := by positivity
  have hc_ratio :
      Tendsto (fun n : ℕ ↦
          ((2 * Real.pi * (ν : ℝ) * (1 / 3)) /
            (2 * Real.pi * (ν : ℝ) * secondMomentCoeff (M n))) ^ (((ν : ℝ) - 1) / 2))
        atTop (𝓝 1) := by
    have hdiv1 :
        Tendsto (fun n : ℕ ↦
            (2 * Real.pi * (ν : ℝ) * (1 / 3)) /
              (2 * Real.pi * (ν : ℝ) * secondMomentCoeff (M n)))
          atTop (𝓝 1) := by
      have hden := (tendsto_secondMomentCoeff_comp hM).const_mul (2 * Real.pi * (ν : ℝ))
      simpa only [Pi.div_def, div_self hbase_pos.ne'] using
        (tendsto_const_nhds (x := 2 * Real.pi * (ν : ℝ) * (1 / 3))).div hden hbase_pos.ne'
    simpa only [Real.one_rpow] using hdiv1.rpow_const (Or.inl one_ne_zero)
  refine ((hmain.mul hc_ratio).congr' ?_).trans (by simp)
  filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1] with n hn1 hMn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hM_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr hMn1
  have hc_pos : 0 < secondMomentCoeff (M n) := secondMomentCoeff_pos hMn1
  rw [firstMomentAsymptotic_def]
  have hr1 :
      (2 * Real.pi * (ν : ℝ) * secondMomentCoeff (M n) * (n : ℝ)) ^ (((ν : ℝ) - 1) / 2) =
        (2 * Real.pi * (ν : ℝ) * secondMomentCoeff (M n)) ^ (((ν : ℝ) - 1) / 2) *
          (n : ℝ) ^ (((ν : ℝ) - 1) / 2) :=
    Real.mul_rpow (by positivity) hn_pos.le
  have hr2 :
      (2 * Real.pi * (ν : ℝ) * (1 / 3) * (n : ℝ)) ^ (((ν : ℝ) - 1) / 2) =
        (2 * Real.pi * (ν : ℝ) * (1 / 3)) ^ (((ν : ℝ) - 1) / 2) *
          (n : ℝ) ^ (((ν : ℝ) - 1) / 2) :=
    Real.mul_rpow (by positivity) hn_pos.le
  have hdiv_rpow :
      ((2 * Real.pi * (ν : ℝ) * (1 / 3)) /
          (2 * Real.pi * (ν : ℝ) * secondMomentCoeff (M n))) ^ (((ν : ℝ) - 1) / 2) =
        (2 * Real.pi * (ν : ℝ) * (1 / 3)) ^ (((ν : ℝ) - 1) / 2) /
          (2 * Real.pi * (ν : ℝ) * secondMomentCoeff (M n)) ^ (((ν : ℝ) - 1) / 2) :=
    Real.div_rpow (by positivity) (by positivity) _
  rw [hr1, hr2, hdiv_rpow]
  have h01 : (0 : ℝ) < (ν : ℝ) ^ n := by positivity
  have h02 : (0 : ℝ) < (M n : ℝ) ^ (ν - 1) := by positivity
  have h03 : (0 : ℝ) < (ν : ℝ) ^ ((ν : ℝ) - 3 / 2) := Real.rpow_pos_of_pos hν_pos _
  have h04 : (0 : ℝ) < (n : ℝ) ^ (((ν : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hn_pos _
  have h05 : (0 : ℝ) < (2 * Real.pi * (ν : ℝ) * (1 / 3)) ^ (((ν : ℝ) - 1) / 2) :=
    Real.rpow_pos_of_pos hbase_pos _
  have h06 :
      (0 : ℝ) < (2 * Real.pi * (ν : ℝ) * secondMomentCoeff (M n)) ^ (((ν : ℝ) - 1) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  field_simp [h01.ne', h02.ne', h03.ne', h04.ne', h05.ne', h06.ne']

/-! ### Exponential growth and divergence to infinity -/

private lemma exists_exp_le_expectation_of_asymptotic_and_scale {ν : ℕ} (hν : 1 ≤ ν)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hdiv : Tendsto (fun n : ℕ ↦
      (∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) /
        firstMomentAsymptotic ν n (M n)) atTop (𝓝 1))
    (hexp : ∃ c₀ > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (c₀ * (n : ℝ)) ≤ firstMomentMainScale ν n (M n)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (c * (n : ℝ)) ≤
        ∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n) := by
  obtain ⟨c₀, hc₀_pos, hscale⟩ := hexp
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
  let C : ℝ := (1 / 2 : ℝ) *
    ((ν : ℝ) ^ ((ν : ℝ) - 3 / 2) / (2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2))
  have hC_pos : 0 < C := by
    refine mul_pos (by norm_num) (div_pos (Real.rpow_pos_of_pos hν_pos _)
      (Real.rpow_pos_of_pos (by positivity) _))
  have hhalf : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) ≤
        (∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) /
          firstMomentAsymptotic ν n (M n) :=
    hdiv.eventually (eventually_ge_nhds (by norm_num))
  have hexp_large : ∀ᶠ n : ℕ in atTop, C⁻¹ ≤ Real.exp ((c₀ / 2) * (n : ℝ)) :=
    (Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (half_pos hc₀_pos) tendsto_natCast_atTop_atTop)).eventually_ge_atTop
      C⁻¹
  refine ⟨c₀ / 2, half_pos hc₀_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hM.eventually_ge_atTop 1, hhalf, hscale, hexp_large]
    with n hn1 hMn1 hratio hmain hbig
  have hA_pos : 0 < firstMomentAsymptotic ν n (M n) := firstMomentAsymptotic_pos hν hn1 hMn1
  have hE_ge : (1 / 2 : ℝ) * firstMomentAsymptotic ν n (M n) ≤
      ∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n) :=
    (le_div_iff₀ hA_pos).mp hratio
  have hC_main : C * firstMomentMainScale ν n (M n) ≤
      (1 / 2 : ℝ) * firstMomentAsymptotic ν n (M n) := by
    rw [show C * firstMomentMainScale ν n (M n) =
      (1 / 2 : ℝ) * (((ν : ℝ) ^ ((ν : ℝ) - 3 / 2) /
        (2 * Real.pi * (ν : ℝ)) ^ (((ν : ℝ) - 1) / 2)) *
        firstMomentMainScale ν n (M n)) by simp only [C]; ring]
    exact mul_le_mul_of_nonneg_left (const_mul_firstMomentMainScale_le_asymptotic hν hn1 hMn1)
      (by norm_num)
  have h1_le_Cexp : 1 ≤ C * Real.exp ((c₀ / 2) * (n : ℝ)) := by
    simpa [mul_inv_cancel₀ hC_pos.ne'] using mul_le_mul_of_nonneg_left hbig hC_pos.le
  calc
    Real.exp ((c₀ / 2) * (n : ℝ)) = 1 * Real.exp ((c₀ / 2) * (n : ℝ)) := (one_mul _).symm
    _ ≤ (C * Real.exp ((c₀ / 2) * (n : ℝ))) * Real.exp ((c₀ / 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right h1_le_Cexp (Real.exp_pos _).le
    _ = C * Real.exp (c₀ * (n : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ C * firstMomentMainScale ν n (M n) := mul_le_mul_of_nonneg_left hmain hC_pos.le
    _ ≤ ∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n) :=
      hC_main.trans hE_ge

/-- Unrestricted exponential lower bound for `𝔼[perfectPartitionCount ν n]`: assuming only
`M(n) → ∞`, `𝔼[Z_n]` grows at least exponentially fast in `n` across all supercritical finite
limits (including the boundaries `κ ∈ {2, 4}` for `ν = 3` and `κ = 2(ν - 1)` for `4 ≤ ν`) as well
as `n / log M(n) → ∞`. -/
theorem exists_exp_le_expectation_perfectPartitionCount_unrestricted {ν : ℕ} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, ((ν = 3 ∧ 2 / Real.log 3 < κ) ∨ (4 ≤ ν ∧ 2 / criticalEta ν < κ)) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      (3 ≤ ν ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (c * (n : ℝ)) ≤
        ∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n) := by
  have hν1 : 1 ≤ ν := by
    rcases hreg with ⟨_, (⟨rfl, _⟩ | ⟨hν4, _⟩), _⟩ | ⟨hν3, _⟩ <;> omega
  have hdiv := tendsto_expectation_perfectPartitionCount_div_asymptotic_unrestricted hM hreg
  have hexp : ∃ c₀ > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (c₀ * (n : ℝ)) ≤ firstMomentMainScale ν n (M n) := by
    rcases hreg with ⟨κ, hcase, hlim⟩ | ⟨hν3, hlim⟩
    · exact exists_exp_le_firstMomentMainScale hM hcase hlim
    · exact exists_exp_le_firstMomentMainScale_of_atTop (by omega) hM hlim
  exact exists_exp_le_expectation_of_asymptotic_and_scale hν1 hM hdiv hexp

/-- Exponential lower bound for `𝔼[perfectPartitionCount ν n]` in the exact three-regime
supercritical formulation (`κ ∈ (2 / log 3, ∞) \ {2, 4}` for `ν = 3`,
`κ ∈ (2 / criticalEta ν, ∞) \ {2(ν - 1)}` for `4 ≤ ν`, or `n / log M(n) → ∞` for `3 ≤ ν`),
assuming only `M(n) → ∞`. -/
theorem exists_exp_le_expectation_perfectPartitionCount {ν : ℕ} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ ∈ Set.Ioi (2 / Real.log 3) \ ({2, 4} : Set ℝ),
        ν = 3 ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      (∃ κ ∈ Set.Ioi (2 / criticalEta ν) \ ({2 * ((ν : ℝ) - 1)} : Set ℝ),
        4 ≤ ν ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      (3 ≤ ν ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (c * (n : ℝ)) ≤
        ∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n) := by
  have hν1 : 1 ≤ ν := by
    rcases hreg with ⟨_, _, rfl, _⟩ | ⟨_, _, hν4, _⟩ | ⟨hν3, _⟩ <;> omega
  have hdiv := tendsto_expectation_perfectPartitionCount_div_asymptotic hM hreg
  have hexp : ∃ c₀ > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (c₀ * (n : ℝ)) ≤ firstMomentMainScale ν n (M n) := by
    rcases hreg with ⟨κ, hκ, rfl, hlim⟩ | ⟨κ, hκ, hν4, hlim⟩ | ⟨hν3, hlim⟩
    · exact exists_exp_le_firstMomentMainScale hM (Or.inl ⟨rfl, hκ.1⟩) hlim
    · exact exists_exp_le_firstMomentMainScale hM (Or.inr ⟨hν4, hκ.1⟩) hlim
    · exact exists_exp_le_firstMomentMainScale_of_atTop (by omega) hM hlim
  exact exists_exp_le_expectation_of_asymptotic_and_scale hν1 hM hdiv hexp

/-- Unrestricted divergence `𝔼[perfectPartitionCount ν n] → ∞` across all supercritical finite
limits (including boundary ratios) and `n / log M(n) → ∞`. -/
theorem tendsto_expectation_perfectPartitionCount_atTop_unrestricted {ν : ℕ} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ : ℝ, ((ν = 3 ∧ 2 / Real.log 3 < κ) ∨ (4 ≤ ν ∧ 2 / criticalEta ν < κ)) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      (3 ≤ ν ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)) :
    Tendsto (fun n : ℕ ↦
      ∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) atTop atTop := by
  obtain ⟨c, hc_pos, hle⟩ := exists_exp_le_expectation_perfectPartitionCount_unrestricted hM hreg
  exact tendsto_atTop_mono' atTop hle
    (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop))

/-- Divergence `𝔼[perfectPartitionCount ν n] → ∞` in the exact three-regime supercritical
formulation, assuming only `M(n) → ∞`. -/
theorem tendsto_expectation_perfectPartitionCount_atTop {ν : ℕ} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hreg : (∃ κ ∈ Set.Ioi (2 / Real.log 3) \ ({2, 4} : Set ℝ),
        ν = 3 ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      (∃ κ ∈ Set.Ioi (2 / criticalEta ν) \ ({2 * ((ν : ℝ) - 1)} : Set ℝ),
        4 ≤ ν ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ)) ∨
      (3 ≤ ν ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop atTop)) :
    Tendsto (fun n : ℕ ↦
      ∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) atTop atTop := by
  obtain ⟨c, hc_pos, hle⟩ := exists_exp_le_expectation_perfectPartitionCount hM hreg
  exact tendsto_atTop_mono' atTop hle
    (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop))

private lemma two_div_log_three_lt_two : 2 / Real.log (3 : ℝ) < 2 := by
  have h1 := sub_one_div_two_log_three_lt_one
  have hlog_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have h1_lt_log : 1 < Real.log (3 : ℝ) := by
    rw [show ((3 : ℝ) - 1) / (2 * Real.log (3 : ℝ)) = 1 / Real.log (3 : ℝ) by ring] at h1
    exact (div_lt_one hlog_pos).mp h1
  exact (div_lt_iff₀ hlog_pos).mpr (by linarith)

private lemma one_lt_two_div_log_three : (1 : ℝ) < 2 / Real.log (3 : ℝ) := by
  have he2 : (2 : ℝ) < Real.exp 1 := by
    simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  have h3_lt : (3 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
    nlinarith
  have hlog3_lt : Real.log 3 < 2 := by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h3_lt
  exact (one_lt_div (Real.log_pos (by norm_num))).mpr hlog3_lt

private lemma boundary_regime_mem_unrestricted {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hbdy : (ν = 3 ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 2)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 (2 * ((ν : ℝ) - 1)))) :
    ∃ κ : ℝ, ((ν = 3 ∧ 2 / Real.log 3 < κ) ∨ (4 ≤ ν ∧ 2 / criticalEta ν < κ)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 κ) := by
  rcases hbdy with ⟨rfl, hlim⟩ | hlim
  · exact ⟨2, Or.inl ⟨rfl, two_div_log_three_lt_two⟩, hlim⟩
  · rcases eq_or_lt_of_le hν with rfl | hν4
    · exact ⟨2 * ((3 : ℝ) - 1), Or.inl ⟨rfl, by linarith [two_div_log_three_lt_two]⟩, hlim⟩
    · exact ⟨2 * ((ν : ℝ) - 1), Or.inr ⟨hν4, two_div_criticalEta_lt_two_mul_sub_one hν4⟩, hlim⟩

/-- Resolution of the boundary transition cases (`κ = 2` for `ν = 3`, and `κ = 2(ν - 1)` for
`3 ≤ ν`): `𝔼[perfectPartitionCount ν n]` grows exponentially fast whenever `M(n) → ∞`. -/
theorem exists_exp_le_expectation_perfectPartitionCount_boundary {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hbdy : (ν = 3 ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 2)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 (2 * ((ν : ℝ) - 1)))) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (c * (n : ℝ)) ≤
        ∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n) :=
  exists_exp_le_expectation_perfectPartitionCount_unrestricted hM
    (Or.inl (boundary_regime_mem_unrestricted hν hbdy))

/-- Resolution of the boundary transition cases (`κ = 2` for `ν = 3`, and `κ = 2(ν - 1)` for
`3 ≤ ν`): `𝔼[perfectPartitionCount ν n] → ∞` whenever `M(n) → ∞`. -/
theorem tendsto_expectation_perfectPartitionCount_atTop_boundary {ν : ℕ} (hν : 3 ≤ ν) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop)
    (hbdy : (ν = 3 ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 2)) ∨
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (M n : ℝ)) atTop (𝓝 (2 * ((ν : ℝ) - 1)))) :
    Tendsto (fun n : ℕ ↦
      ∫ X, (perfectPartitionCount ν n X : ℝ) ∂uniformIccPiMeasure n (M n)) atTop atTop :=
  tendsto_expectation_perfectPartitionCount_atTop_unrestricted hM
    (Or.inl (boundary_regime_mem_unrestricted hν hbdy))

/-! ### Concrete intended-domain sequence witnesses -/

/-- Concrete intended-domain witness for the subcritical regime (`ν = 3`, `M = expScaleSeq 1`):
`M(n) → ∞`, `M(n) = exp(O(n))`, `n / log M(n) → 1 < 2 / log 3`, `𝔼[Z_n] → 0`, and
`ℙ(Z_n > 0) → 0`. -/
theorem subcritical_firstMoment_witness_three :
    Tendsto (expScaleSeq 1) atTop atTop ∧
      (∃ C > 0, ∀ᶠ n : ℕ in atTop, (expScaleSeq 1 n : ℝ) ≤ Real.exp (C * (n : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq 1 n : ℝ)) atTop (𝓝 1) ∧
      (1 : ℝ) < 2 / Real.log 3 ∧
      Tendsto (fun n : ℕ ↦
        ∫ X, (perfectPartitionCount 3 n X : ℝ) ∂uniformIccPiMeasure n (expScaleSeq 1 n))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        (uniformIccPiMeasure n (expScaleSeq 1 n)).real
          {X : Fin n → ℤ | 0 < perfectPartitionCount 3 n X}) atTop (𝓝 0) := by
  have hM : Tendsto (expScaleSeq 1) atTop atTop := tendsto_expScaleSeq_atTop one_pos
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq 1 n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_div_log_expScaleSeq one_pos
  have hκ : (1 : ℝ) < 2 / Real.log 3 := one_lt_two_div_log_three
  exact ⟨hM, exists_exp_bound_expScaleSeq one_pos, hlim, hκ,
    tendsto_expectation_perfectPartitionCount_zero_of_subcritical (by decide : 3 ≤ 3) hM hκ hlim,
    tendsto_prob_perfectPartitionCount_pos_zero_of_subcritical (by decide : 3 ≤ 3) hM hκ hlim⟩

/-- Concrete intended-domain witness for the supercritical `ν = 3` regime
(`M = expScaleSeq (1 / 3)`): `M(n) → ∞`, `M(n) = exp(O(n))`, `n / log M(n) → 3`,
`𝔼[Z_n] / firstMomentAsymptotic → 1`, `𝔼[Z_n]` grows exponentially in `n`, and `𝔼[Z_n] → ∞`. -/
theorem supercritical_firstMoment_witness_three :
    Tendsto (expScaleSeq (1 / 3)) atTop atTop ∧
      (∃ C > 0, ∀ᶠ n : ℕ in atTop, (expScaleSeq (1 / 3) n : ℝ) ≤ Real.exp (C * (n : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq (1 / 3) n : ℝ)) atTop (𝓝 3) ∧
      Tendsto (fun n : ℕ ↦
        (∫ X, (perfectPartitionCount 3 n X : ℝ) ∂uniformIccPiMeasure n (expScaleSeq (1 / 3) n)) /
          firstMomentAsymptotic 3 n (expScaleSeq (1 / 3) n)) atTop (𝓝 1) ∧
      (∃ c > 0, ∀ᶠ n : ℕ in atTop, Real.exp (c * (n : ℝ)) ≤
        ∫ X, (perfectPartitionCount 3 n X : ℝ) ∂uniformIccPiMeasure n (expScaleSeq (1 / 3) n)) ∧
      Tendsto (fun n : ℕ ↦
        ∫ X, (perfectPartitionCount 3 n X : ℝ) ∂uniformIccPiMeasure n (expScaleSeq (1 / 3) n))
        atTop atTop := by
  have hα : (0 : ℝ) < 1 / 3 := by norm_num
  have hM : Tendsto (expScaleSeq (1 / 3)) atTop atTop := tendsto_expScaleSeq_atTop hα
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq (1 / 3) n : ℝ)) atTop (𝓝 3) := by
    simpa using tendsto_div_log_expScaleSeq hα
  have hκ : (3 : ℝ) ∈ Set.Ioi (2 / Real.log 3) \ ({2, 4} : Set ℝ) :=
    ⟨Set.mem_Ioi.mpr (by linarith [two_div_log_three_lt_two]), by norm_num⟩
  have hreg :
      (∃ κ ∈ Set.Ioi (2 / Real.log 3) \ ({2, 4} : Set ℝ),
        (3 : ℕ) = 3 ∧
          Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq (1 / 3) n : ℝ)) atTop (𝓝 κ)) ∨
      (∃ κ ∈ Set.Ioi (2 / criticalEta 3) \ ({2 * ((3 : ℝ) - 1)} : Set ℝ),
        4 ≤ (3 : ℕ) ∧
          Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq (1 / 3) n : ℝ)) atTop (𝓝 κ)) ∨
      (3 ≤ (3 : ℕ) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq (1 / 3) n : ℝ)) atTop atTop) :=
    Or.inl ⟨3, hκ, rfl, hlim⟩
  exact ⟨hM, exists_exp_bound_expScaleSeq hα, hlim,
    tendsto_expectation_perfectPartitionCount_div_asymptotic hM hreg,
    exists_exp_le_expectation_perfectPartitionCount hM hreg,
    tendsto_expectation_perfectPartitionCount_atTop hM hreg⟩

/-- Concrete intended-domain witness for the supercritical `ν = 4` regime
(`M = expScaleSeq (1 / 8)`): `M(n) → ∞`, `M(n) = exp(O(n))`, `n / log M(n) → 8`,
`𝔼[Z_n] / firstMomentAsymptotic → 1`, `𝔼[Z_n]` grows exponentially in `n`, and `𝔼[Z_n] → ∞`. -/
theorem supercritical_firstMoment_witness_four :
    Tendsto (expScaleSeq (1 / 8)) atTop atTop ∧
      (∃ C > 0, ∀ᶠ n : ℕ in atTop, (expScaleSeq (1 / 8) n : ℝ) ≤ Real.exp (C * (n : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq (1 / 8) n : ℝ)) atTop (𝓝 8) ∧
      Tendsto (fun n : ℕ ↦
        (∫ X, (perfectPartitionCount 4 n X : ℝ) ∂uniformIccPiMeasure n (expScaleSeq (1 / 8) n)) /
          firstMomentAsymptotic 4 n (expScaleSeq (1 / 8) n)) atTop (𝓝 1) ∧
      (∃ c > 0, ∀ᶠ n : ℕ in atTop, Real.exp (c * (n : ℝ)) ≤
        ∫ X, (perfectPartitionCount 4 n X : ℝ) ∂uniformIccPiMeasure n (expScaleSeq (1 / 8) n)) ∧
      Tendsto (fun n : ℕ ↦
        ∫ X, (perfectPartitionCount 4 n X : ℝ) ∂uniformIccPiMeasure n (expScaleSeq (1 / 8) n))
        atTop atTop := by
  have hα : (0 : ℝ) < 1 / 8 := by norm_num
  have hM : Tendsto (expScaleSeq (1 / 8)) atTop atTop := tendsto_expScaleSeq_atTop hα
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq (1 / 8) n : ℝ)) atTop (𝓝 8) := by
    simpa using tendsto_div_log_expScaleSeq hα
  have hlt6 := two_div_criticalEta_lt_two_mul_sub_one (by decide : 4 ≤ 4)
  push_cast at hlt6
  have hκ : (8 : ℝ) ∈ Set.Ioi (2 / criticalEta 4) \ ({2 * ((4 : ℝ) - 1)} : Set ℝ) :=
    ⟨Set.mem_Ioi.mpr (by linarith), by norm_num⟩
  have hreg :
      (∃ κ ∈ Set.Ioi (2 / Real.log 3) \ ({2, 4} : Set ℝ),
        (4 : ℕ) = 3 ∧
          Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq (1 / 8) n : ℝ)) atTop (𝓝 κ)) ∨
      (∃ κ ∈ Set.Ioi (2 / criticalEta 4) \ ({2 * ((4 : ℝ) - 1)} : Set ℝ),
        4 ≤ (4 : ℕ) ∧
          Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq (1 / 8) n : ℝ)) atTop (𝓝 κ)) ∨
      (3 ≤ (4 : ℕ) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq (1 / 8) n : ℝ)) atTop atTop) :=
    Or.inr (Or.inl ⟨8, hκ, by decide, hlim⟩)
  exact ⟨hM, exists_exp_bound_expScaleSeq hα, hlim,
    tendsto_expectation_perfectPartitionCount_div_asymptotic hM hreg,
    exists_exp_le_expectation_perfectPartitionCount hM hreg,
    tendsto_expectation_perfectPartitionCount_atTop hM hreg⟩

/-- Concrete intended-domain witness for the conjectured `ν = 3, κ = 2` boundary
(`M = expScaleSeq (1 / 2)`): `M(n) → ∞`, `M(n) = exp(O(n))`, `n / log M(n) → 2`,
`𝔼[Z_n] / firstMomentAsymptotic → 1`, `𝔼[Z_n]` grows exponentially in `n`, and `𝔼[Z_n] → ∞`. -/
theorem boundary_firstMoment_witness_three :
    Tendsto (expScaleSeq (1 / 2)) atTop atTop ∧
      (∃ C > 0, ∀ᶠ n : ℕ in atTop, (expScaleSeq (1 / 2) n : ℝ) ≤ Real.exp (C * (n : ℝ))) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq (1 / 2) n : ℝ)) atTop (𝓝 2) ∧
      Tendsto (fun n : ℕ ↦
        (∫ X, (perfectPartitionCount 3 n X : ℝ) ∂uniformIccPiMeasure n (expScaleSeq (1 / 2) n)) /
          firstMomentAsymptotic 3 n (expScaleSeq (1 / 2) n)) atTop (𝓝 1) ∧
      (∃ c > 0, ∀ᶠ n : ℕ in atTop, Real.exp (c * (n : ℝ)) ≤
        ∫ X, (perfectPartitionCount 3 n X : ℝ) ∂uniformIccPiMeasure n (expScaleSeq (1 / 2) n)) ∧
      Tendsto (fun n : ℕ ↦
        ∫ X, (perfectPartitionCount 3 n X : ℝ) ∂uniformIccPiMeasure n (expScaleSeq (1 / 2) n))
        atTop atTop := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hM : Tendsto (expScaleSeq (1 / 2)) atTop atTop := tendsto_expScaleSeq_atTop hα
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq (1 / 2) n : ℝ)) atTop (𝓝 2) := by
    simpa using tendsto_div_log_expScaleSeq hα
  have hreg :
      (∃ κ : ℝ, (((3 : ℕ) = 3 ∧ 2 / Real.log 3 < κ) ∨ (4 ≤ (3 : ℕ) ∧ 2 / criticalEta 3 < κ)) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq (1 / 2) n : ℝ)) atTop (𝓝 κ)) ∨
      (3 ≤ (3 : ℕ) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (expScaleSeq (1 / 2) n : ℝ)) atTop atTop) :=
    Or.inl ⟨2, Or.inl ⟨rfl, two_div_log_three_lt_two⟩, hlim⟩
  exact ⟨hM, exists_exp_bound_expScaleSeq hα, hlim,
    tendsto_expectation_perfectPartitionCount_div_asymptotic_unrestricted hM hreg,
    exists_exp_le_expectation_perfectPartitionCount_boundary (by decide : 3 ≤ 3) hM
      (Or.inl ⟨rfl, hlim⟩),
    tendsto_expectation_perfectPartitionCount_atTop_boundary (by decide : 3 ≤ 3) hM
      (Or.inl ⟨rfl, hlim⟩)⟩

/-- Concrete intended-domain witness for the sub-exponential supercritical regime (`ν = 3`,
`M(n) = n + 1`), demonstrating `n / log M(n) → ∞`, `𝔼[Z_n] / firstMomentAsymptotic → 1`,
exponential growth, and `𝔼[Z_n] → ∞`. -/
theorem supercritical_firstMoment_witness_atTop_three :
    Tendsto (fun n : ℕ ↦ n + 1) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦
        (∫ X, (perfectPartitionCount 3 n X : ℝ) ∂uniformIccPiMeasure n (n + 1)) /
          firstMomentAsymptotic 3 n (n + 1)) atTop (𝓝 1) ∧
      (∃ c > 0, ∀ᶠ n : ℕ in atTop, Real.exp (c * (n : ℝ)) ≤
        ∫ X, (perfectPartitionCount 3 n X : ℝ) ∂uniformIccPiMeasure n (n + 1)) ∧
      Tendsto (fun n : ℕ ↦
        ∫ X, (perfectPartitionCount 3 n X : ℝ) ∂uniformIccPiMeasure n (n + 1)) atTop atTop := by
  have hM : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hinv_zero :
      Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hupper :
        Tendsto (fun n : ℕ ↦ Real.log 2 / (n : ℝ) + Real.log (n : ℝ) / Real.sqrt (n : ℝ))
          atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.log 2 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [add_zero] using h1.add tendsto_log_div_sqrt_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hgt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
      exact div_nonneg (Real.log_pos hgt1).le (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have h1n : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      have hle2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        push_cast
        linarith
      have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (n : ℝ) := by
        have h := Real.log_le_log (by positivity) hle2n
        rwa [Real.log_mul two_ne_zero hn_pos.ne'] at h
      have hlog_div :
          Real.log (n : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
        have hle : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
          nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt hn_pos.le]
        exact div_le_div_of_nonneg_left (Real.log_nonneg h1n)
          (Real.sqrt_pos.mpr hn_pos) hle
      calc
        Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ (Real.log 2 + Real.log (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hn_pos.le
        _ = Real.log 2 / (n : ℝ) + Real.log (n : ℝ) / (n : ℝ) := add_div _ _ _
        _ ≤ Real.log 2 / (n : ℝ) + Real.log (n : ℝ) / Real.sqrt (n : ℝ) :=
          add_le_add_right hlog_div _
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    have hBpos : 0 < (max B 1)⁻¹ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right B 1))
    filter_upwards [eventually_ge_atTop 1, hinv_zero.eventually (eventually_lt_nhds hBpos)]
      with n hn1 hlt
    have hgt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
    have hpos : 0 < Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ) :=
      div_pos (Real.log_pos hgt1) (Nat.cast_pos.mpr hn1)
    have hinv_le : max B 1 ≤ (Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ :=
      (le_inv_comm₀ hpos (lt_of_lt_of_le zero_lt_one (le_max_right B 1))).mp hlt.le
    rw [inv_div] at hinv_le
    exact (le_max_left B 1).trans hinv_le
  have hreg :
      (∃ κ ∈ Set.Ioi (2 / Real.log 3) \ ({2, 4} : Set ℝ),
        (3 : ℕ) = 3 ∧
          Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) atTop (𝓝 κ)) ∨
      (∃ κ ∈ Set.Ioi (2 / criticalEta 3) \ ({2 * ((3 : ℝ) - 1)} : Set ℝ),
        4 ≤ (3 : ℕ) ∧
          Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) atTop (𝓝 κ)) ∨
      (3 ≤ (3 : ℕ) ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) atTop atTop) :=
    Or.inr (Or.inr ⟨by decide, hlim⟩)
  exact ⟨hM, hlim,
    tendsto_expectation_perfectPartitionCount_div_asymptotic hM hreg,
    exists_exp_le_expectation_perfectPartitionCount hM hreg,
    tendsto_expectation_perfectPartitionCount_atTop hM hreg⟩

end Papers.arxiv_2210_00656
